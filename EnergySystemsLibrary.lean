import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Microgrid Power Balance & Battery Storage Library

An idiomatic Lean 4 / Mathlib4 formalization of **microgrid power balance**,
battery **State-of-Charge (SoC)** invariants, efficiency losses, and multi-step
dispatch safety over `ℝ`.

## Main Definitions
* `BatteryParams`: Capacity `capacity > 0` and charging efficiency `eff ∈ (0, 1]`.
* `BatteryState`: Valid battery state `soc ∈ [0, capacity]`.
* `DispatchStep`: Power flows `(gen, dis, load, chg)` at one dispatch interval.
* `powerBalanced`, `nextSoC`, `chargingLoss`, `ScheduleValid`.

## Main Results
* `net_power_eq`: Under power balance, `gen - load = chg - dis`.
* `chargingLoss_nonneg`: Non-negative charging losses `(1 - eff) * chg ≥ 0`.
* `nextSoC_nonneg` / `nextSoC_le_capacity`: One-step SoC bounds.
* `nextSoC_idle`: Zero dispatch leaves SoC unchanged.
* `nextSoC_charge_only` / `nextSoC_discharge_only`: Monotonicity of pure modes.
* `soc_trajectory_safe`: Inductive safety along any valid finite dispatch schedule.
* `overcharge_counterexample`: Formal counterexample when the overflow guard is omitted.
* `microgrid_balance_and_soc_e2e`: End-to-end balance, SoC safety, and loss theorem.
-/

namespace EnergySystems

/-- Microgrid battery storage parameters over `ℝ`. -/
structure BatteryParams where
  /-- Maximum energy storage capacity (kWh). -/
  capacity : ℝ
  /-- Charging efficiency in `(0, 1]`. -/
  eff : ℝ
  hcap : 0 < capacity
  heff_pos : 0 < eff
  heff_le : eff ≤ 1

/-- Valid battery state-of-charge certificate `soc ∈ [0, capacity]`. -/
structure BatteryState (p : BatteryParams) where
  soc : ℝ
  hlo : 0 ≤ soc
  hhi : soc ≤ p.capacity

/-- One-step microgrid dispatch flows. -/
structure DispatchStep where
  gen : ℝ
  dis : ℝ
  load : ℝ
  chg : ℝ
  hchg_nn : 0 ≤ chg
  hdis_nn : 0 ≤ dis

/-- Power balance equation: generation + discharge = load + charge. -/
def powerBalanced (gen dis load chg : ℝ) : Prop :=
  gen + dis = load + chg

/-- Battery state-of-charge update rule. -/
def nextSoC (p : BatteryParams) (soc chg dis : ℝ) : ℝ :=
  soc + p.eff * chg - dis

/-- Energy lost to charging inefficiency. -/
def chargingLoss (p : BatteryParams) (chg : ℝ) : ℝ :=
  (1 - p.eff) * chg

/-- Validity of a finite dispatch schedule starting from `soc`. -/
def ScheduleValid (p : BatteryParams) : ℝ → List DispatchStep → Prop
  | _, [] => True
  | soc, s :: rest =>
      s.dis ≤ soc + p.eff * s.chg ∧
      soc + p.eff * s.chg - s.dis ≤ p.capacity ∧
      ScheduleValid p (nextSoC p soc s.chg s.dis) rest

/-! ### Core Balance & SoC Properties -/

/-- Under power balance, net generation equals net battery charging. -/
theorem net_power_eq (gen dis load chg : ℝ) (hb : powerBalanced gen dis load chg) :
    gen - load = chg - dis := by
  dsimp only [powerBalanced] at hb
  linarith

/-- Charging inefficiency loss is always non-negative for non-negative charging. -/
theorem chargingLoss_nonneg (p : BatteryParams) (chg : ℝ) (hchg : 0 ≤ chg) :
    0 ≤ chargingLoss p chg := by
  exact mul_nonneg (by linarith [p.heff_le]) hchg

/-- No underflow under the lower-bound guard. -/
theorem nextSoC_nonneg (p : BatteryParams) (soc chg dis : ℝ)
    (hlo : dis ≤ soc + p.eff * chg) :
    0 ≤ nextSoC p soc chg dis := by
  dsimp only [nextSoC]; linarith

/-- No overflow under the upper-bound guard. -/
theorem nextSoC_le_capacity (p : BatteryParams) (soc chg dis : ℝ)
    (hhi : soc + p.eff * chg - dis ≤ p.capacity) :
    nextSoC p soc chg dis ≤ p.capacity := by
  dsimp only [nextSoC]; linarith

/-- Zero charging and discharging leaves SoC unchanged. -/
theorem nextSoC_idle (p : BatteryParams) (soc : ℝ) :
    nextSoC p soc 0 0 = soc := by
  simp [nextSoC]

/-- Pure charging never decreases SoC. -/
theorem nextSoC_charge_only (p : BatteryParams) (soc chg : ℝ) (hchg : 0 ≤ chg) :
    soc ≤ nextSoC p soc chg 0 := by
  dsimp only [nextSoC]
  linarith [mul_nonneg (le_of_lt p.heff_pos) hchg]

/-- Pure discharging never increases SoC. -/
theorem nextSoC_discharge_only (p : BatteryParams) (soc dis : ℝ) (hdis : 0 ≤ dis) :
    nextSoC p soc 0 dis ≤ soc := by
  dsimp only [nextSoC]
  linarith

/-! ### Multi-Step Safety & Counterexample -/

/-- Final SoC after executing a finite dispatch schedule. -/
def runSchedule (p : BatteryParams) : ℝ → List DispatchStep → ℝ
  | soc, [] => soc
  | soc, s :: rest => runSchedule p (nextSoC p soc s.chg s.dis) rest

/-- Inductive SoC safety: executing any valid dispatch schedule keeps the final SoC
within `[0, capacity]`. -/
theorem soc_trajectory_safe (p : BatteryParams) (soc : ℝ) (sched : List DispatchStep)
    (hinit_lo : 0 ≤ soc) (hinit_hi : soc ≤ p.capacity)
    (hvalid : ScheduleValid p soc sched) :
    0 ≤ runSchedule p soc sched ∧ runSchedule p soc sched ≤ p.capacity := by
  induction sched generalizing soc with
  | nil =>
      exact ⟨hinit_lo, hinit_hi⟩
  | cons s rest ih =>
      rcases hvalid with ⟨hlo, hhi, hrest⟩
      exact ih (nextSoC p soc s.chg s.dis)
        (nextSoC_nonneg p soc s.chg s.dis hlo)
        (nextSoC_le_capacity p soc s.chg s.dis hhi)
        hrest

/-- **Counterexample without overflow guard**: charging a full battery overflows capacity. -/
theorem overcharge_counterexample (p : BatteryParams) :
    ∃ chg : ℝ, 0 < chg ∧ p.capacity < nextSoC p p.capacity chg 0 := by
  refine ⟨1, by norm_num, ?_⟩
  dsimp only [nextSoC]
  linarith [p.heff_pos]

/-! ### End-to-End Theorem -/

/-- **End-to-end microgrid safety & balance theorem**:
combines power balance, SoC non-negativity, capacity bound, and non-negative charging loss. -/
theorem microgrid_balance_and_soc_e2e (p : BatteryParams) (st : BatteryState p)
    (gen dis load chg : ℝ)
    (hb : powerBalanced gen dis load chg)
    (hchg_nn : 0 ≤ chg)
    (hno_underflow : dis ≤ st.soc + p.eff * chg)
    (hno_overflow : st.soc + p.eff * chg - dis ≤ p.capacity) :
    gen - load = chg - dis ∧
    0 ≤ nextSoC p st.soc chg dis ∧
    nextSoC p st.soc chg dis ≤ p.capacity ∧
    0 ≤ chargingLoss p chg := by
  exact ⟨net_power_eq gen dis load chg hb,
         nextSoC_nonneg p st.soc chg dis hno_underflow,
         nextSoC_le_capacity p st.soc chg dis hno_overflow,
         chargingLoss_nonneg p chg hchg_nn⟩

#print axioms microgrid_balance_and_soc_e2e
#print axioms overcharge_counterexample

end EnergySystems
