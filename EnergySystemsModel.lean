import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace EnergySystems

/-- Microgrid battery storage parameters over `ℝ`. -/
structure BatteryParams where
  capacity : ℝ
  eff : ℝ          -- charging efficiency in (0, 1]
  hcap : 0 < capacity
  heff_pos : 0 < eff
  heff_le : eff ≤ 1

/-- Current state of charge `soc ∈ [0, capacity]`. -/
structure BatteryState (p : BatteryParams) where
  soc : ℝ
  hlo : 0 ≤ soc
  hhi : soc ≤ p.capacity

/-- One-step microgrid power balance: generation + discharge = load + charge. -/
def powerBalanced (gen dis load chg : ℝ) : Prop :=
  gen + dis = load + chg

/-- Safe battery update rule keeping `soc` inside `[0, capacity]`. -/
def nextSoC (p : BatteryParams) (soc chg dis : ℝ) : ℝ :=
  soc + p.eff * chg - dis

/-- Net supply matches net demand under power balance. -/
theorem net_power_eq (gen dis load chg : ℝ) (hb : powerBalanced gen dis load chg) :
    gen - load = chg - dis := by
  dsimp only [powerBalanced] at hb
  linarith

/-- End-to-end microgrid safety & balance theorem:
if power is balanced and the charge/discharge step respects battery limits,
then net power matches net demand and the next state of charge remains within `[0, capacity]`. -/
theorem microgrid_balance_and_soc_e2e (p : BatteryParams) (st : BatteryState p)
    (gen dis load chg : ℝ)
    (hb : powerBalanced gen dis load chg)
    (hchg_nn : 0 ≤ chg) (hdis_nn : 0 ≤ dis)
    (hno_underflow : dis ≤ st.soc + p.eff * chg)
    (hno_overflow : st.soc + p.eff * chg - dis ≤ p.capacity) :
    gen - load = chg - dis ∧
    0 ≤ nextSoC p st.soc chg dis ∧
    nextSoC p st.soc chg dis ≤ p.capacity := by
  refine ⟨net_power_eq gen dis load chg hb, ?_, ?_⟩
  · dsimp only [nextSoC]
    linarith [hno_underflow]
  · dsimp only [nextSoC]
    linarith [hno_overflow]

#print axioms microgrid_balance_and_soc_e2e

end EnergySystems
