# Microgrid Power Balance & Battery Storage Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25655565.svg)](https://doi.org/10.5281/zenodo.25655565)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of **microgrid power balance**, battery **State-of-Charge (SoC)** invariants, efficiency losses, and multi-step dispatch safety (`leanprover/lean4:v4.38.0-rc2`), accompanied by Python Monte Carlo verification (`10,000` random steps) and plots.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Engineering & Technology / `Energy Systems`

## Library Overview (`EnergySystemsLibrary.lean` / `Module/Proof.lean`)

**3 documented structures:** `BatteryParams`, `BatteryState`, `DispatchStep`.

**10 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
1. `net_power_eq` — under power balance, `gen - load = chg - dis`.
2. `chargingLoss_nonneg` — non-negative charging losses `(1 - eff) * chg ≥ 0`.
3. `nextSoC_nonneg` — no underflow guard.
4. `nextSoC_le_capacity` — no overflow guard.
5. `nextSoC_idle` — zero dispatch leaves SoC unchanged.
6. `nextSoC_charge_only` — pure charging never decreases SoC.
7. `nextSoC_discharge_only` — pure discharging never increases SoC.
8. `soc_trajectory_safe` — inductive SoC safety along any valid finite dispatch schedule.
9. `overcharge_counterexample` — formal counterexample when the overflow guard is omitted.
10. **`microgrid_balance_and_soc_e2e`** — end-to-end balance, SoC safety, and loss theorem.

### Verification Status
- `lake env lean EnergySystemsLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

![Microgrid SoC](microgrid_soc.png)

## Quick Start
```bash
git clone https://github.com/flakeman/energy-systems-microgrid.git
cd energy-systems-microgrid
lake env lean EnergySystemsLibrary.lean
python simulate.py
```

## Citation
```bibtex
@software{kulanov2026_energy_systems_microgrid,
  author = {Kulanov, Vladimir},
  title = {Microgrid Power Balance and Battery Storage Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25655565},
  url = {https://github.com/flakeman/energy-systems-microgrid}
}
```
