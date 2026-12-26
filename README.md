# Microgrid Power Balance and Battery SoC Bounds in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked formalization of **microgrid power balance and battery state-of-charge (SoC) safety bounds** over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`), with Python Monte Carlo verification (`10,000` random steps).

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Engineering & Technology / `Energy Systems`

## Formalized Theorems (`Module/Proof.lean`)
1. `net_power_eq` — under power balance `gen + dis = load + chg`, `gen - load = chg - dis`.
2. **`microgrid_balance_and_soc_e2e`** — end-to-end theorem guaranteeing power balance and `0 ≤ nextSoC ≤ capacity`.

### Verification Status
- `lake env lean EnergySystemsModel.lean` → **exit code `0`** (0 errors, 0 `sorry`, 0 `admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Numerical Verification (`simulate.py`)
- 24-hour microgrid simulation: `min_soc = 50.0`, `max_soc = 100.0`, `final_soc = 72.92`.
- Monte Carlo (`10,000` random steps): **`0` violations**, `max_balance_err = 0.0`.

![Microgrid SoC](microgrid_soc.png)
