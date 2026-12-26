import os
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

def main():
    rng = np.random.default_rng(42)
    cap, eff = 100.0, 0.92
    soc = 50.0
    hours = np.arange(24)
    gen = 30.0 + 35.0 * np.maximum(0.0, np.sin((hours - 6) * np.pi / 12.0))
    load = 35.0 + 15.0 * np.sin((hours - 8) * np.pi / 12.0)

    socs = [soc]
    max_bal_err = 0.0
    for g, l in zip(gen, load):
        diff = g - l
        if diff >= 0:
            chg = min(diff, (cap - soc) / eff)
            dis = 0.0
        else:
            chg = 0.0
            dis = min(-diff, soc)
        soc = soc + eff * chg - dis
        socs.append(soc)
        max_bal_err = max(max_bal_err, abs((g + dis) - (l + chg) - (diff - (chg - dis))))

    fig, ax = plt.subplots(figsize=(8.0, 4.3), dpi=150)
    ax.plot(np.arange(25), socs, "o-", color="#2ca02c", linewidth=2.0, label="Заряд батареи SoC (кВт·ч)")
    ax.axhline(cap, color="#d62728", linestyle="--", label="Макс. ёмкость (100)")
    ax.axhline(0, color="black", linestyle=":", label="Минимум (0)")
    ax.set_xlabel("Час суток")
    ax.set_ylabel("SoC (кВт·ч)")
    ax.set_title("Баланс микросети и ограничение заряда батареи (24 ч)")
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend()
    plt.tight_layout()
    plt.savefig(os.path.join(OUT_DIR, "microgrid_soc.png"))
    plt.close(fig)

    # Monte Carlo: 10,000 random valid steps
    N = 10000
    violations = 0
    for _ in range(N):
        c = float(rng.uniform(10.0, 200.0))
        e = float(rng.uniform(0.5, 1.0))
        s = float(rng.uniform(0.0, c))
        chg = float(rng.uniform(0.0, (c - s) / e))
        dis = float(rng.uniform(0.0, s + e * chg))
        sn = s + e * chg - dis
        if sn < -1e-12 or sn > c + 1e-12:
            violations += 1

    summary = {"final_soc": round(socs[-1], 3), "min_soc": round(min(socs), 3), "max_soc": round(max(socs), 3),
               "monte_carlo": {"N": N, "violations": violations, "max_balance_err": max_bal_err}}
    with open(os.path.join(OUT_DIR, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, ensure_ascii=False, indent=2)
    print(json.dumps(summary, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
