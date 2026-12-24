# Blueprint: Equidistribution and β-ensembles (MR3831027)

Source: `literature/10.5802_afst.1572.pdf` (authoritative, pages 377–387). The TeX `beta6.tex` has the same mathematics; it differs in wording only (checked word by word and formula by formula).

| Document | Lean modules (`BetaEnsembles/`) | Part of the paper |
|---|---|---|
| `A_ensemble.md` | `Defs`, `Transport`, `Lagrange`, `Expectation` | Sections 1.1, 1.2, 2 (main estimate) |
| `B_pemantle_peres.md` | `FederMihail`, `Rayleigh`, `Domination`, `Concentration` | theorem of Pemantle–Peres quoted on p. 386 |
| `C_almost_sure.md` | `Determinantal`, `AlmostSure`, `Bundle`, `Sharpness` | p. 378 (β = 2), Section 3, Theorem 1.2, Corollary 3.1, Remark p. 383 |
| `D_sphere.md` | `Sphere/Coordinates`, `Sphere/Stereographic`, `Sphere/Sections`, `Sphere/Main` | spherical ensemble, p. 379–380, 384–386 |

```
Defs ─┬─ Transport ──────────────┬─ Expectation ───────────┬─ Bundle (Theorem 1.2, Corollary 3.1)
      ├─ Lagrange ───────────────┘                         │
      └─ Concentration ─ Determinantal ─ AlmostSure ───────┴─ Sphere/Main
FederMihail ─ Rayleigh ─ Domination ─┘        Transport ─ Sharpness        Sphere/Stereographic ─ Sphere/Sections ─ Sphere/Main
```

Vendored without changes (`VENDORED.md`): `FeketeManifolds/`, `FockHypersurfaces/`. They prove, for every positive line bundle on a compact complex manifold, the decay (2.3) of the Bergman kernel,
its asymptotics on the diagonal, the asymptotics of `N_k`, and the volume of balls. So no result from the literature is a hypothesis.

Results quoted by the paper: (1.4) duality (Tau Ceti), (2.1), (2.3), `N_k ∼ kⁿ` (vendored), Pemantle–Peres (proved here, document B).
Background that is quoted but never used, not formalized: the theorem of Berman–Boucksom–Witt Nyström on Fekete points, Krishnapur's theorem on the eigenvalues of `A⁻¹B`, the results of Bordenave, Alishahi–Zamani, Berman.

Guides: `GUIDE_impl.md`, `GUIDE_review.md`. The statements are frozen at the tag `scaffold-reviewed`.
