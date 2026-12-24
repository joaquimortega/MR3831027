# Vendored code
Copied without changes (same author, Apache 2.0); only the files that this project needs. Reviewed and checked in their own projects.
- `FeketeManifolds/`: from the formalization of N. Lev, J. Ortega-Cerdà, *Equidistribution estimates for Fekete points on complex manifolds* (MR3459956), https://github.com/joaquimortega/MR3459956, commit `1e79e7181506b9528822fcbb00c26daae9ab171b`. Namespace `FM`. Sections of the powers of a positive line bundle, the decay and the asymptotics of the Bergman kernel, the Kantorovich–Vaserstein distance.
- `FockHypersurfaces/`: from the same repository and commit, which took it from MR2217685 (https://github.com/joaquimortega/MR2217685, commit `1f17597be45140ba002a6b6b1c46ef739830ff51`): Hörmander's theorem on `ℂⁿ`.

The root files `FeketeManifolds.lean`, `FockHypersurfaces.lean` only list the imports.
