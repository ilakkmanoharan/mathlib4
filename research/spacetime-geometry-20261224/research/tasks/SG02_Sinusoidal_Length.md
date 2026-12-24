# SG-02 — Sinusoidal wrinkle length and asymptotic bound

**Classification:** Analytical proof

## Statement and argument

Let D>0, λ>0, a=2πA/λ. Arc length L=∫₀ᴰ√(1+a²cos²(2πx/λ))dx. Since 0≤cos²≤1, 1≤integrand≤√(1+a²), hence D≤L≤D√(1+a²). For A≠0 the integrand is strictly larger than one on an open subinterval, yielding L>D. If D is a multiple of λ, average cos²=1/2 and Taylor's theorem with uniform remainder gives L/D=1+a²/4+O(a⁴). Changing embedding without stretch is not the same as this fixed-span family.

## Acceptance criteria

Check domains and bounds; compare quadrature in SG-15; later formalize integral monotonicity and Taylor remainder in mathlib.

## Status
Draft research submission; not yet independently reviewed.