module

public import Proofs.laplace_transform_analytic
public import Proofs.exponential_convergence_rate
public import Proofs.mellin_fract_indicator
public import Proofs.zeta_analytic_log_remainder

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem riemann_zeta_nonvanishing_right_half_plane {σ : ℝ} (hσ : -1 / 2 < σ) :
    riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
  rcases le_or_gt 0 σ with h0 | h0
  · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · have hc : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact riemann_zeta_nonvanishing_strip (by linarith) (by                  linarith)

end additive_combinatorics_sieve
