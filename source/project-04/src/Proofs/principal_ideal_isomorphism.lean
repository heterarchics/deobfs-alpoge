import Proofs.degree_finrank_bounds
import Proofs.transcendence_fiber_finite
set_option autoImplicit false
namespace transcendence_main_conjectures.separating_poly_degree.S
open MvPolynomial
theorem S_implies (iso : transcendence_main_conjectures.S.isolated_zero_encard_bound) : transcendence_main_conjectures.S.principal_ideal_degree_bound := by
  intro k _ _ _ L _ _ N δ X ξ ⟨T, formal_derivative_coeffwise, teichmuller_lift_zero_teichmuller_lift_aggregation⟩ h top c l σ _ a b w transcendence_basis_degree_bound fourier_transform_sum_b_identity ind n
  subst teichmuller_lift_zero_teichmuller_lift_aggregation
  have H := rank_bound_induction (c := c + 1) (B := (c + 1 + 1) ^ Fintype.card (Fin N)) (T := T) (ξ := ξ) (fun Ω _ _ _ T' d => iso Ω (Fin N) (c + 1) T' d)
    (fun A m => (formal_derivative_coeffwise A m).trans (Nat.le_succ_of_le l)) h top (Nat.le_add_left 1 c) (w := w) (fun i => by
      by_cases z : aeval ξ b = 0
      · exact ⟨0, 1, by simp, by simp, by simp, by simp [w, z]⟩
      · exact ⟨a i, b, (transcendence_basis_degree_bound i).trans c.le_succ, fourier_transform_sum_b_identity.trans c.le_succ, z, rfl⟩) ind n
  rw [Fintype.card_fin] at H
  exact H
end transcendence_main_conjectures.separating_poly_degree.S
