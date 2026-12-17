import Proofs.abelian_variety_heights_2
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P
open bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open scoped ENNReal NNReal Classical

namespace module_height_ackermann_bounds
variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F] {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F} {g : ℕ}
theorem mono {m : transcendence_basis_data_gaussian_theta_transformations L K g} {H H' : ℝ} (l : H ≤ H') (h : height_bound_property_smooth_frame_approximation_height_bounds m H) : height_bound_property_smooth_frame_approximation_height_bounds m H' := by
  obtain ⟨L₁, _, _, b, h⟩ := h
  exact ⟨L₁, inferInstance, inferInstance, b, fun L' K' _ _ _ _ _ c e => (h L' K' c e).imp fun _ p => ⟨p.1, p.2.1, p.2.2.trans l⟩⟩
theorem linear_bound_13b_plus_1 (m : transcendence_basis_data_gaussian_theta_transformations L K g) : (m.coeff : K) ≠ 0 := fun e => m.coeff_ne_zero (Subtype.ext e)
theorem galois_sum_norm_bound (al : germ_adjoin_finite_dim) (a_anticommutes_with_b : dual_field_transfer) (h : proper_flat_pullback_cover_structure a ψ) (m : transcendence_basis_data_gaussian_theta_transformations L K g) : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (fun j => ψ (m.coord j)) ∧
    ∀ σ : dual_algebraic_closure_Q →+* ℂ, dual_min_weight σ (ψ m.coeff) (fun j => ψ (m.coord j)) = m.embedding_weight_integral (σ.comp a) :=
  have p := (al L K g).1 m
  have q := a_anticommutes_with_b L K F a ψ h g (m.coeff : K) fun j => (m.coord j : K)
  ⟨q.1.1 p.1, fun σ => (q.2 p.1 (linear_bound_13b_plus_1 m) σ).trans (p.2 _)⟩
theorem sigma_tendsto_at_top {g C : ℕ} (g_at_base : g ≠ 0) (h : C + 1 ≤ ack 28 (g + 5)) : C + 1 ≤ ack 31 g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero g_at_base
  have a : 28 + 1 + n < ack (28 + 1) n := add_lt_ack _ _
  have b : n + 1 + 5 ≤ ack (28 + 1) n := le_trans (show n + 1 + 5 ≤ 28 + 1 + n by omega) a.le
  exact h.trans ((ack_mono_right 28 b).trans ((ack_succ_succ 28 n).ge.trans (ack_mono_left (n + 1) (show 28 + 1 ≤ 31 by omega))))
def chain_threshold_structure : Prop := ∃ (R M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ), (height_bound_with_correction M₂ fun g M => C₂ g M) ∧
  ∀ g, 0 < R g ∧ Even (R g) ∧ M₂ (8 * g) ∣ R g ∧ C₂ (8 * g) (R g) + 1 ≤ ack 28 (g + 5)
end module_height_ackermann_bounds
end theta_abelian_variety_heights.P
