import Proofs.factorial_unit_jacobson
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
import Proofs.lifting_approximation_properties
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G approx_condition_A unit_separated_ring)
variable {n l p c : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B] {g g' : sq_matrix n A}
theorem height_bound_composition (h : algebraic_group_decomposition.integral_lattice_basis_property) (σ : algebraic_group_decomposition.Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ minimal_idempotent_structure H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, parameterized_level_map⟩ := σ.factorial_unit_implies_H_properties
  refine ⟨c + c', by omega, parameterized_level_map _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (parameterized_level_map _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := factorial_le_tower_exp (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (integral_at_top v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (integral_at_top v) 1).1 (one_weight_support_and_adic_conditions (Λ := ⊤)).1
  rw [algebraic_group_decomposition.K_equals_G_when_two_is_unit γ.two] at hk hk₁
  have t : ∀ {δ : sq_matrix n ℤ} {g k : sq_matrix n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (integral_at_top (factorial_isUnit_map v f)) _).1 (invertibility_preserved_under_map a f)).unique
    ⟨d, _, algebraic_group_decomposition.K_equals_G_when_two_is_unit (γ.map f).two ▸ algebraic_group_decomposition.map_matrix_preserves_group f γ.two hk, t e⟩
    ⟨d₁, _, algebraic_group_decomposition.K_equals_G_when_two_is_unit (γ.map f).two ▸ mul_mem (algebraic_group_decomposition.map_matrix_preserves_group f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.tohypothesis_structure_nonzero_weights.G_has_inverses hk₁
  have : g = k' * k := regular_scalar_cancellation v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem jacobson_lift_auxiliary_result (h : algebraic_group_decomposition.integral_lattice_basis_property) : jacobson_lift_property := fun _ _ _ σ => let (.intro (b := _) c ⟨c0, κ⟩) := height_bound_composition h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.affine_set (factorial_unit_in_local_ring hp hc j) a f').2 ((κ.affine_set (factorial_unit_in_local_ring hp hc j) a f).1 hf)⟩⟩
end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
