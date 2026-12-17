import Proofs.matrix_weight_support
import Proofs.bounded_field_degree_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
variable {n l p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : sq_matrix n A} {x y Z Z' : vec_2 n A} {S T U : Set (Fin l → ℤ)}
theorem adic_completeness_from_prime_bound (s : algebraic_group_decomposition.Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → hypothesis_structure_nonzero_weights H μ A := by
  refine ⟨(transpose_relation H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (transpose_relation H.L A).det = (transpose_relation H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (ring_hom_map_identity_matrix _))).symm
  exact ⟨d A ▸ u _ (fun z => s.transpose_relation (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
namespace hypothesis_structure_nonzero_weights
variable (G : hypothesis_structure_nonzero_weights H μ A)
include G
end hypothesis_structure_nonzero_weights
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
