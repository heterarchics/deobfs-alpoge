import Proofs.polynomial_height_bounds_2
import Proofs.field_membership_conditions
import Proofs.minkowski_lattice_bound
import Proofs.different_ideal_discriminant
import Proofs.product_max_defect_bound
import Proofs.place_weight_approximation
import Proofs.number_field_height_bounds
import Proofs.euclidean_embedding_trace
import Proofs.frobenius_witt_properties
import Proofs.number_field_height_bounds_3
import Proofs.polynomial_cardinality_bound

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

namespace g_prime_lower_bounds

theorem power_bound_with_coefficient {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)

theorem G_prime_lower_bound_power_100 {a : ℕ} {G G' : ℕ → ℕ} (hs : field_lifting_and_implicit_function a G G') (b : ℕ) : (b + 2) ^ 100 ≤
    G' b := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, tower_growth_result⟩ := hs
  have fiber_product_construction : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := h_growth_axioms x
    unfold tower_growth_function_number_field_approximation_and_witt_vectors at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := h_growth_axioms b
    unfold tower_growth_function_number_field_approximation_and_witt_vectors at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans'
        (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le fiber_product_construction 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := tower_growth_result b

theorem G_prime_lower_bound_power_4_scaled {a : ℕ} {G G' : ℕ → ℕ} (hs : field_lifting_and_implicit_function a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤
    G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 :=
      power_bound_with_coefficient (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := G_prime_lower_bound_power_100 hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega

theorem G_prime_lower_bound_power_4 {a : ℕ} {G G' : ℕ → ℕ} (hs : field_lifting_and_implicit_function a G G') (b : ℕ) :
    100 * (b + 2) ^ 4 ≤ G' b :=
  (power_bound_with_coefficient (j := 7) (by omega) (by norm_num) (by norm_num)).trans
      (G_prime_lower_bound_power_100 hs b)

theorem G_prime_lower_bound_linear {a : ℕ} {G G' : ℕ → ℕ} (hs : field_lifting_and_implicit_function a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 :=
      power_bound_with_coefficient (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := G_prime_lower_bound_power_100 hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega

end g_prime_lower_bounds

open g_prime_lower_bounds diophantine_approximation_bounds.diophantine_approximation_main_7 diophantine_approximation_bounds.diophantine_approximation_main_7.polynomial_growth_bounds diophantine_approximation_bounds.diophantine_approximation_main_7.cardinality_iterate_bounds in
theorem conjunction_of_three_properties_field_jacobian_criterion_main : g_prime_lower_bounds := by
  have short := main_theorem_diophantine_approximation_main_5 (bounded_approximation_implies_trace_integrality bounded_approximation_secondary_result) division_approximation_property_holds
  have seq_elem := witt_vector_module_instance_diophantine_approximation_main_5 V.field_membership_all_conditions
  have merge := module_instance_diophantine_approximation_main_5 (main_theorem_holds bounded_approximation_secondary_result) (implies_bounded_coefficients_existence main_result_approximation_property)
    (composite_prop_definition_number_field_height_approximation_2 main_result_approximation_property bounded_approximation_secondary_result)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast G_prime_lower_bound_linear hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (polynomial_bound_by_16_g_plus_4_pow4 N k a' a'' κ E _ (by omega)).trans (G_prime_lower_bound_power_4_scaled hs _),
      fun Γ k' hk' => seq_elem N n k a' a'' κ E hn Γ k' ?_⟩
    exact (eta_l_combined_bound N k a' a'' κ E Γ _ (by omega)).trans ((G_prime_lower_bound_power_4_scaled hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨height_bound_coefficient_diophantine_approximation_main_5 ζ φ A C, (cardinality_bound_polynomial ζ φ A g C hcard hC).trans (G_prime_lower_bound_power_4 hs g),
      merge ζ φ A C⟩

end bounded_height_framework.field_jacobian_criterion_main
