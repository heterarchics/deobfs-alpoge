module
public import Proofs.weighted_prime_exception
import Proofs.bounded_path_discretization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve)

theorem sum_approximation_with_local_control {x x' : w.A.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.approximation_sequence x R B e)
    (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.A.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.A.finite_step_range_condition (y ⊞₂ z) ∧
      step_function_threshold_probabilistic_independence_bounds (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.d.D (y ⊞₂ z) ≤ B + B' + 2000 * S * (2 * S / δ) ∧
      ∀ (ω : prime_weight_structure) (K : ℝ), 0 < K → ω.weight_exception_sum_bound ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
        dist (w.A.field_map P (y ⊞₂ z)) (w.A.field_map P y ⊞₂ w.A.field_map P z) ^ 2 ≤ 8 * S * K ∧
          dist y z ^ 2 ≤ dist (w.A.field_map P y) (w.A.field_map P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, det_nonzero⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, h_main_bound_2⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.product_approximation_with_prime_weights w.f_prime_additive hy₀ hz₀ hδ hS hS'
  have r_nonneg : 0 ≤ R := entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.s_nonneg hy₀.range (entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_index_one _)
  have hS0 : 0 ≤ S := by linarith
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5, ?_⟩
  intro ω K hK
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.from_weighted_log_bound ω f rational_in_zmultiples_implies_zero hK (bilinear_form_sub_left ω.S)) le_rfl ?_
  intro P _ hP
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP.le (by positivity)
  exact ⟨(h_main_bound_2 P).1.trans hSK, (h_main_bound_2 P).2.trans (by linarith)⟩

theorem dist_bound_via_covering {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.approximation_sequence x R B e)
    (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : prime_weight_structure) (h : ω.weight_exception_sum_bound ε fun P => dist (w.A.field_map P x) (w.A.field_map P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, det_nonzero⟩ := hx'
  obtain ⟨y, z, f, h1, h2, -, -, -, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, h_main_bound_2⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.product_approximation_with_prime_weights w.f_prime_additive hy₀ hz₀ hδ hS hS'
  have r_nonneg : 0 ≤ R := entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.s_nonneg hy₀.range (entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_index_one _)
  have hS0 : 0 ≤ S := by linarith
  have hm := prime_weight_structure.from_weighted_log_bound ω f rational_in_zmultiples_implies_zero hK (bilinear_form_sub_left ω.S)
  obtain ⟨P, -, hP1, hP2⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω h hm) hε
  have hyx : dist y x ≤ e + 2 * δ := (dist_triangle y y₀ x).trans (by linarith)
  have hzx : dist z x' ≤ e' + 2 * δ := (dist_triangle z z₀ x').trans (by linarith)
  have hr1 := entropy_decomposition_determinant.probabilistic_independence_bounds.map_is_lipschitz_one_lattice_configuration_box_element P y x
  have norm_inv_two_real_le_one := entropy_decomposition_determinant.probabilistic_independence_bounds.map_is_lipschitz_one_lattice_configuration_box_element P x' z
  have h_map_degree : dist (w.A.field_map P y) (w.A.field_map P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.A.field_map P y) (w.A.field_map P x) (w.A.field_map P x') (w.A.field_map P z)
    rw [dist_comm x' z] at norm_inv_two_real_le_one
    linarith
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP2.le (by positivity)
  have hsq : dist y z ^ 2 ≤ dist (w.A.field_map P y) (w.A.field_map P z) ^ 2 + 8 * S * K := (h_main_bound_2 P).2.trans (by linarith)
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.A.field_map P y) (w.A.field_map P z) := dist_nonneg
  have moller_character_formula : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.field_map P y) (w.A.field_map P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem dist_nonexpanding_under (P : Nat.Primes) (x x' : w.A.M.F) : dist (w.A.field_map P x) (w.A.field_map P x') ≤ dist x x' := by
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.map_is_lipschitz_one_lattice_configuration_box_element P x x'

theorem approximation_sequence.mono {x : w.A.M.F} {R R' B B' e e' : ℝ} (h : w.approximation_sequence x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.approximation_sequence x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem approximation_sequence.perturbation {x x' : w.A.M.F} {R B e r : ℝ} (h : w.approximation_sequence x R B e) (hx : dist x x' ≤ r) :
    w.approximation_sequence x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve
