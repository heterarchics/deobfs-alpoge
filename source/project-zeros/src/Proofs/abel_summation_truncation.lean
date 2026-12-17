module

public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.scaled_transvection_matrix
public import Proofs.matrix_determinant_monotone
public import Proofs.block_matrix_extension
public import Proofs.cone_pairing_lower_bound
public import Proofs.good_matrix_transvection
public import Proofs.indicator_closure_bilinear
public import Proofs.probabilistic_independence_bounds_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.cone_evaluation_bounds.abel_summation_telescoping

theorem telescoping_sum_difference_matrix_determinant_abel_summation (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, telescoping_sum_difference_matrix_determinant_abel_summation f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem min_as_double_indicator_sum {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (bilinear_form_neg_left : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [min_as_double_indicator_sum (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [telescoping_sum_difference_matrix_determinant_abel_summation f i n hi', telescoping_sum_difference_matrix_determinant_abel_summation g i n hi', bilinear_form_neg_left, hgn, sub_zero, sub_zero]

theorem abel_summation_fin_version (n : ℕ) (f g : ℕ → ℝ) (bilinear_form_neg_left : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g bilinear_form_neg_left hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end spectral_character_approximation.cone_evaluation_bounds.abel_summation_telescoping

namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem abel_summation_telescoping.trunc_preserved (r : ℕ) (x : witt_vector_over_Zp p) : matrix_linear_independent (binomial_lower_triangular_matrix r x) :=
  spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies (by rw [elementary_matrix_det_eq_one]; exact isUnit_one)

theorem xi_well_defined_mod_coeff0 (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (hic : nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c U)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {x x' : witt_vector_over_Zp p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) = ξ Z (binomial_lower_triangular_matrix r x') (core_morphism_map (m + 1) c) :=
  transvection_block_triangular.xi_well_defined_mod_coeff0 S hU hUI ok hξ hc hic one_point_weighted_sum_probabilistic_independence_bounds hx

theorem pairing_with_unit_shift (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (hfc : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : antitone_finitely_supported (m + 1) y) (hfy : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U))
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {x : witt_vector_over_Zp p} {v : ℤ} (hxv : IsUnit (x - (v : witt_vector_over_Zp p))) :
    inner_product_form (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => Z α ω) v) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) =
      cone_pairing_sum_reversed p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) :=
  pairing_congruence_quotient.pairing_with_unit_shift S hU hUI ok hξ hc hfc hy hfy one_point_weighted_sum_probabilistic_independence_bounds hxv

theorem inner_product_xi_same_x (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : antitone_finitely_supported (m + 1) c') (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω)
    (x : witt_vector_over_Zp p) :
    inner_product_form (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c')) =
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c' U) := by
  rw [hξ.2.gram Z (binomial_lower_triangular_matrix r x) _ _ one_point_weighted_sum_probabilistic_independence_bounds (abel_summation_telescoping.trunc_preserved r x), Fintype.sum_prod_type]
  unfold cone_pairing_sum
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (core_morphism_map (m + 1) c (α, j) : ℝ) *
      measure_minkowski_constructions.cross_sum_p_adic (Fin (r + 1)) (m + 1) (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) (α, j) (β, k) * (core_morphism_map (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (core_morphism_map (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) * (core_morphism_map (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [measure_minkowski_constructions.cross_sum_p_adic, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [measure_minkowski_constructions.cross_sum_p_adic, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), antitone_finitely_supported (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (core_morphism_map (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) * (core_morphism_map (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
    intro j k
    simp only [core_morphism_map]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [abel_summation_telescoping.abel_summation_fin_version (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [additive_combinatorics_sieve.Cone.cross_sum_p_adic, scalar_multiple_of_set_sequence, additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities.closure_scalar_mul, additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities.closure_of_indicator hUI,
    additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities.bilinear_form_scalar_mul_cone_coefficient_and_variance_identities]
  rw [Finset.sum_mul]

theorem xi_is_zmod_valued (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (x : witt_vector_over_Zp p) :
    eqv_and_measurable_structure fun E : product_finite_type → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) :=
  (block_matrix_extension_invariance.modular_bound_and_le S hU hUI ok hξ hc x).1

theorem nonneg_of_smoothed_sum (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) :
    0 ≤ inner_product_form (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) u := by
  have h := block_matrix_extension_invariance.modular_bound_and_le S hU hUI ok hξ hc x
  exact nonneg_pairing_probabilistic_independence_bounds_3 h.1 h.2 one_point_weighted_sum_probabilistic_independence_bounds hu

theorem smoothed_sum_is_smooth (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) :
    stabilizer_of_coloring (fun ω α => Z α ω) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) := by
  intro g hg
  rw [hξ.2.r_equivariance_under_sl2z Z (binomial_lower_triangular_matrix r x) _ g one_point_weighted_sum_probabilistic_independence_bounds (abel_summation_telescoping.trunc_preserved r x)]
  have e : (fun α => loc_action g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem general_lower_bound (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) (B : partition_block) :
    -cone_self_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) ≤ inner_product_form (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) (B.tag_negate W) :=
  cone_pairing_lower_bounds.general_lower_bound S hU hUI ok hξ hc one_point_weighted_sum_probabilistic_independence_bounds x B

end spectral_character_approximation.cone_evaluation_bounds
