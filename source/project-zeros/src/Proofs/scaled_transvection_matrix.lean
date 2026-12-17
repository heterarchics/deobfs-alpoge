module

public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.good_matrix_transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.transvection_block_triangular
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem antitone_telescoping_sum {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, antitone_telescoping_sum hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem extract_sequence_from_matrix (hc : antitone_finitely_supported (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun j : Fin (m + 1) => core_morphism_map (m + 1) c (i, j)) l = c i l := by
  have h := antitone_telescoping_sum (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem exists_positive_weight_in_open_interval (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) : ∃ μ ∈ open_interval_one_to_p p, 0 < combined_subspace U μ := by
  by_contra kernel_nonzero_2
  push_neg at kernel_nonzero_2
  have h0 : combined_subspace U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (kernel_nonzero_2 μ (hUI hμ)) (by positivity)
    · simp [combined_subspace, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [inner_product_module_map_teichmuller] at h

theorem step_function_eq_cell_ae (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hc : antitone_finitely_supported (m + 1) c) (hic : nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c U))
    (i : Fin r) (k : ℕ) :
    entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun j : Fin (m + 1) => core_morphism_map (m + 1) c (i.castSucc, j)) (k + 1) ≤
      entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun j : Fin (m + 1) => core_morphism_map (m + 1) c (i.succ, j)) k := by
  rw [extract_sequence_from_matrix hc, extract_sequence_from_matrix hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_positive_weight_in_open_interval hUI ok
  have h := hic.2 i k μ hμ
  simp only [scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

def scaled_matrix_def (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p) :=
  Matrix.of fun i l => (p : witt_vector_over_Zp p) ^ ((l : ℕ) - i) * M i l

omit [NeZero p] in
theorem transvection_block_triangular_2 (i : Fin r) (y : witt_vector_over_Zp p) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).BlockTriangular id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [NeZero p] in
theorem scaled_transvection_mul_commute {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)} (hM : M.BlockTriangular id)
    (i : Fin r) (y : witt_vector_over_Zp p) :
    scaled_matrix_def (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : witt_vector_over_Zp p) * y) * scaled_matrix_def M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [scaled_matrix_def, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [scaled_matrix_def, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [NeZero p] in
theorem scaled_matrix_preserves_identity : scaled_matrix_def (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [scaled_matrix_def]
  · simp [scaled_matrix_def, Matrix.one_apply_ne h]

omit [NeZero p] in
theorem scaled_matrix_of (y : witt_vector_over_Zp p) : scaled_matrix_def (binomial_lower_triangular_matrix r y) = binomial_lower_triangular_matrix r ((p : witt_vector_over_Zp p) * y) := by
  ext i l
  simp only [scaled_matrix_def, binomial_lower_triangular_matrix, Matrix.of_apply]
  ring

omit [NeZero p] in
theorem transvection_mul_update_row (a b : Fin (r + 1)) (t : witt_vector_over_Zp p) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) :
    transvection a b t * M = M.updateRow a (M a + t • M b) := by
  ext j l
  by_cases hj : j = a
  · subst hj
    simp [transvection_mul_apply_same, updateRow_self]
  · rw [transvection_mul_apply_of_ne (ha := hj), updateRow_ne hj]

omit [NeZero p] in
theorem block_triangular_matrix_preserves_linear_independence {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)} (hu : M.BlockTriangular id)
    (hd : ∀ j, M j j = 1) (x : witt_vector_over_Zp p) : matrix_linear_independent (scaled_matrix_def M * binomial_lower_triangular_matrix r x) := by
  refine witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies ?_
  have hs : (scaled_matrix_def M).BlockTriangular id := fun j l h => by simp only [scaled_matrix_def, Matrix.of_apply, hu h, mul_zero]
  rw [Matrix.det_mul, Matrix.det_of_upperTriangular hs, elementary_matrix_det_eq_one]
  simp [scaled_matrix_def, hd]

theorem transvection_times_block_triangular_preserves_invariants (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (hic : nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c U)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) (i : Fin r) (y : witt_vector_over_Zp p)
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (scaled_matrix_def M * binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) = ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ξ Z (scaled_matrix_def (transvection i.castSucc i.succ y * M) * binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) =
        ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(transvection_block_triangular_2 i y).mul hu, fun j => ?_, ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have kernel_nonzero_2 : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
    have hw := block_triangular_matrix_preserves_linear_independence hu hd x
    have hs := hξ.2.rel_update Z (scaled_matrix_def M * binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) i.castSucc i.succ 1 y kernel_nonzero_2 one_point_weighted_sum_probabilistic_independence_bounds hw
      (fun k => step_function_eq_cell_ae hUI ok hc hic i k)
    rw [pow_one] at hs
    rw [scaled_transvection_mul_commute hu, Matrix.mul_assoc, transvection_mul_update_row]
    exact hs.trans hm

theorem xi_well_defined_mod_coeff0 (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (hic : nondecreasing_with_shifted_j p (scalar_multiple_of_set_sequence c U)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {x x' : witt_vector_over_Zp p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) = ξ Z (binomial_lower_triangular_matrix r x') (core_morphism_map (m + 1) c) := by
  obtain ⟨y, hy⟩ := witt_vector_fundamentals.witt_vector_teichmuller_main_properties.teichmuller_unit_factorization.p_divides_zero_coeff_witt_vector (x := x' - x) (by
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      hx, sub_self])
  have hQ := induction_principle_cone_evaluation_bounds_3 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (scaled_matrix_def M * binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) = ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c))
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j, by rw [scaled_matrix_preserves_identity, Matrix.one_mul]⟩
    (fun M i t hM => transvection_times_block_triangular_preserves_invariants S hUI ok hξ hc hic one_point_weighted_sum_probabilistic_independence_bounds x M i t hM) y
  have hx' : x' = (p : witt_vector_over_Zp p) * y + x := by rw [← hy]; ring
  rw [hx', ← multiplicative_cone_evaluation_bounds_3, ← scaled_matrix_of, hQ.2.2]

end spectral_character_approximation.cone_evaluation_bounds.transvection_block_triangular
