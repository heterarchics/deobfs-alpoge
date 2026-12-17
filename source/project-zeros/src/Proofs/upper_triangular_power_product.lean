module
public import Proofs.evaluation_subspace_matrix
public import Proofs.house_bound_infrastructure
public import Proofs.house_norm_decomposition
public import Proofs.submodule_step_truncation
public import Proofs.submodule_pad_reindex
public import Proofs.submodule_matrix_rank_properties

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

namespace upper_triangular_structure

variable {h} {k : ℕ}

theorem coeff_zero_product_formula_upper_triangular_structure (E : h.matrix_family_structure k) : (theta_element E).coeff 0 = ∏ v, E.parameterized_level_map v 0 1 := by
  simp [theta_element, cross_rel, matrix_step_filtration_foundations.matrix_row_to_poly, coeff_zero_prod]

theorem coeff_zero_nonzero_block_diagonal_resultant (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) :
    algebraMap (𝓞 L) L ((theta_element E).coeff 0) ≠ 0 := by
  rw [coeff_zero_product_formula_upper_triangular_structure, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have boolean_component_weight := h₀.2 v
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, mul_zero, mul_one, zero_add] at boolean_component_weight
  rw [E.cast v] at boolean_component_weight
  simpa only [toF, Matrix.map_apply] using boolean_component_weight

theorem matrix_upper_off_diagonal_zero (E : h.matrix_family_structure k) (b : ℕ) {r m : Fin (matrix_dim k b)} (hrm : r < m) : power_product_matrix E b r m = 0 := by
  simp only [power_product_matrix, coeff_mul_X_pow']
  rw [if_neg (not_le.mpr (Fin.lt_def.mp hrm))]

theorem matrix_diagonal_formula (E : h.matrix_family_structure k) (b : ℕ) (m : Fin (matrix_dim k b)) :
    power_product_matrix E b m m = (theta_element E).coeff 0 ^ ((matrix_dim k b - 1 - m) / k) := by
  simp only [power_product_matrix, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]

theorem matrix_toF_upper_zero (E : h.matrix_family_structure k) (b : ℕ) {r m : Fin (matrix_dim k b)} (hrm : r < m) :
    (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) r m = 0 := by
  simp only [toF, Matrix.map_apply, matrix_upper_off_diagonal_zero E b hrm, map_zero]

theorem matrix_toF_diagonal_nonzero (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (b : ℕ) (m : Fin (matrix_dim k b)) :
    (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) m m ≠ 0 := by
  simp only [toF, Matrix.map_apply, matrix_diagonal_formula, map_pow]
  exact pow_ne_zero _ (coeff_zero_nonzero_block_diagonal_resultant E h₀)

theorem upper_triangular_det_nonzero {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) : B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B (by
    unfold Matrix.IsLowerTriangular Matrix.BlockTriangular
    intro i j hij
    exact hB i j hij)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

theorem upper_triangular_matvec_diagonal {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    {y : Fin r → h.W.M.W} {j : Fin r} (hy : ∀ m : Fin r, m < j → y m = 0) :
    entropy_decomposition_determinant.base_tag_true h.W.M.W B y j = B j j • y j := by
  rw [entropy_decomposition_determinant.mulVec_apply_x, Finset.sum_eq_single j]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hy m hlt, _root_.smul_zero]
    · rw [hB j m hgt, _root_.zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem submodule_map_smul_eq_map {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (A : h.W.M.Sub ι) : matroid_structure_entropy_decomposition_determinant_4.Sub.map (c • t) A = matroid_structure_entropy_decomposition_determinant_4.Sub.map t A := by
  apply Subtype.ext
  ext y
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, A.1.smul_mem c hx, by rw [entropy_decomposition_determinant.matrix_vec_mul_smul, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, A.1.smul_mem _ hx, ?_⟩
    rw [entropy_decomposition_determinant.matrix_vec_mul_smul, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

theorem lower_triangular_sub_map_invariant {r : ℕ} (B : Matrix (Fin r) (Fin r) L) (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (G : h.W.M.Sub (Fin r)) (i : ℕ) :
    submodule_step_entropy_bounds.chain_equals h i (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 B G) = submodule_step_entropy_bounds.chain_equals h i G := by
  by_cases hi : i < r
  · apply Subtype.ext
    ext c
    constructor
    · intro hc
      rw [submodule_step_entropy_bounds.pad_reindex_submodule_split.membership_unit_iff hi] at hc
      obtain ⟨y, hy, h0, hyc⟩ := hc
      have key : (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) ∈ (submodule_step_entropy_bounds.chain_equals h i G).1 := by
        rw [submodule_step_entropy_bounds.pad_reindex_submodule_split.membership_unit_iff hi]
        refine ⟨entropy_decomposition_determinant.base_tag_true h.W.M.W B y, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mp hy, fun j hj => ?_, ?_⟩
        · rw [upper_triangular_matvec_diagonal hB (fun m hm => h0 m (lt_trans (Fin.lt_def.mp hm) hj)), h0 j hj, _root_.smul_zero]
        · rw [upper_triangular_matvec_diagonal hB (fun m hm => h0 m (Fin.lt_def.mp hm)), hyc]
      have e : c = (B ⟨i, hi⟩ ⟨i, hi⟩)⁻¹ • (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) := by
        funext u
        simp [_root_.smul_smul, inv_mul_cancel₀ (hd _)]
      rw [e]
      exact Submodule.smul_mem _ _ key
    · intro hc
      rw [submodule_step_entropy_bounds.pad_reindex_submodule_split.membership_unit_iff hi] at hc
      obtain ⟨g, hg, h0, alg_elem_in_bot_over_alg_closed⟩ := hc
      have hg' : g ∈ ((matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 B G).map B).1 := by
        rw [entropy_decomposition_determinant.matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.map_inverse_map_id (upper_triangular_det_nonzero hB hd)]
        exact hg
      obtain ⟨y, hy, hyg⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hg'
      have hy0 : ∀ n, ∀ j : Fin r, (j : ℕ) = n → n < i → y j = 0 := by
        intro n
        refine Nat.strong_induction_on n ?_
        intro n ih j hjn hn
        have ideal_restriction_norm_bound : ∀ m : Fin r, m < j → y m = 0 := fun m hm =>
          ih m (by rw [← hjn]; exact Fin.lt_def.mp hm) m rfl (by have := Fin.lt_def.mp hm; omega)
        have hj := upper_triangular_matvec_diagonal hB ideal_restriction_norm_bound
        rw [hyg, h0 j (by omega)] at hj
        exact (_root_.smul_eq_zero.mp hj.symm).resolve_left (hd j)
      have key : (fun _ : Unit => y ⟨i, hi⟩) ∈ (submodule_step_entropy_bounds.chain_equals h i (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 B G)).1 := by
        rw [submodule_step_entropy_bounds.pad_reindex_submodule_split.membership_unit_iff hi]
        exact ⟨y, hy, fun j hj => hy0 _ j rfl hj, rfl⟩
      have hi' := upper_triangular_matvec_diagonal (j := ⟨i, hi⟩) hB (fun m hm => hy0 _ m rfl (Fin.lt_def.mp hm))
      rw [hyg, alg_elem_in_bot_over_alg_closed] at hi'
      have e : c = B ⟨i, hi⟩ ⟨i, hi⟩ • (fun _ : Unit => y ⟨i, hi⟩) := by
        funext u
        simpa using hi'
      rw [e]
      exact Submodule.smul_mem _ _ key
  · have e : submodule_step_entropy_bounds.sub_truncate h i (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 B G) = submodule_step_entropy_bounds.sub_truncate h i G := by
      apply Subtype.ext
      ext x
      have hx : x = 0 := funext fun j => absurd j.isLt (by omega)
      subst hx
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    unfold submodule_step_entropy_bounds.chain_equals
    rw [e]

theorem toF_matrix_det_nonzero (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (b : ℕ) :
    (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L).det ≠ 0 :=
  upper_triangular_det_nonzero (fun _ _ hij => matrix_toF_upper_zero E b hij) (matrix_toF_diagonal_nonzero E h₀ b)

theorem matrix_product_scalar_map {κ μ ι : Type} [Fintype μ] (A : Matrix κ μ (𝓞 L)) (B : Matrix μ ι (𝓞 L)) (c : 𝓞 L)
    (P : Matrix κ ι (𝓞 L)) (hAB : ∀ i j, ∑ m, A i m * B m j = c * P i j) :
    (toF A * toF B : Matrix κ ι L) = algebraMap (𝓞 L) L c • toF P := by
  ext i j
  show ∑ m, (toF A : Matrix κ μ L) i m * (toF B : Matrix μ ι L) m j = (algebraMap (𝓞 L) L c • toF P) i j
  simp only [toF, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← map_mul, ← hAB i j, map_sum]
  simp only [map_mul]

end upper_triangular_structure

theorem toF_matrix_mulVec_injective {k : ℕ} (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (b : ℕ) :
    Function.Injective (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact upper_triangular_structure.toF_matrix_det_nonzero E h₀ b

theorem component_equality {k : ℕ} (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (z : Fin k → h.W.M.F) (b i : ℕ) :
    submodule_step_entropy_bounds.chain_equals h i (full_subspace h E z b) = submodule_step_entropy_bounds.chain_equals h i (combined_subspace h E z b) := by
  unfold full_subspace
  exact upper_triangular_structure.lower_triangular_sub_map_invariant _ (fun _ _ hij => upper_triangular_structure.matrix_toF_upper_zero E b hij)
    (upper_triangular_structure.matrix_toF_diagonal_nonzero E h₀ b) _ i

theorem house_bound_with_inverse_matrix (k H : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : h.matrix_family_structure k), E.H ≤ H → E.twisted_all_steps_in_complement (0, 1) → ∀ b : ℕ,
    ∃ Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) (𝓞 L),
      (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) * toF Q = (((theta_element E).coeff 0 : 𝓞 L) : L) ^ matrix_dim k b • toF (dual_matrix E b) ∧
        ∀ r p, NumberField.house ((Q r p : 𝓞 L) : L) ≤ C ^ matrix_dim k b := by
  obtain ⟨power_equivalence_condition, h_h_bound⟩ : ∃ power_equivalence_condition : ℝ, power_equivalence_condition = max 1 (H : ℝ) := ⟨_, rfl⟩
  have h_one_le_pow_18 : 1 ≤ power_equivalence_condition := h_h_bound ▸ le_max_left _ _
  obtain ⟨K, h_k_def_2⟩ : ∃ K : ℝ, K = house_norm_bounded_decomposition.valuation_bound_formula power_equivalence_condition k := ⟨_, rfl⟩
  have hp : 0 ≤ (2 * power_equivalence_condition) ^ k := pow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by
    rw [h_k_def_2]
    unfold house_norm_bounded_decomposition.valuation_bound_formula
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith) zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hp))
  refine ⟨max 1 ((2 * power_equivalence_condition) ^ k) * max 1 K,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro E morphism_point h₀ b
  by_cases diophantine_approximation_property_holds_integral_extension_auto : k = 0 ∨ b = 0
  · have he : matrix_dim k b = 0 := by
      rcases diophantine_approximation_property_holds_integral_extension_auto with rfl | rfl <;> simp [matrix_dim]
    refine ⟨0, ?_, fun r _ => absurd r.isLt (by omega)⟩
    ext r p
    exact absurd r.isLt (by omega)
  push_neg at diophantine_approximation_property_holds_integral_extension_auto
  obtain ⟨transition_matrix_existence, corollary_Q⟩ := diophantine_approximation_property_holds_integral_extension_auto
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr transition_matrix_existence
  have he1 : 1 ≤ matrix_dim k b :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.pos_of_ne_zero transition_matrix_existence)) (Nat.pos_of_ne_zero corollary_Q)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v i j, house_norm_bounded_decomposition.house_norm (E.parameterized_level_map v i j) ≤ power_equivalence_condition := fun v i j =>
    (E.bound v i j).trans ((Nat.cast_le.mpr morphism_point).trans (h_h_bound ▸ le_max_right _ _))
  have h_p_def_3 : theta_element E = ∏ v ∈ Finset.univ, (C (E.parameterized_level_map v 0 0) * X + C (E.parameterized_level_map v 0 1)) := rfl
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have hP : theta_element E = C ((theta_element E).coeff 0) +
      X * ∑ l ∈ Finset.range k, C ((theta_element E).coeff (l + 1)) * X ^ l := by
    refine house_norm_bounded_decomposition.poly_decompose_degree_le_k ?_
    have := house_norm_bounded_decomposition.nat_degree_product_linear (Finset.univ : Finset (Fin k)) (fun v => E.parameterized_level_map v 0 0)
      (fun v => E.parameterized_level_map v 0 1)
    rw [hcard] at this
    rw [h_p_def_3]
    exact this
  have hK : ∀ a' b' : 𝓞 L, house_norm_bounded_decomposition.house_norm a' ≤ power_equivalence_condition → house_norm_bounded_decomposition.house_norm b' ≤ power_equivalence_condition →
      house_norm_bounded_decomposition.house_norm ((theta_element E).coeff 0) * house_norm_bounded_decomposition.house_norm a' + house_norm_bounded_decomposition.house_norm b' *
        (house_norm_bounded_decomposition.house_norm ((theta_element E).coeff 0) + 1 +
          ∑ l ∈ Finset.range k, house_norm_bounded_decomposition.house_norm ((theta_element E).coeff (l + 1))) ≤ K := by
    intro a' b' ha hb
    have := house_norm_bounded_decomposition.difference_lower_bound (Finset.univ : Finset (Fin k)) (fun v => E.parameterized_level_map v 0 0) (fun v => E.parameterized_level_map v 0 1)
      (by linarith) (fun v _ => homogeneous_poly_eval_bound_galois_valuation_analytic_structure v 0 0) (fun v _ => homogeneous_poly_eval_bound_galois_valuation_analytic_structure v 0 1) ha hb
    rw [hcard, ← h_k_def_2] at this
    exact this
  have hπ : house_norm_bounded_decomposition.house_norm ((theta_element E).coeff 0) ≤ (2 * power_equivalence_condition) ^ k := by
    have := house_norm_bounded_decomposition.coeff_bound_product_linear (Finset.univ : Finset (Fin k)) (fun v => E.parameterized_level_map v 0 0)
      (fun v => E.parameterized_level_map v 0 1) (by linarith) (fun v _ => homogeneous_poly_eval_bound_galois_valuation_analytic_structure v 0 0) (fun v _ => homogeneous_poly_eval_bound_galois_valuation_analytic_structure v 0 1) 0
    rw [hcard] at this
    exact this
  have hrep : ∀ p : Fin k × Fin (2 * b), ∃ q : ℕ → 𝓞 L,
      C ((theta_element E).coeff 0) ^ (matrix_dim k b - 1) * (cross_rel E p.1 ^ (p.2 : ℕ) * linear_polynomial_from_element E p.1 ^ (2 * b - 1 - p.2) *
        ∏ v' ∈ Finset.univ.erase p.1, cross_rel E v' ^ (2 * b)) =
        ∑ m ∈ Finset.range (matrix_dim k b - 1 + 1), C (q m) * house_norm_bounded_decomposition.basis_poly_term (theta_element E) k (matrix_dim k b - 1) m ∧
      ∑ m ∈ Finset.range (matrix_dim k b - 1 + 1), house_norm_bounded_decomposition.house_norm (q m) ≤ K ^ (matrix_dim k b - 1) := by
    rintro ⟨v, i⟩
    have hi : (i : ℕ) < 2 * b := i.isLt
    have r1 := (house_norm_bounded_decomposition.predicate_base_case_house_norm_bounded_decomposition (P := theta_element E) (k := k) ((theta_element E).coeff 0)).predicate_iterate_n_steps hk hP
      (E.parameterized_level_map v 0 0) (E.parameterized_level_map v 0 1) (hK _ _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure v 0 0) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure v 0 1)) (i : ℕ)
    have r2 := r1.predicate_iterate_n_steps hk hP (E.parameterized_level_map v 1 0) (E.parameterized_level_map v 1 1) (hK _ _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure v 1 0) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure v 1 1))
      (2 * b - 1 - i)
    have real_inequality_convexity := r2.predicate_finite_product_bound hk hP (Finset.univ.erase v) (fun v' => E.parameterized_level_map v' 0 0) (fun v' => E.parameterized_level_map v' 0 1)
      (fun v' _ => hK _ _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure v' 0 0) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure v' 0 1)) (2 * b)
    have hce : (Finset.univ.erase v).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), hcard]
    rw [hce] at real_inequality_convexity
    have hD : 0 + (i : ℕ) + (2 * b - 1 - i) + (k - 1) * (2 * b) = matrix_dim k b - 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e : 2 * (k' + 1) * b = k' * (2 * b) + 2 * b := by ring
      simp only [matrix_dim, Nat.add_sub_cancel, e]
      omega
    rw [hD] at real_inequality_convexity
    obtain ⟨q, hq, hqb⟩ := real_inequality_convexity
    refine ⟨q, ?_, hqb.trans (le_of_eq ?_)⟩
    · rw [← hq]
      simp only [cross_rel, linear_polynomial_from_element, matrix_step_filtration_foundations.matrix_row_to_poly, one_mul]
    · rw [← hD]
      ring
  choose q hq hqb using hrep
  have key : ∀ (r : Fin (matrix_dim k b)) (p : Fin k × Fin (2 * b)),
      ∑ m : Fin (matrix_dim k b), power_product_matrix E b r m * ((theta_element E).coeff 0 * q p m) =
        (theta_element E).coeff 0 ^ matrix_dim k b * dual_matrix E b r p := by
    intro r p
    have h1 := congrArg (fun F => Polynomial.coeff F (r : ℕ)) (hq p)
    simp only [finset_sum_coeff, coeff_C_mul, ← C_pow] at h1
    rw [Nat.sub_add_cancel he1] at h1
    have h2 : ∑ m : Fin (matrix_dim k b), power_product_matrix E b r m * ((theta_element E).coeff 0 * q p m) =
        (theta_element E).coeff 0 * ∑ m ∈ Finset.range (matrix_dim k b),
          q p m * (house_norm_bounded_decomposition.basis_poly_term (theta_element E) k (matrix_dim k b - 1) m).coeff r := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m => (theta_element E).coeff 0 *
        (q p m * (house_norm_bounded_decomposition.basis_poly_term (theta_element E) k (matrix_dim k b - 1) m).coeff r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [power_product_matrix, house_norm_bounded_decomposition.basis_poly_term]
      ring
    have h3 : (theta_element E).coeff 0 ^ matrix_dim k b = (theta_element E).coeff 0 * (theta_element E).coeff 0 ^ (matrix_dim k b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, ← h1, h3]
    simp only [dual_matrix]
    ring
  refine ⟨fun r p => (theta_element E).coeff 0 * q p r, ?_, ?_⟩
  · have M := upper_triangular_structure.matrix_product_scalar_map (power_product_matrix E b) (fun r p => (theta_element E).coeff 0 * q p r) _ (dual_matrix E b) key
    rw [map_pow] at M
    exact M
  · intro r p
    have integral_valued_implies_bounded_denominator : house_norm_bounded_decomposition.house_norm (q p r) ≤ K ^ (matrix_dim k b - 1) :=
      (Finset.single_le_sum (fun m _ => house_norm_bounded_decomposition.house_norm_nonneg_house_norm_bounded_decomposition (q p m))
        (Finset.mem_range.mpr (by have := r.isLt; omega))).trans (hqb p)
    have hA : (2 * power_equivalence_condition) ^ k ≤ max 1 ((2 * power_equivalence_condition) ^ k) := le_max_right _ _
    have hM : K ^ (matrix_dim k b - 1) ≤ max 1 K ^ (matrix_dim k b - 1) := pow_le_pow_left₀ hK0 (le_max_right _ _) _
    have hA1 : max 1 ((2 * power_equivalence_condition) ^ k) ≤ max 1 ((2 * power_equivalence_condition) ^ k) ^ matrix_dim k b :=
      le_self_pow₀ (le_max_left _ _) (by omega)
    have hM1 : max 1 K ^ (matrix_dim k b - 1) ≤ max 1 K ^ matrix_dim k b := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have h_poly_coeff_nonneg : 0 ≤ max 1 ((2 * power_equivalence_condition) ^ k) ^ matrix_dim k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have omega1_relation : 0 ≤ max 1 K ^ matrix_dim k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    calc NumberField.house ((((theta_element E).coeff 0 * q p r : 𝓞 L)) : L)
        ≤ house_norm_bounded_decomposition.house_norm ((theta_element E).coeff 0) * house_norm_bounded_decomposition.house_norm (q p r) := house_norm_bounded_decomposition.house_norm_mul_le_house_norm_bounded_decomposition _ _
      _ ≤ (2 * power_equivalence_condition) ^ k * K ^ (matrix_dim k b - 1) := mul_le_mul hπ integral_valued_implies_bounded_denominator (house_norm_bounded_decomposition.house_norm_nonneg_house_norm_bounded_decomposition _) hp
      _ ≤ max 1 ((2 * power_equivalence_condition) ^ k) ^ matrix_dim k b * max 1 K ^ matrix_dim k b :=
          mul_le_mul (hA.trans hA1) (hM.trans hM1) (pow_nonneg hK0 _) h_poly_coeff_nonneg
      _ = (max 1 ((2 * power_equivalence_condition) ^ k) * max 1 K) ^ matrix_dim k b := (mul_pow _ _ _).symm

theorem sub_map_Q_equals {k : ℕ} (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (z : Fin k → h.W.M.F) (b : ℕ)
    (Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) (𝓞 L)) {c : L} (hc : c ≠ 0)
    (hQ : (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) * toF Q = c • toF (dual_matrix E b)) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF Q) (evaluation_subspace h z b) = full_subspace h E z b := by
  have det_bound_divisibility := upper_triangular_structure.toF_matrix_det_nonzero E h₀ b
  replace hQ : (toF (power_product_matrix E b) * toF Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) = c • toF (dual_matrix E b) := hQ
  unfold full_subspace
  rw [eq_submap_composition, entropy_decomposition_determinant.matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.inverse_map_of_invertible det_bound_divisibility, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  have hPb : (toF (dual_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) =
      c⁻¹ • (toF (power_product_matrix E b) * toF Q : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) L) := by
    have := congrArg (fun M => c⁻¹ • M) hQ
    simp only [_root_.smul_smul, inv_mul_cancel₀ hc, _root_.one_smul] at this
    exact this.symm
  rw [hPb, Matrix.mul_smul, upper_triangular_structure.submodule_map_smul_eq_map (inv_ne_zero hc)]
  congr 1
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr det_bound_divisibility)).symm

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
