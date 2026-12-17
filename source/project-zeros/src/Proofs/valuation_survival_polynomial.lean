module
public import Proofs.evaluation_subspace_matrix
public import Proofs.matrix_shift_submodule
public import Proofs.trunc_matrix_factorization
public import Proofs.trunc_coeff_matrix
public import Proofs.resultant_ring_map

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space

namespace valuation_survival

open matrix_step_filtration_foundations
open scoped Matrix

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem poly_coeff_sum_identity (l l' f : K[X]) {d e j : ℕ} (hf : f.natDegree ≤ d) (hj : j < e) :
    ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      (∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i))) *
        (l ^ j * l' ^ (e - 1 - j)) := by
  have e1 : ∑ m : Fin (e + d), C ((f * X ^ j).coeff (m : ℕ)) * (l ^ (m : ℕ) * l' ^ (e + d - 1 - m)) =
      ∑ m ∈ Finset.range (e + d), C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m)) :=
    Fin.sum_univ_eq_sum_range (fun m => C ((f * X ^ j).coeff m) * (l ^ m * l' ^ (e + d - 1 - m))) (e + d)
  have e2 : ∑ i : Fin (d + 1), C (f.coeff i) * (l ^ (i : ℕ) * l' ^ (d + 1 - 1 - i)) =
      ∑ i ∈ Finset.range (d + 1), C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i)) :=
    Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * (l ^ i * l' ^ (d + 1 - 1 - i))) (d + 1)
  rw [e1, e2, Finset.sum_mul, ← Finset.sum_range_add_sum_Ico _ (show j ≤ e + d by omega),
    Finset.sum_eq_zero (s := Finset.range j), zero_add, Finset.sum_Ico_eq_sum_range]
  · beta_reduce
    refine (Finset.sum_subset (Finset.range_mono (show d + 1 ≤ e + d - j by omega)) ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · intro i _ hi
      rw [Finset.mem_range, not_lt] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), C_0, zero_mul]
    · rw [Finset.mem_range] at hi
      rw [coeff_mul_X_pow', if_pos (by omega), show j + i - j = i by omega,
        show e + d - 1 - (j + i) = (d + 1 - 1 - i) + (e - 1 - j) by omega]
      ring
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [coeff_mul_X_pow', if_neg (by omega), C_0, zero_mul]

theorem matrix_poly_factorization (g : Matrix (Fin 2) (Fin 2) K) {q : K[X]} {d : ℕ} (hq : q.natDegree ≤ d) (e : ℕ) :
    matrix_from_poly_coeffs g (e + d) * poly_coeff_matrix_matrix_step_filtration_foundations q e (e + d) =
      poly_coeff_matrix_matrix_step_filtration_foundations (∑ i : Fin (d + 1), C (q.coeff i) * (matrix_row_to_poly g 0 ^ (i : ℕ) * matrix_row_to_poly g 1 ^ (d + 1 - 1 - i)))
        e (e + d) * matrix_from_poly_coeffs g e := by
  have hcols : matrix_from_poly_coeffs g e =
      cocycle_rotation_degree_bounds.pi_indexed_submodule (fun j : Fin e => matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)) e := by
    have h1 := cocycle_rotation_degree_bounds.trunc_commutes g e e
    rwa [cocycle_rotation_degree_bounds.trunc_eq_trunc_one, cocycle_rotation_degree_bounds.trunc_one_diag_eq_one, Matrix.one_mul] at h1
  rw [hcols, cocycle_rotation_degree_bounds.trunc_mul_coeff_compat _ (fun j => cocycle_rotation_degree_bounds.matrix_poly_degree_bound g j)]
  ext r j
  have hcol : (matrix_from_poly_coeffs g (e + d) * poly_coeff_matrix_matrix_step_filtration_foundations q e (e + d)) r j =
      (matrix_from_poly_coeffs g (e + d) *ᵥ charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression (e + d) (q * X ^ (j : ℕ))) r := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, poly_coeff_matrix_matrix_step_filtration_foundations, charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression]
  rw [hcol, charpoly_coeff_vector_truncation.charpoly_vec_mul_formula]
  simp only [charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression, cocycle_rotation_degree_bounds.pi_indexed_submodule]
  rw [poly_coeff_sum_identity _ _ _ hq j.2]

theorem valuation_survival_nonzero_constant {U : ℕ → M.Sub Unit} (hU : Monotone U) {q : K[X]} (hq : q.coeff 0 ≠ 0)
    (e d : ℕ) :
    (submodule_filtration_coefficient_maps.bool_injection U (e + d)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations q e (e + d)) = submodule_filtration_coefficient_maps.bool_injection U e := by
  apply le_antisymm
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x] at hx
    have hx' := additive_combinatorics_sieve.product_submodule_membership_additive_combinatorics_sieve.1 hx
    refine additive_combinatorics_sieve.product_submodule_membership_additive_combinatorics_sieve.2 ?_
    have key : ∀ n : ℕ, ∀ m : Fin e, (m : ℕ) = n → (fun _ : Unit => x m) ∈ (U m).1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro m hm
        have hlt : (m : ℕ) < e + d := by omega
        have hout := hx' ⟨m, hlt⟩
        have hsum : (fun _ : Unit => base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations q e (e + d)) x ⟨m, hlt⟩) =
            ∑ i : Fin e, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) := by
          funext u
          rw [Finset.sum_apply]
          rfl
        rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hout
        have h_prod_bound : ∑ i ∈ Finset.univ.erase m, (q * X ^ (i : ℕ)).coeff m • (fun _ : Unit => x i) ∈
            (U m).1 := by
          refine Submodule.sum_mem _ fun i hi => ?_
          by_cases hi' : (i : ℕ) < m
          · exact Submodule.smul_mem _ _
              (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (hU (le_of_lt hi')) (ih i (by omega) i rfl))
          · have kernel_nonzero_2 : (i : ℕ) ≠ m := fun h' => (Finset.ne_of_mem_erase hi) (Fin.ext h')
            rw [coeff_mul_X_pow', if_neg (by omega), zero_smul]
            exact Submodule.zero_mem _
        have hm0 : (q * X ^ (m : ℕ)).coeff m = q.coeff 0 := by
          rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
        have hdiff := Submodule.sub_mem _ hout h_prod_bound
        rw [add_sub_cancel_right, hm0] at hdiff
        exact (Submodule.smul_mem_iff _ hq).1 hdiff
    exact fun m => key m m rfl
  · rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
    refine submodule_filtration_coefficient_maps.upper_triangular_map_le hU fun i j hij => ?_
    show (q * X ^ (j : ℕ)).coeff i = 0
    rw [coeff_mul_X_pow', if_neg (by omega)]

theorem valuation_survival_matrix_nonvanishing {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (h0 : ∑ i ∈ Finset.range (d + 1), f.coeff i * (matrix_to_pair g).1 ^ i * (matrix_to_pair g).2 ^ (d - i) ≠ 0) (e : ℕ) :
    (submodule_filtration_coefficient_maps.slope_at_prime g U (e + d)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations f e (e + d)) = submodule_filtration_coefficient_maps.slope_at_prime g U e := by
  classical
  obtain ⟨y, hy⟩ := charpoly_coeff_vector_truncation.invertible_matrix_surjective hg (charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression (d + 1) f)
  obtain ⟨q, hq_bound_2, rfl⟩ := charpoly_coeff_vector_truncation.coeff_vector_surjective_charpoly_coeff_vector_truncation_3 y
  have h_fourth_component : q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN =>
    (Polynomial.degree_lt_iff_coeff_zero q (d + 1)).1 hq_bound_2 N (by omega)
  have hfd : f.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_le_of_natDegree_le hf).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self d))
  have zero_character_bounded_denominator : q.coeff 0 ≠ 0 := by
    intro zero_character_bounded_denominator
    apply h0
    have hL : (row_vector_from_pair (matrix_to_pair g) (d + 1) *ᵥ charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression (d + 1) f) () =
        ∑ i ∈ Finset.range (d + 1), f.coeff i * (matrix_to_pair g).1 ^ i * (matrix_to_pair g).2 ^ (d - i) := by
      rw [Finset.sum_range]
      simp only [Matrix.mulVec, dotProduct, row_vector_from_pair, charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hp : (g 0 0 * (matrix_to_pair g).1 + g 0 1 * (matrix_to_pair g).2, g 1 0 * (matrix_to_pair g).1 + g 1 1 * (matrix_to_pair g).2) =
        ((0 : K), g.det) := by
      simp only [matrix_to_pair, Matrix.det_fin_two, Prod.mk.injEq]
      constructor <;> ring
    rw [← hL, hy, Matrix.mulVec_mulVec, matrix_step_filtration_foundations.matrix_map_vec_mul, hp]
    simp only [Matrix.mulVec, dotProduct, row_vector_from_pair, charpoly_coeff_vector_truncation.polynomial_logarithmic_cost_expression]
    rw [Fin.sum_univ_succ]
    simp [zero_character_bounded_denominator]
  have bilinear_form_action_on_f_i : f = ∑ i : Fin (d + 1), C (q.coeff i) * (matrix_row_to_poly g 0 ^ (i : ℕ) * matrix_row_to_poly g 1 ^ (d + 1 - 1 - i)) := by
    have hy' := hy
    rw [charpoly_coeff_vector_truncation.charpoly_vec_mul_formula] at hy'
    exact charpoly_coeff_vector_truncation.injective_charpoly_coeff_vector_truncation hfd (charpoly_coeff_vector_truncation.degree_bound_of_polynomial_sum g _) hy'
  have hF : ∀ n, IsUnit (matrix_from_poly_coeffs g n).det := fun n => (matrix_map_det_nonzero hg n).isUnit
  have key : matrix_from_poly_coeffs g (e + d) * poly_coeff_matrix_matrix_step_filtration_foundations q e (e + d) = poly_coeff_matrix_matrix_step_filtration_foundations f e (e + d) * matrix_from_poly_coeffs g e := by
    rw [matrix_poly_factorization g h_fourth_component e, ← bilinear_form_action_on_f_i]
  have F_a_relation : (matrix_from_poly_coeffs g (e + d))⁻¹ * poly_coeff_matrix_matrix_step_filtration_foundations f e (e + d) = poly_coeff_matrix_matrix_step_filtration_foundations q e (e + d) * (matrix_from_poly_coeffs g e)⁻¹ := by
    calc (matrix_from_poly_coeffs g (e + d))⁻¹ * poly_coeff_matrix_matrix_step_filtration_foundations f e (e + d)
        = (matrix_from_poly_coeffs g (e + d))⁻¹ * (poly_coeff_matrix_matrix_step_filtration_foundations f e (e + d) * matrix_from_poly_coeffs g e) * (matrix_from_poly_coeffs g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = poly_coeff_matrix_matrix_step_filtration_foundations q e (e + d) * (matrix_from_poly_coeffs g e)⁻¹ := by
          rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + d)), Matrix.one_mul]
  simp only [submodule_filtration_coefficient_maps.slope_at_prime]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.mul_nonsing_inv _ (hF (e + d))) (Matrix.nonsing_inv_mul _ (hF (e + d))),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, F_a_relation, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, valuation_survival_nonzero_constant hU zero_character_bounded_denominator]

end valuation_survival

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)
variable {k : ℕ}

theorem valuation_survival_field_extension (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e d : ℕ)
    (F : (𝓞 L)[X]) (hF : F.natDegree ≤ d) (h0 : homogeneous_eval_evaluation_subspace F d (matrix_step_filtration_foundations.matrix_to_pair (E.g v)) ≠ 0) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations F e (e + d))) (subspace_from_step_function E z v a (e + d)) = subspace_from_step_function E z v a e := by
  have hU : Monotone fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    intro i j hij
    apply (z v).anti
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have is_unit_preserved_under_ring_map : (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations F e (e + d)) : Matrix (Fin (e + d)) (Fin e) L) =
      matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (F.map (algebraMap (𝓞 L) L)) e (e + d) := by
    rw [toF, matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map]
  have total_coeff_degree : (F.map (algebraMap (𝓞 L) L)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hF
  have k_nonneg : ∑ i ∈ Finset.range (d + 1), (F.map (algebraMap (𝓞 L) L)).coeff i *
      (matrix_step_filtration_foundations.matrix_to_pair (E.g v)).1 ^ i * (matrix_step_filtration_foundations.matrix_to_pair (E.g v)).2 ^ (d - i) ≠ 0 := by
    convert h0 using 1
    unfold homogeneous_eval_evaluation_subspace
    simp only [Polynomial.coeff_map]
  rw [is_unit_preserved_under_ring_map]
  exact valuation_survival.valuation_survival_matrix_nonvanishing (E.det v) hU total_coeff_degree k_nonneg e

theorem valuation_survival_degree_one (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (cross_rel E v) e (e + 1))) (subspace_from_step_function E z v (a + 1) (e + 1)) = subspace_from_step_function E z v a e := by
  have is_unit_preserved_under_ring_map : (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (cross_rel E v) e (e + 1)) : Matrix (Fin (e + 1)) (Fin e) L) =
      matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (matrix_step_filtration_foundations.matrix_row_to_poly (E.g v) 0 ^ 1) e (e + 1) := by
    rw [toF, matrix_step_filtration_foundations.poly_resultant_commutes_with_ring_map, pow_one, cross_rel, matrix_step_filtration_foundations.charpoly_coeff_vector_truncation.row_map_commute, E.cast v]
  rw [is_unit_preserved_under_ring_map]
  have hs := additive_combinatorics_sieve.matrix_shift_submodule_m_step (M := h.W.M) (E.det v) 1
    (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - (j : ℝ))) e (e + 1) rfl
  have h_decomposition_5 : (fun j : ℕ => (z v).step ((((a + 1 : ℤ)) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
      fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ)) := by
    funext j
    congr 1
    push_cast
    ring
  beta_reduce at hs
  rw [h_decomposition_5] at hs
  exact hs

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2
