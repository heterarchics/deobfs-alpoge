module
public import Proofs.extended_variable_vector

@[expose] public section

namespace bounded_height_framework_2.V.homogeneous_aeval_and_localization

open MvPolynomial diophantine_approximation_height_bounds

variable (k : ℕ)

theorem derivation_quotient_rule_homogeneous_aeval_and_localization {K : Type} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : D (a / b) / (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  have key : D (a / b) = (D a - a / b * D b) / b := by
    rw [eq_div_iff hb]
    linear_combination -h
  rw [key]
  field_simp

theorem diagonal_plus_rank_one_det {K : Type} [Field K] (d w v : Fin k → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j).det =
      (∏ i, d i) * (1 + ∑ i, v i * (w i / d i)) := by
  have h : (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j) =
      Matrix.diagonal d * (1 + Matrix.replicateCol (Fin 1) (fun i => w i / d i) * Matrix.replicateRow (Fin 1) v) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs with hij
    · subst hij; field_simp [hd i]
    · field_simp [hd i]; ring
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun i => w i / d i) v
  rw [dotProduct] at h1
  convert h1 using 3
  ext i j
  simp [Matrix.mul_apply]

section iterated_pderiv_height

variable {k}

theorem poly_eval_at_zero_homogeneous_aeval_and_localization (j : Fin k) : derivation_basis_homogeneous_aeval_and_localization k j (image_in_ring_of_int k 0) = 0 := by
  simp [image_in_ring_of_int]

theorem poly_eval_at_shifted_index (i j : Fin k) :
    derivation_basis_homogeneous_aeval_and_localization k j (image_in_ring_of_int k i.castSucc.succ) = if i = j then 1 else 0 := by
  rw [image_in_ring_of_int, extended_var_succ_is_X, derivation_evaluates_on_variable]

theorem poly_eval_at_last (j : Fin k) : derivation_basis_homogeneous_aeval_and_localization k j (image_in_ring_of_int k (Fin.last (k + 1))) = -1 := by
  simp [image_in_ring_of_int, derivation_evaluates_on_variable]

end iterated_pderiv_height

def pair_index_construction_homogeneous_aeval_and_localization : Fin (k + 2) → Fin k → Fin (k + 2) × Fin (k + 2) :=
  Fin.cases (fun j => (j.castSucc.succ, Fin.last (k + 1)))
    (Fin.lastCases (motive := fun _ => Fin k → Fin (k + 2) × Fin (k + 2)) (fun j => (j.castSucc.succ, 0))
      (fun m j => if j = m then (Fin.last (k + 1), 0) else (j.castSucc.succ, 0)))

noncomputable def ratio_of_selected_entries (o : Fin (k + 2)) (j : Fin k) : mv_poly_fraction_ring_homogeneous_aeval_and_localization k :=
  image_in_ring_of_int k (pair_index_construction_homogeneous_aeval_and_localization k o j).1 / image_in_ring_of_int k (pair_index_construction_homogeneous_aeval_and_localization k o j).2

def sign_function_on_fin (o : Fin (k + 2)) : ℚ := if o = Fin.last (k + 1) then 1 else -1

section subalgebra_extension_existence

variable {k}

theorem normalized_poly_eval_diagonal (i j : Fin k) :
    derivation_basis_homogeneous_aeval_and_localization k j (image_in_ring_of_int k i.castSucc.succ) / image_in_ring_of_int k i.castSucc.succ =
      if i = j then (image_in_ring_of_int k i.castSucc.succ)⁻¹ else 0 := by
  rw [poly_eval_at_shifted_index]; split_ifs <;> simp

theorem normalized_poly_eval_last (j : Fin k) :
    derivation_basis_homogeneous_aeval_and_localization k j (image_in_ring_of_int k (Fin.last (k + 1))) / image_in_ring_of_int k (Fin.last (k + 1)) =
      -(image_in_ring_of_int k (Fin.last (k + 1)))⁻¹ := by
  rw [poly_eval_at_last, neg_div, one_div]

theorem poly_sequence_at_zero_is_one : image_in_ring_of_int k 0 = 1 := by simp [image_in_ring_of_int]

theorem product_splitting : ∏ i, image_in_ring_of_int k i =
    (∏ i : Fin k, image_in_ring_of_int k i.castSucc.succ) * image_in_ring_of_int k (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, poly_sequence_at_zero_is_one, one_mul, Fin.succ_last]

theorem sum_identity_homogeneous_aeval_and_localization : ∑ i : Fin k, image_in_ring_of_int k i.castSucc.succ =
    -1 - image_in_ring_of_int k (Fin.last (k + 1)) := by
  have h := image_extended_var_sum_zero k
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, poly_sequence_at_zero_is_one, Fin.succ_last] at h
  linear_combination h

theorem product_of_shifted_terms_nonzero : ∏ i : Fin k, image_in_ring_of_int k i.castSucc.succ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => image_extended_var_nonzero k _

theorem partial_fraction_decomposition_homogeneous_aeval_and_localization (o : Fin (k + 2)) (i j : Fin k) :
    derivation_basis_homogeneous_aeval_and_localization k j (ratio_of_selected_entries k o i) / ratio_of_selected_entries k o i =
      derivation_basis_homogeneous_aeval_and_localization k j (image_in_ring_of_int k (pair_index_construction_homogeneous_aeval_and_localization k o i).1) / image_in_ring_of_int k (pair_index_construction_homogeneous_aeval_and_localization k o i).1 -
        derivation_basis_homogeneous_aeval_and_localization k j (image_in_ring_of_int k (pair_index_construction_homogeneous_aeval_and_localization k o i).2) / image_in_ring_of_int k (pair_index_construction_homogeneous_aeval_and_localization k o i).2 :=
  derivation_quotient_rule_homogeneous_aeval_and_localization _ (image_extended_var_nonzero k _) (image_extended_var_nonzero k _)

theorem det_times_product_identity (o : Fin (k + 2)) :
    (Matrix.of fun i j => derivation_basis_homogeneous_aeval_and_localization k j (ratio_of_selected_entries k o i) / ratio_of_selected_entries k o i).det * ∏ i, image_in_ring_of_int k i =
      sign_function_on_fin k o * image_in_ring_of_int k o := by
  have hs0 := image_extended_var_nonzero k (Fin.last (k + 1))
  have height_of_finite_family_nonneg : ∀ i : Fin k, (image_in_ring_of_int k i.castSucc.succ)⁻¹ ≠ 0 :=
    fun i => inv_ne_zero (image_extended_var_nonzero k _)
  have hP := product_of_shifted_terms_nonzero (k := k)
  rw [product_splitting]
  induction o using Fin.cases with
  | zero =>
    have hM : (Matrix.of fun i j => derivation_basis_homogeneous_aeval_and_localization k j (ratio_of_selected_entries k 0 i) / ratio_of_selected_entries k 0 i) =
        Matrix.of fun i j => (if i = j then (image_in_ring_of_int k i.castSucc.succ)⁻¹ else 0) +
          (image_in_ring_of_int k (Fin.last (k + 1)))⁻¹ * 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, partial_fraction_decomposition_homogeneous_aeval_and_localization]
      simp only [pair_index_construction_homogeneous_aeval_and_localization, Fin.cases_zero]
      rw [normalized_poly_eval_diagonal, normalized_poly_eval_last]
      ring
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h => by simpa using congrArg Fin.val h
    rw [hM, diagonal_plus_rank_one_det k _ _ _ height_of_finite_family_nonneg, Finset.prod_inv_distrib, sign_function_on_fin, if_neg h0, poly_sequence_at_zero_is_one]
    have hS : ∑ i : Fin k, 1 * ((image_in_ring_of_int k (Fin.last (k + 1)))⁻¹ / (image_in_ring_of_int k i.castSucc.succ)⁻¹) =
        (∑ i : Fin k, image_in_ring_of_int k i.castSucc.succ) / image_in_ring_of_int k (Fin.last (k + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hS, sum_identity_homogeneous_aeval_and_localization]
    field_simp
    ring
  | succ o =>
    induction o using Fin.lastCases with
    | last =>
      have hM : (Matrix.of fun i j => derivation_basis_homogeneous_aeval_and_localization k j (ratio_of_selected_entries k (Fin.last k).succ i) /
            ratio_of_selected_entries k (Fin.last k).succ i) =
          Matrix.of fun i j => (if i = j then (image_in_ring_of_int k i.castSucc.succ)⁻¹ else 0) + 0 * 0 := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, partial_fraction_decomposition_homogeneous_aeval_and_localization]
        simp only [pair_index_construction_homogeneous_aeval_and_localization, Fin.cases_succ, Fin.lastCases_last]
        rw [normalized_poly_eval_diagonal, poly_eval_at_zero_homogeneous_aeval_and_localization]
        ring
      rw [hM, diagonal_plus_rank_one_det k _ _ _ height_of_finite_family_nonneg, Finset.prod_inv_distrib, sign_function_on_fin, if_pos (Fin.succ_last k)]
      rw [Fin.succ_last]
      simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one, Rat.cast_one, one_mul]
      field_simp
    | cast m =>
      have hM : (Matrix.of fun i j => derivation_basis_homogeneous_aeval_and_localization k j (ratio_of_selected_entries k m.castSucc.succ i) /
            ratio_of_selected_entries k m.castSucc.succ i) =
          Matrix.of fun i j => (if i = j then (image_in_ring_of_int k i.castSucc.succ)⁻¹ else 0) +
            (if i = m then 1 else 0) * (-(image_in_ring_of_int k (Fin.last (k + 1)))⁻¹ -
              if j = m then (image_in_ring_of_int k m.castSucc.succ)⁻¹ else 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, partial_fraction_decomposition_homogeneous_aeval_and_localization]
        simp only [pair_index_construction_homogeneous_aeval_and_localization, Fin.cases_succ, Fin.lastCases_castSucc]
        by_cases hasFDeriv_im_of_hasDerivAt : i = m
        · subst hasFDeriv_im_of_hasDerivAt
          simp only [if_true]
          rw [normalized_poly_eval_last, poly_eval_at_zero_homogeneous_aeval_and_localization]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [if_neg hasFDeriv_im_of_hasDerivAt]
          rw [normalized_poly_eval_diagonal, poly_eval_at_zero_homogeneous_aeval_and_localization]
          ring
      have kernel_nonzero : m.castSucc.succ ≠ Fin.last (k + 1) := by
        rw [← Fin.succ_last]; exact fun h => (Fin.castSucc_lt_last m).ne (Fin.succ_injective _ h)
      rw [hM, diagonal_plus_rank_one_det k _ _ _ height_of_finite_family_nonneg, Finset.prod_inv_distrib, sign_function_on_fin, if_neg kernel_nonzero]
      have hS : ∑ i : Fin k, (-(image_in_ring_of_int k (Fin.last (k + 1)))⁻¹ -
            if i = m then (image_in_ring_of_int k m.castSucc.succ)⁻¹ else 0) *
            ((if i = m then 1 else 0) / (image_in_ring_of_int k i.castSucc.succ)⁻¹) =
          (-(image_in_ring_of_int k (Fin.last (k + 1)))⁻¹ - (image_in_ring_of_int k m.castSucc.succ)⁻¹) *
            image_in_ring_of_int k m.castSucc.succ := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [hS]
      have hm0 := image_extended_var_nonzero k m.castSucc.succ
      field_simp
      ring

theorem map_evaluation_formula (o : Fin (k + 2)) :
    @Eq (mv_poly_fraction_ring_homogeneous_aeval_and_localization k) ((pair_construction_homogeneous_aeval_and_localization k).determinant_ratio (ratio_of_selected_entries k o))
      (sign_function_on_fin k o * image_in_ring_of_int k o / ∏ i, image_in_ring_of_int k i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ => image_extended_var_nonzero k i)
    (det_times_product_identity o)

end subalgebra_extension_existence

end bounded_height_framework_2.V.homogeneous_aeval_and_localization
