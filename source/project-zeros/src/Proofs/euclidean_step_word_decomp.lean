module
public import Proofs.rat_integral_functional
public import Proofs.basis_matrix_lift_properties
public import Proofs.padic_measure_submodule
public import Proofs.submodule_convolution_bound
public import Proofs.vandermonde_submodule_bound
public import Proofs.padic_log_valuation_bounds
public import Proofs.coprime_matrix_submodule

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations
namespace smith_normal_form_elementary_operations
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem basis_coord_scalar_mul {D : Type} [Fintype D] (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type} (u : ℤ)
    (t : Matrix m n (𝓞 L)) : basis_matrix_lift ω ((u : 𝓞 L) • t) = u • basis_matrix_lift ω t := by
  ext p q
  simp only [basis_matrix_lift, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

omit [NumberField L] [IsGalois ℚ L] in
theorem toF_integral_basis_eq (Q : ℕ) (n : ℕ) :
    toF (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) n) = matrix_step_filtration_foundations.row_vector_from_pair ((Q : L), (1 : L)) n := by
  ext u i
  simp [toF, matrix_step_filtration_foundations.row_vector_from_pair]

omit [NumberField L] [IsGalois ℚ L] in
theorem toF_preserves_euclidean_step (α β : 𝓞 L) (n : ℕ) :
    toF (matrix_step_filtration_foundations.bidiagonal_matrix α β n) = matrix_step_filtration_foundations.bidiagonal_matrix (algebraMap (𝓞 L) L α) (algebraMap (𝓞 L) L β) n := by
  ext i j
  simp only [toF, matrix_step_filtration_foundations.bidiagonal_matrix, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem int_euclidean_step_matrix_coeq (α β : ℤ) (n : ℕ) :
    (tocomputable_with_exp_bound (matrix_step_filtration_foundations.bidiagonal_matrix α β n) : Matrix _ _ (𝓞 L)) = matrix_step_filtration_foundations.bidiagonal_matrix (α : 𝓞 L) (β : 𝓞 L) n := by
  ext i j
  simp only [tocomputable_with_exp_bound, matrix_step_filtration_foundations.bidiagonal_matrix, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem euclidean_step_neg_decomposition (Q v : ℕ) (n : ℕ) :
    matrix_step_filtration_foundations.bidiagonal_matrix (1 : 𝓞 L) (-(Q : 𝓞 L)) n =
      matrix_step_filtration_foundations.bidiagonal_matrix (1 : 𝓞 L) (v : 𝓞 L) n + ((-((Q : ℤ) + (v : ℤ)) : ℤ) : 𝓞 L) • matrix_step_filtration_foundations.bidiagonal_matrix (0 : 𝓞 L) 1 n := by
  ext i j
  simp only [matrix_step_filtration_foundations.bidiagonal_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem elementary_matrix_entries {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) :
    E.tomatrix_step_function_data_structure.g v 0 0 = 1 ∧ E.tomatrix_step_function_data_structure.g v 0 1 = ((v : ℕ) : L) ∧ E.tomatrix_step_function_data_structure.g v 1 0 = 0 ∧ E.tomatrix_step_function_data_structure.g v 1 1 = 1 := by
  rw [E.cast v, hg v]
  simp [toF]

theorem elementary_matrix_column_operation {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {c : L} (hc : c ≠ 0) : E.tomatrix_step_function_data_structure.twisted_all_steps_in_complement (c * Q, c) := by
  refine ⟨fun h0 => hc (congrArg Prod.snd h0), fun v => ?_⟩
  obtain ⟨h_val_bound_8, height_zero_one_bound_2, -, -⟩ := elementary_matrix_entries E hg v
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_val_bound_8, height_zero_one_bound_2]
  have kernel_nonzero_2 : ((Q + (v : ℕ) : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at kernel_nonzero_2
  have : 1 * (c * (Q : L)) + ((v : ℕ) : L) * c = c * ((Q : L) + ((v : ℕ) : L)) := by ring
  rw [this]
  exact mul_ne_zero hc kernel_nonzero_2

theorem smith_normal_form_multiset_monotone {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (e : ℕ)
    {m m' : Multiset (Fin k)} (hm : m ≤ m') : submodule_from_data_additive_combinatorics_sieve D e m e ≤ submodule_from_data_additive_combinatorics_sieve D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (submodule_cons_monotone D (by omega) a)

theorem smith_form_gauss_word_identity {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he : e ≤ 2 * E.total_rank_sum + 1) {m : Multiset (Fin k)} (hm : m ≤ doubled_univ_multiset E.tomatrix_step_function_data_structure) :
    (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure e m e).map (matrix_step_filtration_foundations.row_vector_from_pair ((Q : L), (1 : L)) e) =
      (E.step_infimum_submodule e).map (matrix_step_filtration_foundations.row_vector_from_pair ((Q : L), (1 : L)) e) := by
  have hoff : E.tomatrix_step_function_data_structure.twisted_all_steps_in_complement ((Q : L), 1) := by simpa using elementary_matrix_column_operation E hg hQ (one_ne_zero : (1 : L) ≠ 0)
  have htop : (E.tomatrix_step_function_data_structure.full_convolution_bound e e).map (matrix_step_filtration_foundations.row_vector_from_pair ((Q : L), (1 : L)) e) =
      (E.step_infimum_submodule e).map (matrix_step_filtration_foundations.row_vector_from_pair ((Q : L), (1 : L)) e) := by
    rw [← E.tomatrix_step_function_data_structure.div_pow_map_eq_map e hoff.1, E.tomatrix_step_function_data_structure.eq_map_step_submodule_rank_defects e hoff]
  refine le_antisymm ?_ ?_
  · rw [← htop, ← submodule_doubled_univ E.tomatrix_step_function_data_structure he]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (smith_normal_form_multiset_monotone E.tomatrix_step_function_data_structure e hm)
  · have := smith_normal_form_multiset_monotone E.tomatrix_step_function_data_structure e (Multiset.zero_le m)
    rw [submodule_empty_multiset] at this
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ this


theorem coordinate_map_submodule_image {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix κ ι (𝓞 L)) (S : h.W.M.Sub ι) :
    matroid_structure_entropy_decomposition_determinant_3.g_S_bound (basis_matrix_lift h.ω X) (h.e ι S) = h.e κ (S.map (toF X)) := by
  change matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω X)) (h.e ι S) = _
  rw [show matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω X) = basis_matrix_lift h.b (toF X) from (field_matrix_toF_int_cast_map h.ω h.b h.b_eq X).symm, h.e_map]

theorem single_element_inequality_bound {k : ℕ} (E : h.matrix_family_structure k) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.total_rank_sum + 1) (ℓ : Nat.Primes) (v : Fin k)
    (m : Multiset (Fin k)) (hm : v ::ₘ m ≤ doubled_univ_multiset E.tomatrix_step_function_data_structure) :
    h.A.prime_local_relation_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))) +
      (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) *
        ENNReal.ofReal (finite_strict_complete_distance.is_pow_of_succ (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))) -
          finite_strict_complete_distance.is_pow_of_succ (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1)))) ≤
    h.A.prime_local_relation_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))) := by
  classical
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  obtain ⟨h_val_bound_8, height_zero_one_bound_2, eval_sum_result, hd_one_one⟩ := elementary_matrix_entries E hg v
  obtain ⟨s0, hs0⟩ := euclidean_step_telescoping_bounds.coprime_matrix_left_inverse (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) d
  have hu : (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := by omega
  have hX : basis_matrix_lift h.ω (matrix_step_filtration_foundations.bidiagonal_matrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d) -
      ((Q : ℤ) + ((v : ℕ) : ℤ)) • basis_matrix_lift h.ω (matrix_step_filtration_foundations.bidiagonal_matrix (0 : 𝓞 L) 1 d) =
      basis_matrix_lift h.ω (matrix_step_filtration_foundations.bidiagonal_matrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
    rw [euclidean_step_neg_decomposition Q v d, map_additive_on_matrix_sum, basis_coord_scalar_mul, neg_smul, ← sub_eq_add_neg]
  refine ennreal_padic_bound.padic_val_inequality_submodule ℓ _ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.bidiagonal_matrix (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d))
    (basis_matrix_lift h.ω (matrix_step_filtration_foundations.bidiagonal_matrix (0 : 𝓞 L) 1 d)) _ hu (basis_matrix_lift h.ω (tocomputable_with_exp_bound s0)) ?_
    (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) d)) ?_ ?_ ?_ ?_ ?_
  ·
    have hO : matrix_step_filtration_foundations.bidiagonal_matrix (1 : 𝓞 L) (-(Q : 𝓞 L)) d = tocomputable_with_exp_bound (matrix_step_filtration_foundations.bidiagonal_matrix (1 : ℤ) (-(Q : ℤ)) d) := by
      rw [int_euclidean_step_matrix_coeq]; simp
    rw [hX, ← map_multiplicative_on_matrix_product, hO, ← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero _) (map_one _), map_preserves_identity_field_valuation_galois]
  · exact OrderHomClass.mono (h.e _) (submodule_cons_monotone E.tomatrix_step_function_data_structure (by omega) v)
  · rw [coordinate_map_submodule_image, coordinate_map_submodule_image, toF_integral_basis_eq, smith_form_gauss_word_identity E hg hQ hd ((Multiset.le_cons_self m v).trans hm),
      smith_form_gauss_word_identity E hg hQ hd hm]
  · rw [hX, coordinate_map_submodule_image, toF_preserves_euclidean_step]
    simp only [map_one, map_neg, map_natCast]
    change h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1)) ⊓
      matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))) ⊥ = _
    rw [show matrix_map_int_to_ring ℚ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) =
        basis_matrix_lift h.b (toF (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) from (field_matrix_toF_int_cast_map h.ω h.b h.b_eq _).symm,
      toF_integral_basis_eq]
    have hb : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (basis_matrix_lift h.b (matrix_step_filtration_foundations.row_vector_from_pair ((Q : L), (1 : L)) (d + 1))) (⊥ : h.A.M.Sub (Unit × h.D)) =
        h.e _ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.row_vector_from_pair ((Q : L), (1 : L)) (d + 1)) ⊥) := by
      rw [h.filter_extension, map_bot]
    rw [hb, ← map_inf]
    congr 1
    have h_twisted : E.tomatrix_step_function_data_structure.twisted_all_steps_in_complement (-(Q : L), -(1 : L)) := by
      simpa using elementary_matrix_column_operation E hg hQ (neg_ne_zero.2 one_ne_zero : (-1 : L) ≠ 0)
    have hBc := submodule_map_truncation E.tomatrix_step_function_data_structure (α := (1 : L)) (β := -(Q : L)) h_twisted hcard
    rw [submodule_orthogonal_complement_eq_map (by simp : ((Q : L), (1 : L)) ≠ 0) d]
    dsimp only
    rw [← hBc, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_comm]
  · rw [coordinate_map_submodule_image, toF_preserves_euclidean_step]
    apply OrderHomClass.mono (h.e _)
    simp only [map_one, map_natCast]
    rw [submodule_cons_recursion E.tomatrix_step_function_data_structure (d + 1) v m d, h_val_bound_8, height_zero_one_bound_2]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le _ _
  · rw [coordinate_map_submodule_image, toF_preserves_euclidean_step]
    apply OrderHomClass.mono (h.e _)
    simp only [map_zero, map_one]
    exact submodule_map_shift_bound E.tomatrix_step_function_data_structure hcard 0 1


theorem convex_combination_bound_smith_normal_form_elementary_operations {k : ℕ} (E : h.matrix_family_structure k) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.total_rank_sum + 1) (m : Multiset (Fin k))
    (hm : m ≤ doubled_univ_multiset E.tomatrix_step_function_data_structure) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = finite_strict_complete_distance.is_pow_of_succ (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))) - finite_strict_complete_distance.is_pow_of_succ (h.e _ (E.step_infimum_submodule (d + 1))) ∧
      ∀ ℓ : Nat.Primes, h.A.prime_local_relation_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.prime_local_relation_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.step_infimum_submodule (d + 1))) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ => le_rfl, ?_, fun ℓ => ?_⟩
    · simp [submodule_empty_multiset]
    · simp [submodule_empty_multiset]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, hτ⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    have height_zero_one_bound_2 := OrderHomClass.mono (h.e (Fin (d + 1)))
      (submodule_cons_monotone E.tomatrix_step_function_data_structure (e := d + 1) (N := d + 1) (m := m) (by omega) v)
    set Δ : ℝ := finite_strict_complete_distance.is_pow_of_succ (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))) -
      finite_strict_complete_distance.is_pow_of_succ (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))) with hΔ
    have h_ne_zero_right : 0 ≤ Δ := by rw [hΔ]; linarith [finite_strict_complete_distance.rank_monotone_in_naturals height_zero_one_bound_2]
    refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, fun ℓ => ?_⟩
    · show 0 ≤ c w + (if w = v then Δ else 0)
      split_ifs <;> linarith [hc0 w]
    · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v,
        if_pos (Finset.mem_univ v), hΔ]
      ring
    · have reduce_polynomial_identity_to_S := single_element_inequality_bound h E hg hQ hd ℓ v m hm
      have hsum : ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * (c w + if w = v then Δ else 0) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ +
            ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
          Finset.mem_univ, if_true]
        ring
      rw [hsum]
      have hq : ENNReal.ofReal ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc _ ≤ h.A.prime_local_relation_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))) +
            ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w)) := by
            rw [← hq]; exact add_le_add le_rfl ENNReal.ofReal_add_le
        _ = (h.A.prime_local_relation_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) (v ::ₘ m) (d + 1))) +
            (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) := by
            rw [add_assoc]
        _ ≤ h.A.prime_local_relation_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (submodule_from_data_additive_combinatorics_sieve E.tomatrix_step_function_data_structure (d + 1) m (d + 1))) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) :=
            add_le_add reduce_polynomial_identity_to_S le_rfl
        _ ≤ _ := hτ ℓ


theorem log_q_weight_difference_bound {k : ℕ} (E : h.matrix_family_structure k) (hg : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.total_rank_sum) :
    Real.log Q * (finite_strict_complete_distance.is_pow_of_succ (E.tomatrix_step_function_data_structure.full_convolution_bound e e) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule e)) ≤
      h.A.delta_i (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.step_infimum_submodule e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have hd : d + 1 ≤ 2 * E.total_rank_sum + 1 := by omega
  obtain ⟨c, hc0, hcs, hτ⟩ := convex_combination_bound_smith_normal_form_elementary_operations h E hg hQ hd (doubled_univ_multiset E.tomatrix_step_function_data_structure) le_rfl
  rw [submodule_doubled_univ E.tomatrix_step_function_data_structure hd, h.log_cubed_map, h.log_cubed_map] at hcs
  rw [submodule_doubled_univ E.tomatrix_step_function_data_structure hd] at hτ
  have hz_2 : h.W.sub_module_closure_inductive (E.step_infimum_submodule (d + 1)) := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.step_infimum_submodule
    exact matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.filter_map_iInf fun v =>
      matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => (E.fin v).2 _)
  have hw : h.A.sub_module_closure_inductive (h.e _ (E.step_infimum_submodule (d + 1))) := h.e_of_wide_module_is_full _ hz_2
  have hE := h.deg.summable (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ hw
  have h1 : ∀ ℓ : Nat.Primes, ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v ≤
      h.A.local_relative_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.step_infimum_submodule (d + 1))) := fun ℓ => by
    rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]
    exact (ENNReal.ofReal_le_iff_le_toReal (matroid_structure_entropy_decomposition_determinant_3.finite_implies_measure_finite ℓ hE)).1 (le_trans le_add_self (hτ ℓ))
  have hu : ∀ v : Fin k, (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := fun v => by omega
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v : Fin k =>
    (euclidean_step_telescoping_bounds.primes_dividing_int_finite (hu v)).toFinset with hs
  have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v : Fin k, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ := by
    intro v
    rw [euclidean_step_telescoping_bounds.padic_log_sum_eq_log_abs (s := s) (u := (Q : ℤ) + ((v : ℕ) : ℤ)) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  have h3 : ∑ ℓ ∈ s, Real.log ℓ * h.A.local_relative_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.step_infimum_submodule (d + 1))) ≤ h.A.delta_i (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.step_infimum_submodule (d + 1))) :=
    Summable.sum_le_tsum s (fun ℓ _ => mul_nonneg (nonvanishing_log_representation ℓ) (by rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]; exact ENNReal.toReal_nonneg))
      (matroid_structure_entropy_decomposition_determinant_3.summable_log_primes_times hE)
  have hcard : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.ω.index_nonempty
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard]
  calc Real.log Q * (finite_strict_complete_distance.is_pow_of_succ (E.tomatrix_step_function_data_structure.full_convolution_bound (d + 1) (d + 1)) - finite_strict_complete_distance.is_pow_of_succ (E.step_infimum_submodule (d + 1))) * Fintype.card h.D
      = ∑ v, c v * Real.log Q := by rw [← Finset.sum_mul, hcs]; ring
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * h.A.local_relative_measure ℓ (basis_matrix_lift h.ω (matrix_step_filtration_foundations.row_vector_from_pair ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (E.step_infimum_submodule (d + 1))) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (nonvanishing_log_representation ℓ)
    _ ≤ _ := h3

end smith_normal_form_elementary_operations
end additive_combinatorics_sieve.Field

