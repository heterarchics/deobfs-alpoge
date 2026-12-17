import Proofs.finite_place_constraint_basis

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix

namespace finite_place_valuation_properties

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem finite_place_sum_le_one_finite_place_valuation_properties {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem finite_place_neg_le_one {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end finite_place_valuation_properties

open finite_place_valuation_properties in
theorem lattice_and_region_are_additive_subgroups : finite_place_valuation_properties := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := finite_place_constraint_set M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := bounded_set_for_places M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact finite_place_sum_le_one_finite_place_valuation_properties (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact finite_place_neg_le_one (ha w l)
  · rintro a b ⟨h_8, hao⟩ ⟨h_ball_bound_2, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact finite_place_sum_le_one_finite_place_valuation_properties (h_8 w hw l) (h_ball_bound_2 w hw l)
    · rw [Pi.add_apply]
      exact finite_place_sum_le_one_finite_place_valuation_properties (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨h_8, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact finite_place_neg_le_one (h_8 w hw l)
    · rw [Pi.neg_apply]
      exact finite_place_neg_le_one (hao w hw k)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Module Matrix
open scoped Classical

namespace column_extension_property

variable {F ι : Type} [Field F] {s : ℕ}

def pad_vector (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem pad_vector_cast_le_eq (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    pad_vector j a (Fin.castLE j.is_le k) = a k := by
  simp [pad_vector]

theorem pad_vector_injective (j : Fin (s + 1)) :
    Function.Injective (pad_vector (F := F) j) := by
  intro a b h
  funext k
  rw [← pad_vector_cast_le_eq j a k, ← pad_vector_cast_le_eq j b k, h]

theorem pad_vector_single_eq_single (j : Fin (s + 1)) (k : Fin j) :
    pad_vector (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [pad_vector, h, Pi.single_apply, Fin.ext_iff]
  · have kernel_nonzero : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [pad_vector, h, kernel_nonzero]

theorem submatrix_mulvec_pad (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ pad_vector j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [pad_vector, h]
  · intro k
    rw [pad_vector_cast_le_eq]

theorem matrix_vec_mul_assoc_decomp [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    matrix_submatrix_truncation V C j *ᵥ a = V *ᵥ (C *ᵥ pad_vector j a) := by
  rw [matrix_submatrix_truncation, submatrix_mulvec_pad, mulVec_mulVec]

theorem matrix_prod_vec_mul_assoc_decomp [NumberField F] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * matrix_submatrix_truncation V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ pad_vector j a) := by
  rw [← mulVec_mulVec, matrix_vec_mul_assoc_decomp, mulVec_mulVec]

section valuation_transfer_main
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem membership_equiv_via_C_pad (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ finite_place_constraint_set (matrix_submatrix_truncation V C j) Φ ↔
      C *ᵥ pad_vector j a ∈ finite_place_constraint_set V Φ := by
  simp only [finite_place_constraint_set, Set.mem_ofPred_eq, matrix_prod_vec_mul_assoc_decomp]

theorem composed_eq (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    infinite_place_sup_norm_witt_vector_valuation_filtration_3 (matrix_submatrix_truncation V C j) a = infinite_place_sup_norm_witt_vector_valuation_filtration_3 V (C *ᵥ pad_vector j a) := by
  simp only [infinite_place_sup_norm_witt_vector_valuation_filtration_3, matrix_vec_mul_assoc_decomp]

end valuation_transfer_main

def C_mulVec_pad_linear_map (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ pad_vector j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [pad_vector, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [pad_vector, Pi.smul_apply]
    split_ifs <;> simp

theorem C_mulVec_pad_linear_map_coe (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(C_mulVec_pad_linear_map C j) = fun a => C *ᵥ pad_vector j a :=
  rfl

theorem C_mulVec_pad_single_eq_col (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ pad_vector j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [pad_vector_single_eq_single, mulVec_single_one]
  rfl

theorem image_subset_via_pad_single (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ pad_vector j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ pad_vector j _ = _
  rw [C_mulVec_pad_single_eq_col]
  rfl

end column_extension_property

open column_extension_property in
theorem namespace_instance_witt_vector_valuation_filtration_3 : column_extension_property := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ pad_vector j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (pad_vector_injective j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha h_deformation => ?_⟩, fun k => ?_⟩
  · rw [matrix_vec_mul_assoc_decomp, matrix_vec_mul_assoc_decomp] at h
    exact hinj (hV.1 h)
  · rw [membership_equiv_via_C_pad, C_mulVec_pad_single_eq_col]
    exact (hC.2 _).1
  · rw [membership_equiv_via_C_pad] at ha
    rw [composed_eq, composed_eq, C_mulVec_pad_single_eq_col]
    refine (hC.2 _).2 _ ha fun hmem => h_deformation ?_
    have h' := Submodule.span_mono (R := F) (image_subset_via_pad_single C j k) hmem
    rw [← C_mulVec_pad_linear_map_coe (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [composed_eq, C_mulVec_pad_single_eq_col]

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open Matrix

namespace cramer_rule_submatrix

variable {L ι : Type} {n : ℕ}

theorem submatrix_update_row_eq (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (r : Fin n) (l : ι) :
    (M.submatrix τ id).updateRow r (M l) = M.submatrix (Function.update τ r l) id := by
  ext i k
  by_cases h : i = r
  · subst h; simp
  · simp [updateRow_apply, h]

theorem cramer_submatrix_det_update [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (l : ι)
    (r : Fin n) :
    cramer (M.submatrix τ id)ᵀ (M l) r = (M.submatrix (Function.update τ r l) id).det := by
  rw [cramer_apply, updateCol_transpose, det_transpose, submatrix_update_row_eq]

theorem row_expansion_via_cramer [Field L] (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
    (h : (M.submatrix τ id).det ≠ 0)
    (l : ι) (k : Fin n) :
    M l k = ∑ r, (M.submatrix (Function.update τ r l) id).det / (M.submatrix τ id).det *
      M (τ r) k := by
  have key := congrFun (mulVec_cramer (M.submatrix τ id)ᵀ (M l)) k
  rw [det_transpose] at key
  simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id, Pi.smul_apply,
    smul_eq_mul, cramer_submatrix_det_update] at key
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff h]
  rw [mul_comm, ← key]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end cramer_rule_submatrix

theorem maximal_determinant_submatrix_exists_witt_vector_valuation_filtration_3_3 : cramer_rule_submatrix := by
  intro L ι _ _ _ w n M ⟨τ₀, h_tau0_nonneg⟩
  have : Nonempty (Fin n → ι) := ⟨τ₀⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : Fin n → ι => w (M.submatrix τ id).det
  have det_bound_divisibility : (M.submatrix τ id).det ≠ 0 := by
    intro h
    have h₀ := hτ τ₀
    rw [h, map_zero] at h₀
    exact h_tau0_nonneg (w.eq_zero.mp (le_antisymm h₀ (w.nonneg _)))
  refine ⟨τ, det_bound_divisibility, hτ, fun l => ⟨fun r => (M.submatrix (Function.update τ r l) id).det /
    (M.submatrix τ id).det, fun r => ?_, cramer_rule_submatrix.row_expansion_via_cramer M τ det_bound_divisibility l⟩⟩
  rw [map_div₀]
  exact (div_le_one (w.pos det_bound_divisibility)).mpr (hτ _)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions (mixed_embedding_additive_map mixed_embedding_additive_map_apply)
open scoped Classical

namespace real_matrix_approximation

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev infinite_place_archimedean_type : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) ×
  ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def real_coordinates_of_complex_tuple (x : infinite_place_archimedean_type F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def archimedean_linear_equiv : (index F × Fin n → ℝ) ≃ₗ[ℝ] infinite_place_archimedean_type F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k =>
      ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := real_coordinates_of_complex_tuple F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [real_coordinates_of_complex_tuple]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [real_coordinates_of_complex_tuple]

variable {F n}

def place_wise_matrix_linear_map (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    infinite_place_archimedean_type F n →ₗ[ℝ] infinite_place_archimedean_type F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))

theorem place_wise_matrix_determinant_formula (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (place_wise_matrix_linear_map G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [place_wise_matrix_linear_map, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]

def real_matrix_of_place_wise_family (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((archimedean_linear_equiv F n).symm.toLinearMap ∘ₗ place_wise_matrix_linear_map G ∘ₗ
    (archimedean_linear_equiv F n).toLinearMap)

theorem abs_determinant_product_formula (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(real_matrix_of_place_wise_family G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (place_wise_matrix_linear_map G) (archimedean_linear_equiv F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [real_matrix_of_place_wise_family, LinearMap.det_toMatrix', h, place_wise_matrix_determinant_formula, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]

theorem coordinate_equiv_of_embedded_vector (z : Fin n → F) :
    archimedean_linear_equiv F n (mixed_embedding_additive_map F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [archimedean_linear_equiv, mixed_embedding_additive_map_apply, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [archimedean_linear_equiv, mixed_embedding_additive_map_apply, mixedEmbedding_apply_isComplex]

theorem real_matrix_times_embedded_vector (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    real_matrix_of_place_wise_family G *ᵥ mixed_embedding_additive_map F n z = real_coordinates_of_complex_tuple F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [real_matrix_of_place_wise_family, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coordinate_equiv_of_embedded_vector]
  change real_coordinates_of_complex_tuple F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [place_wise_matrix_linear_map, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [place_wise_matrix_linear_map, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

end real_matrix_approximation

open real_matrix_approximation in
theorem main_module_claim : real_matrix_approximation := by
  intro F _ _ n G
  refine ⟨real_matrix_of_place_wise_family G, (abs_determinant_product_formula G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [real_matrix_times_embedded_vector] at h
    simp only [real_coordinates_of_complex_tuple] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [real_matrix_times_embedded_vector] at h0 h1
    simp only [real_coordinates_of_complex_tuple, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith

end bounded_height_framework.witt_vector_valuation_filtration

end
