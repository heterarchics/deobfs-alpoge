import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions (map_matrix_entries mixed_embedding_additive_map_apply)
open scoped Classical

namespace real_matrix_approximation

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev infinite_place_real_complex_tuple_type : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) × ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def real_coordinates_of_complex_tuple (x : infinite_place_real_complex_tuple_type F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def real_complex_tuple_linear_equiv : (index F × Fin n → ℝ) ≃ₗ[ℝ] infinite_place_real_complex_tuple_type F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k => ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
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
    infinite_place_real_complex_tuple_type F n →ₗ[ℝ] infinite_place_real_complex_tuple_type F n :=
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
  LinearMap.toMatrix' ((real_complex_tuple_linear_equiv F n).symm.toLinearMap ∘ₗ place_wise_matrix_linear_map G ∘ₗ
    (real_complex_tuple_linear_equiv F n).toLinearMap)

theorem abs_determinant_product_formula (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(real_matrix_of_place_wise_family G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (place_wise_matrix_linear_map G) (real_complex_tuple_linear_equiv F n).symm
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
    real_complex_tuple_linear_equiv F n (map_matrix_entries F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [real_complex_tuple_linear_equiv, mixed_embedding_additive_map_apply, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [real_complex_tuple_linear_equiv, mixed_embedding_additive_map_apply, mixedEmbedding_apply_isComplex]

theorem real_matrix_times_embedded_vector (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    real_matrix_of_place_wise_family G *ᵥ map_matrix_entries F n z = real_coordinates_of_complex_tuple F n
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

end bounded_height_framework_2.witt_vector_valuation_filtration
