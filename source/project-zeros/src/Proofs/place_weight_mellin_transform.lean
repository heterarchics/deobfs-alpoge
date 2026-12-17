import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

private noncomputable def place_weight_mellin_transform_zeta (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

private noncomputable def place_multiplicity_ratio (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

private noncomputable def place_indicator_w0 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 1 else 0

private noncomputable def place_transform_matrix (K : Type*) [Field K] [NumberField K] :
    Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - place_indicator_w0 K u) *
      Matrix.replicateRow Unit (fun u ↦ place_indicator_w0 K u + place_multiplicity_ratio K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -place_indicator_w0 K u) * Matrix.replicateRow Unit (place_multiplicity_ratio K)) *
      Matrix.diagonal (place_weight_mellin_transform_zeta K))

private theorem rank_one_update_matvec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc,
    add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem place_weighted_sum_mellin_transform_zeta (x : InfinitePlace K → ℝ) :
    place_multiplicity_ratio K ⬝ᵥ (fun u ↦ place_weight_mellin_transform_zeta K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp only [place_multiplicity_ratio, place_weight_mellin_transform_zeta, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [w.2, ↓reduceIte]
  have h1 : ((w : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have h2 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp

private theorem ratio_indicator_orthogonal : place_multiplicity_ratio K ⬝ᵥ place_indicator_w0 K = 0 := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [place_multiplicity_ratio, place_indicator_w0, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, mul_zero]

private theorem indicator_dot_extracts_w0 (y : InfinitePlace K → ℝ) : place_indicator_w0 K ⬝ᵥ y = y w₀ := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [place_indicator_w0, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, zero_mul], add_zero]

private theorem place_matrix_action (x : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    (place_transform_matrix K *ᵥ x) v = x w₀ + log_space_weight (fun w ↦ x w.1) v := by
  have main_theorem_assembly_3 : Matrix.diagonal (place_weight_mellin_transform_zeta K) *ᵥ x = fun u ↦ place_weight_mellin_transform_zeta K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [place_transform_matrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, main_theorem_assembly_3,
    rank_one_update_matvec, rank_one_update_matvec]
  have hb : (fun i ↦ place_weight_mellin_transform_zeta K i * x i + -place_indicator_w0 K i * (place_multiplicity_ratio K ⬝ᵥ fun u ↦ place_weight_mellin_transform_zeta K u * x u)) =
      (fun u ↦ place_weight_mellin_transform_zeta K u * x u) + (-(place_multiplicity_ratio K ⬝ᵥ fun u ↦ place_weight_mellin_transform_zeta K u * x u)) • place_indicator_w0 K := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : (fun u ↦ place_indicator_w0 K u + place_multiplicity_ratio K u) = place_indicator_w0 K + place_multiplicity_ratio K := rfl
  rw [hb, hd, add_dotProduct, indicator_dot_extracts_w0, dotProduct_add, dotProduct_smul, ratio_indicator_orthogonal, place_weighted_sum_mellin_transform_zeta x]
  by_cases boolean_component_weight : v = w₀
  · subst boolean_component_weight
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, place_indicator_w0, place_weight_mellin_transform_zeta, log_space_weight, ↓reduceIte, ↓reduceDIte]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, place_indicator_w0, place_weight_mellin_transform_zeta, log_space_weight, boolean_component_weight, ↓reduceIte,
      ↓reduceDIte]
    ring


private theorem place_matrix_determinant_formula : (place_transform_matrix K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp [nrComplexPlaces]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [rank, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hP : ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ mult_coe_ne_zero
  have h1 : (fun u ↦ place_indicator_w0 K u + place_multiplicity_ratio K u) ⬝ᵥ (fun u ↦ 1 - place_indicator_w0 K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [place_indicator_w0, place_multiplicity_ratio, ↓reduceIte, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, zero_add, sub_zero, mul_one]
  have h2 : place_multiplicity_ratio K ⬝ᵥ (fun u ↦ -place_indicator_w0 K u) = 0 := by
    rw [show (fun u ↦ -place_indicator_w0 K u) = -place_indicator_w0 K from rfl, dotProduct_neg, ratio_indicator_orthogonal, neg_zero]
  have h3 : ∏ v, place_weight_mellin_transform_zeta K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, place_weight_mellin_transform_zeta K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by simp only [place_weight_mellin_transform_zeta, w.2, ↓reduceIte]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [place_weight_mellin_transform_zeta, ↓reduceIte, one_mul]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [place_transform_matrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
  field_simp
  ring

private theorem place_matrix_det_positive : 0 < (place_transform_matrix K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [place_matrix_determinant_formula]
  positivity

private noncomputable def place_log_space_equiv (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem place_log_space_equiv_measure_preserving : MeasurePreserving (place_log_space_equiv K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ (volume : Measure ℝ))) := by
    rw [Measure.volume_eq_prod, ← volume_pi, ← volume_pi]
    exact (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  have h2 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm
  refine h2.comp ?_
  convert h1
  funext p
  rfl

private theorem place_equiv_w0_component (p : ℝ × logSpace K) : place_log_space_equiv K p w₀ = p.1 := by
  simp [place_log_space_equiv]
  rfl

private theorem logspace_component_recovery (p : ℝ × logSpace K) :
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ place_log_space_equiv K p w.1) = p.2 := by
  funext w
  simp [place_log_space_equiv, w.2]
  rfl

private noncomputable def minkowski_matrix_linear_map (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (place_transform_matrix K)

private theorem minkowski_matrix_det_nonzero : LinearMap.det (minkowski_matrix_linear_map K) ≠ 0 := by
  rw [minkowski_matrix_linear_map, LinearMap.det_toLin']
  exact place_matrix_det_positive.ne'

private noncomputable def minkowski_measurable_equiv (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((minkowski_matrix_linear_map K).equivOfDetNeZero minkowski_matrix_det_nonzero).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem minkowski_equiv_is_matrix_mulvec (x : InfinitePlace K → ℝ) : minkowski_measurable_equiv K x = place_transform_matrix K *ᵥ x := rfl

private theorem subobject_extensionality (p : ℝ × logSpace K) :
    (fun v ↦ p.1 + log_space_weight p.2 v) = minkowski_measurable_equiv K (place_log_space_equiv K p) := by
  funext v
  rw [minkowski_equiv_is_matrix_mulvec, place_matrix_action, place_equiv_w0_component, logspace_component_recovery]

private theorem minkowski_map_volume_scaling : Measure.map (minkowski_measurable_equiv K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (minkowski_matrix_det_nonzero (K := K))
  have hpos := place_matrix_det_positive (K := K)
  rw [show ⇑(minkowski_measurable_equiv K) = ⇑(minkowski_matrix_linear_map K) from rfl, this, minkowski_matrix_linear_map, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr hpos), place_matrix_determinant_formula, inv_div]

theorem integral_change_of_variables_minkowski (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + log_space_weight p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + log_space_weight p.2 v)) =
      fun p ↦ h (minkowski_measurable_equiv K (place_log_space_equiv K p)) := funext fun p ↦ by rw [subobject_extensionality]
  rw [hf, place_log_space_equiv_measure_preserving.integral_comp' (fun x ↦ h (minkowski_measurable_equiv K x)),
    ← integral_map_equiv (minkowski_measurable_equiv K) h, minkowski_map_volume_scaling, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

theorem integrability_equiv_minkowski (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + log_space_weight p.2 v)) ↔ Integrable h := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + log_space_weight p.2 v)) =
      (h ∘ minkowski_measurable_equiv K) ∘ place_log_space_equiv K := funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, subobject_extensionality]
  have hc0 : ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hf, place_log_space_equiv_measure_preserving.integrable_comp_emb (place_log_space_equiv K).measurableEmbedding,
    ← integrable_map_equiv (minkowski_measurable_equiv K) h, minkowski_map_volume_scaling, integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

theorem lintegral_change_of_variables_minkowski (h : (InfinitePlace K → ℝ) → ENNReal) (hh : Measurable h) :
    ∫⁻ p : ℝ × logSpace K, h (fun v ↦ p.1 + log_space_weight p.2 v) =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) * ∫⁻ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + log_space_weight p.2 v)) =
      fun p ↦ h (minkowski_measurable_equiv K (place_log_space_equiv K p)) := funext fun p ↦ by rw [subobject_extensionality]
  rw [hf, place_log_space_equiv_measure_preserving.lintegral_comp_emb (place_log_space_equiv K).measurableEmbedding
      (fun x ↦ h (minkowski_measurable_equiv K x)),
    ← lintegral_map_equiv h (minkowski_measurable_equiv K), minkowski_map_volume_scaling, lintegral_smul_measure, smul_eq_mul]

end mellin_transform_zeta

end invariant_function_structure
