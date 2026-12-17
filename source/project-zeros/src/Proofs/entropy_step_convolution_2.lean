module

public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_submodule_elimination
public import Proofs.lattice_sequence_convolution
import Proofs.step_function_convolution
import Proofs.log_weighted_summability
import Proofs.empty_module_8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem bounded_at_one_iff {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {R : ℕ} :
    step_function_is_staircase y 1 R ↔ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R := by
  simp only [step_function_is_staircase, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ =>
    ⟨fun h' => h' _ (by linarith), fun h' a ha => ?_⟩
  have h1 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h a, eq_bot_iff, ← h']
  exact y.anti (by exact_mod_cast h1)
theorem step_function_is_staircase.box {L : Type} [valued_complete_lattice L] {y z : step_function_structure_entropy_decomposition_determinant L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : step_function_is_staircase y δ R)
    (hz : step_function_is_staircase z δ R') : step_function_is_staircase (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp only [step_function_is_staircase.convolution_step_integer_valued hδ hy hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [eq_top_iff, step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    refine le_iInf₂ fun c hc => le_iSup_of_le (-R) ?_
    simp only [hy.2.1, top_inf_eq]
    exact hz.2.1.symm.trans_le (z.anti (by linarith [Set.mem_Iio.1 hc]))
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D, eq_bot_iff]
    refine (iInf₂_le c hca).trans (iSup_le fun b => ?_)
    rcases lt_or_ge R b with h | h
    · simp [hy.2.2 b h]
    · simp [hz.2.2 (c - b) (by linarith)]
theorem step_function_is_staircase.add_step_in_D {L : Type} [valued_complete_lattice L] {y z : step_function_structure_entropy_decomposition_determinant L} {δ R : ℝ} (hδ : 0 < δ) (hy : step_function_is_staircase y δ R)
    (hz : step_function_is_staircase z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) *
          δ) := by
  rw [step_function_is_staircase.convolution_step_integer_valued hδ hy hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]; rfl
theorem step_function_is_staircase.integral_equals_finite_sum {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {δ R : ℝ} (hδ : 0 < δ) (hy : step_function_is_staircase y δ
    R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  refine (congrArg _ (funext fun a => congrArg χ (hy.cone_insert_split a))).trans
    (integral_of_step_function_entropy_decomposition_determinant hδ (fun i : ℤ => χ (y.step (i * δ))) _ fun i hi => ?_)
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have : (i : ℝ) ≤ -r := by exact_mod_cast hi
    rw [eq_top_iff.2 (hy.2.1.symm.trans_le (y.anti (by nlinarith))), h₁]
  · have : (r : ℝ) < i := by exact_mod_cast hi
    rw [hy.2.2 _ (by nlinarith), h₀]

namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem nonneg_three_step_matrix_construction_2 (y z : A.M.F) : 0 ≤ A.Sub_scaled ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

private def convolution_rel_infimum (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.stab_preserved_under ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.stab_preserved_under ℓ (y.step a ⊓
      z.step (c - a)))

private theorem eq_integral_of_step_function (y z : A.M.F) : A.Sub_scaled ℓ y z = ∫ c, (convolution_rel_infimum ℓ y z c).toReal := rfl

private theorem convolution_rel_reindex_invariance {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : convolution_rel_infimum ℓ y' z' c = convolution_rel_infimum ℓ y z (θ c) := by
  simp only [convolution_rel_infimum, hy, hz, h, step_function_structure_entropy_decomposition_determinant.convolution_step_order_iso θ hφ hy hz h]
  exact inf_sup_surjective_reindex (fun S => (A.pl ℓ).T.rel _ S)
    (fun b => A.stab_preserved_under ℓ (y.step b ⊓ z.step (θ c - b))) hφ

private theorem discrete_sum_formula_submodule_elimination_and_entropy_3 (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) :
    A.Sub_scaled ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).of_submodule ℓ).toReal := by
  have hY := hy.step_function_finite_support_bound_step_function_discretization_3 hδ le_rfl
  have one_point_weighted_sum_probabilistic_independence_bounds := hz.step_function_finite_support_bound_step_function_discretization_3 hδ le_rfl
  refine (congrArg _ (funext fun c => congrArg ENNReal.toReal ?_)).trans
    (integral_of_step_function_entropy_decomposition_determinant hδ (fun i => ((conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step
        (j * δ)) i).of_submodule ℓ).toReal) _ fun i hi => ?_)
  · rw [step_function_is_staircase.convolution_step_integer_valued hδ hy hz, product_lattice_type.of_submodule, conv_first_component_eq]
    refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ =>
        (j : ℝ) * δ)
      (le_of_eq ?_)) (le_iInf fun s => (A.pl ℓ).T.rel_antitone_right_submodule_relation_properties _ (Finset.sup_le fun a _ => ?_))
    · rw [Finset.sup_image, conv_second_component_formula]; simp only [Function.comp_def, hz.step_function_shift_invariance_step_function_discretization hδ c]
    · refine ((A.stab_preserved_under ℓ).mono (step_function_is_staircase.convolution_inf_discretization_bound hδ hy c a)).trans ?_
      rw [hz.step_function_shift_invariance_step_function_discretization hδ c, submodule_map_inf]
      exact (ideal_norm_height_bounds.conv_lower_bound (conv_exceeds_map_pointwise hY.1) (conv_exceeds_map_pointwise one_point_weighted_sum_probabilistic_independence_bounds.1).anti ⌈c / δ⌉ ⌈a / δ⌉).2 ℓ
  rw [Finset.mem_Ioc, not_and_or] at hi
  rw [product_lattice_type.of_submodule, conv_first_component_eq, (A.pl ℓ).T.rel_zero_of_le, ENNReal.toReal_zero]
  rcases hi with hi | hi
  · have hz' : z.step ((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) * δ) = ⊤ :=
      eq_top_iff.2 (one_point_weighted_sum_probabilistic_independence_bounds.2.symm.trans_le (one_point_weighted_sum_probabilistic_independence_bounds.1.anti (by omega)))
    rw [conv_second_component_formula]
    refine ((A.stab_preserved_under ℓ).mono le_top).trans (le_of_eq_of_le ?_ (Finset.le_sup (Finset.mem_Icc.2
        ⟨le_rfl, by omega⟩)))
    simp only [hY.2, hz', inf_idem]
  · rw [ideal_norm_height_bounds.conv_vanishes_beyond one_point_weighted_sum_probabilistic_independence_bounds.1 (by omega), bot_eq_bot]
    exact bot_le

private theorem discrete_term_equals_rel_sup (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) (i : ℤ) :
    (conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).of_submodule ℓ = (A.pl
        ℓ).T.rel (A.stab_preserved_under ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => A.stab_preserved_under ℓ (y.step (j * δ) ⊓ z.step ((i -
          j : ℤ) * δ))) := by
  rw [product_lattice_type.of_submodule, conv_first_component_eq, conv_second_component_formula, step_function_is_staircase.add_step_in_D hδ hy hz] <;> rfl

theorem shift_invariance_submodule_elimination_and_entropy (y z : A.M.F) (c c' : ℝ) : A.Sub_scaled ℓ (y.translate_step c) (z.translate_step c') = A.Sub_scaled ℓ y
    z := by
  simp_rw [eq_integral_of_step_function, convolution_rel_reindex_invariance ℓ (OrderIso.subRight (c + c')) (OrderIso.subRight c).surjective
      (step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate y c)
    (step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate z c') fun x a => show x - a - c' = x - (c + c') - (a - c) by ring]
  exact integral_sub_right_eq_self (fun x => (convolution_rel_infimum ℓ y z x).toReal) (c + c')

theorem scalar_homogeneity_submodule_elimination_and_entropy_3 (ξ : ℝ≥0) (y z : A.M.F) : A.Sub_scaled ℓ (ξ • y) (ξ • z) = ξ * A.Sub_scaled ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [step_function_structure_entropy_decomposition_determinant.smul_eq_smul_def, step_function_structure_entropy_decomposition_determinant.smul_zero_const, ← step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero, discrete_sum_formula_submodule_elimination_and_entropy_3 ℓ one_pos step_function_is_staircase.zero_2
      step_function_is_staircase.zero_2]
  have neg_varpi_le_xi : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  simp_rw [eq_integral_of_step_function, convolution_rel_reindex_invariance ℓ (OrderIso.divRight₀ (ξ : ℝ) neg_varpi_le_xi) (OrderIso.divRight₀ (ξ : ℝ)
      neg_varpi_le_xi).surjective
    (step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ y) (step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ z) fun x a => sub_div x a (ξ : ℝ)]
  refine (Measure.integral_comp_div (fun x => (convolution_rel_infimum ℓ y z x).toReal) ξ).trans ?_
  rw [abs_of_pos neg_varpi_le_xi, smul_eq_mul]

theorem discrete_sum_with_lattice (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) :
    A.Sub_scaled ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.stab_preserved_under ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.stab_preserved_under ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [discrete_sum_formula_submodule_elimination_and_entropy_3 ℓ hδ hy hz, discrete_term_equals_rel_sup ℓ hδ hy hz]
end matroid_structure_entropy_decomposition_determinant_3

namespace entropy_structure
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {y z : A.M.F} {δ R : ℝ}
include d
open matroid_structure_entropy_decomposition_determinant_3

private theorem discrete_term_well_defined (δ R : ℝ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (i : ℤ) :
    (conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).good_function_structure_probabilistic_independence_bounds :=
  conv_result_is_valid d (fun j => ⟨successor_x.2 _, cubic_polynomial_log_height_main_inequality.2 _⟩) i

private theorem weighted_sum_has_sum (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz :
    step_function_is_staircase z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.Sub_scaled ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ∑' ℓ, w ℓ * ((conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).of_submodule
          ℓ).toReal) := by
  convert (hasSum_sum (s := Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊)) fun i _ =>
    ((discrete_term_well_defined d δ R successor_x cubic_polynomial_log_height_main_inequality i).fin.log_weighted_summability_dominated hw).hasSum).mul_left δ using 1
  funext ℓ
  simp only [discrete_sum_formula_submodule_elimination_and_entropy_3 ℓ hδ hy hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rel_sup_finite (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) 
    (hz : step_function_is_staircase z δ R) (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.stab_preserved_under ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.stab_preserved_under ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ := by
  rw [← discrete_term_equals_rel_sup ℓ hδ hy hz]
  exact (discrete_term_well_defined d _ _ successor_x cubic_polynomial_log_height_main_inequality i).fin.log_weighted_summability_finite ℓ

theorem log_weighted_summable (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) 
    (hz : step_function_is_staircase z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.Sub_scaled ℓ y z := by
  exact (weighted_sum_has_sum d hδ successor_x cubic_polynomial_log_height_main_inequality hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem gray_code_list (hδ : 0 < δ) (hR : δ ≤ R) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz :
    step_function_is_staircase z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c *
        Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.prime_join_defect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.Sub_scaled ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨q, hq, hq'⟩ := exists_power_bound_for_floor ((one_le_div hδ).2 hR)
  have hY := hy.step_function_finite_support_bound_step_function_discretization_3 hδ le_rfl
  have one_point_weighted_sum_probabilistic_independence_bounds := hz.step_function_finite_support_bound_step_function_discretization_3 hδ le_rfl
  have key := convolution_main_inequality d hY.1 one_point_weighted_sum_probabilistic_independence_bounds.1 hq (hY.2.trans one_point_weighted_sum_probabilistic_independence_bounds.2.symm) (fun j => ⟨successor_x.2 _, cubic_polynomial_log_height_main_inequality.2 _⟩)
      χ h₀ hw hχ
  have h2 : 24 * (R / δ) * Real.log (2 * (R / δ)) * (δ * e) = 24 * R * Real.log (2 * R / δ) * e :=
      by
    rw [← mul_div_assoc]; field_simp
  simp only [ideal_norm_height_bounds.conv] at key
  simp only [step_function_is_staircase.add_step_in_D hδ hy hz, (weighted_sum_has_sum d hδ successor_x cubic_polynomial_log_height_main_inequality hy hz hw).tsum_eq]
  linarith [mul_le_mul_of_nonneg_left key hδ.le, mul_le_mul_of_nonneg_right hq' (mul_nonneg hδ.le
      he)]

end entropy_structure
end entropy_decomposition_determinant
