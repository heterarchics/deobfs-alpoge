module

public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_lattice_preservation
public import Proofs.lattice_convolution
import Proofs.step_function_convolution
import Proofs.summable_log_weighted
import Proofs.empty_module_8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem bounded_iff {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {R : ℕ} :
    step_function_is_staircase y 1 R ↔ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R := by
  simp only [step_function_is_staircase, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem step_function_is_staircase.box {L : Type} [valued_complete_lattice L] {y z : step_function_structure_entropy_decomposition_determinant L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R') :
    step_function_is_staircase (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.convolution_via_discrete_convolution hδ hz, hy.convolution_via_discrete_convolution hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [step_function_structure_entropy_decomposition_determinant.add_step]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [step_function_structure_entropy_decomposition_determinant.add_step]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem step_function_is_staircase.add_step {L : Type} [valued_complete_lattice L] {y z : step_function_structure_entropy_decomposition_determinant L} {δ R : ℝ} (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.convolution_via_discrete_convolution hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, ideal_norm_height_bounds.conv]
theorem step_function_is_staircase.integral_discretization {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {δ R : ℝ} (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.step_function_finite_support_bound_step_function_discretization_2 hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← integral_of_ceiling_step_function hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.step_function_discretization_2]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace adelic_structure
variable {A : adelic_structure} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem nonneg_three_step_matrix_construction_2 (y z : A.M.F) : 0 ≤ A.Sub_scaled ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def def_submodule_elimination_and_entropy (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.map_stab ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.map_stab ℓ (y.step a ⊓ z.step (c - a)))

private theorem eq_integral_of_step_function (y z : A.M.F) : A.Sub_scaled ℓ y z = ∫ c, (def_submodule_elimination_and_entropy ℓ y z c).toReal := rfl

private theorem order_iso_invariance {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : def_submodule_elimination_and_entropy ℓ y' z' c = def_submodule_elimination_and_entropy ℓ y z (θ c) := by
  simp only [def_submodule_elimination_and_entropy, step_function_structure_entropy_decomposition_determinant.step_function_convolution_order_iso θ hφ hy hz h, hy, hz, h]
  exact infimum_surjective_reindex _ (fun a => A.map_stab ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem discrete_approximation (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) (c : ℝ) : def_submodule_elimination_and_entropy ℓ y z c =
    (conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).ite_one_zero ℓ := by
  classical
  rw [def_submodule_elimination_and_entropy, product_lattice_type.ite_one_zero, conv_sub_conv_fst, ← hy.convolution_via_discrete_convolution hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.rel_antimono_right _ (Finset.sup_le fun a _ => ?_))
  · simp only [conv_sub_conv_snd, Finset.sup_image, Function.comp_def, hz.step_function_shift_invariance_step_function_discretization hδ, le_refl]
  · refine ((A.map_stab ℓ).mono (hy.convolution_step_discretization_bound hδ c a)).trans ?_
    rw [hz.step_function_shift_invariance_step_function_discretization hδ, lattice_map_inf]
    exact (ideal_norm_height_bounds.conv_ge_term (conv_sub_of_supported_family (hy.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl).1) (conv_sub_of_supported_family (hz.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl).1).anti _ _).2 ℓ

private theorem discrete_sum_formula_submodule_elimination_and_entropy_2 (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) :
    A.Sub_scaled ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).ite_one_zero ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl
  obtain ⟨morphism_evaluation_at_points, hz'⟩ := hz.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl
  simp only [eq_integral_of_step_function, discrete_approximation ℓ hδ hy hz]
  refine integral_of_ceiling_step_function hδ (fun i => ((conv_sub_convolution _ _ _ i).ite_one_zero ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((ideal_norm_height_bounds.conv_ge_term (conv_sub_of_supported_family hY) (conv_sub_of_supported_family morphism_evaluation_at_points).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.map_stab ℓ).mono (le_top.trans hy'.ge))
      ((A.map_stab ℓ).mono (le_top.trans (hz'.ge.trans (morphism_evaluation_at_points.anti (by omega)))))
  · rw [conv_sub_conv_fst, ideal_norm_height_bounds.conv_vanishes_beyond_range morphism_evaluation_at_points (not_le.1 h), base_change_bot]
    exact bot_le

private theorem discrete_convolution_eq_sup_rel (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) (i : ℤ) :
    (conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).ite_one_zero ℓ =
      (A.pl ℓ).T.rel (A.map_stab ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.map_stab ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [product_lattice_type.ite_one_zero, conv_sub_conv_fst, conv_sub_conv_snd, hy.add_step hδ hz, ideal_norm_height_bounds.conv]

theorem translation_invariant_submodule_elimination_and_entropy (y z : A.M.F) (c c' : ℝ) : A.Sub_scaled ℓ (y.bounded_shift c) (z.bounded_shift c') = A.Sub_scaled ℓ y z := by
  have h := order_iso_invariance ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.shift_step_eq_translate c) (z.shift_step_eq_translate c') fun a b => by simp; ring
  simp only [eq_integral_of_step_function, h]
  exact integral_sub_right_eq_self (fun a => (def_submodule_elimination_and_entropy ℓ y z a).toReal) (c + c')

theorem scalar_homogeneity_submodule_elimination_and_entropy_2 (ξ : ℝ≥0) (y z : A.M.F) : A.Sub_scaled ℓ (ξ • y) (ξ • z) = ξ * A.Sub_scaled ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul', normed_smul_metric_space.zero_smul', discrete_sum_formula_submodule_elimination_and_entropy_2 ℓ one_pos step_function_is_staircase.zero_2 step_function_is_staircase.zero_2]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := order_iso_invariance ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ y) (step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ z) fun a b => sub_div a b _
  simp only [eq_integral_of_step_function, h]
  exact (Measure.integral_comp_div (fun a => (def_submodule_elimination_and_entropy ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

theorem discrete_sum_with_lattice (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) :
    A.Sub_scaled ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.map_stab ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.map_stab ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [discrete_sum_formula_submodule_elimination_and_entropy_2 ℓ hδ hy hz, discrete_convolution_eq_sup_rel ℓ hδ hy hz]
end adelic_structure

namespace entropy_structure
variable {A : adelic_structure} (d : entropy_structure A) {y z : A.M.F} {δ R : ℝ}
include d
open adelic_structure

private theorem discrete_convolution_nonneg (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (i : ℤ) :
    (conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).good_function_structure_probabilistic_independence_bounds :=
  conv_sub_conv_is_conv_sub d (fun _ => ⟨successor_x.2 _, cubic_polynomial_log_height_main_inequality.2 _⟩) i

private theorem hasSum_weighted (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.Sub_scaled ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((conv_sub_convolution ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).ite_one_zero ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.discrete_convolution_nonneg successor_x cubic_polynomial_log_height_main_inequality i).fin.summable_log_weighted_bounded_product hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [discrete_sum_formula_submodule_elimination_and_entropy_2 ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem lattice_sup_rel_finite (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.map_stab ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.map_stab ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  discrete_convolution_eq_sup_rel ℓ hδ hy hz i ▸ (d.discrete_convolution_nonneg successor_x cubic_polynomial_log_height_main_inequality i).fin.summable_log_weighted_finite_values ℓ
theorem summable_log_times (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.Sub_scaled ℓ y z :=
  (d.hasSum_weighted hδ successor_x cubic_polynomial_log_height_main_inequality hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem gray_code_list (hδ : 0 < δ) (hR : δ ≤ R) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.prime_join_defect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.Sub_scaled ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl
  obtain ⟨morphism_evaluation_at_points, hz'⟩ := hz.step_function_finite_support_bound_step_function_discretization_2 hδ le_rfl
  obtain ⟨q, hq, h_factorization_4⟩ := exists_power_bound_log_inequality ((one_le_div hδ).2 hR)
  have h_flat_inequality := conv_sub_conv_main_inequality d hY morphism_evaluation_at_points hq (hy'.trans hz'.symm) (fun _ => ⟨successor_x.2 _, cubic_polynomial_log_height_main_inequality.2 _⟩) χ h₀ hw hχ
  have filter_eval_clear_denominator : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left h_flat_inequality hδ.le
  simp only [(d.hasSum_weighted hδ successor_x cubic_polynomial_log_height_main_inequality hy hz hw).tsum_eq, hy.add_step hδ hz]
  simp only [ideal_norm_height_bounds.conv, mul_sub, mul_add] at this
  linarith

end entropy_structure
end entropy_decomposition_determinant
