import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def
import Proofs.weighted_analytic_order_sum
import Proofs.gaussian_summability_bounds
import Proofs.log_space_weight_map

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma type_K_is_countable : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma tsum_zero_term_removal {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (T : Set K) (f : K → α) :
    ∑' a : T, (if (a : K) = 0 then 0 else f a) = ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [← (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : K ↦ x ∈ T) (fun x : K ↦ x ≠ 0)).tsum_eq
    (fun b ↦ f b)]
  have h1 : ∀ a : T, (if (a : K) = 0 then 0 else f a) =
      ({a : T | (a : K) ≠ 0}).indicator (fun a : T ↦ f a) a := by
    intro a
    by_cases h : (a : K) = 0 <;> simp [Set.indicator_apply, h]
  simp_rw [h1]
  exact (tsum_subtype _ _).symm

omit [NumberField K] in
open scoped Classical in
private lemma tsum_split_at_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (tsum_zero_term_removal T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma fundamental_domain_finite_volume_mellin_transform_zeta_2 : volume (fundamental_domain_log_space K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma product_at_zero_element (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w 0 * (real_place_exp_product A y * real_place_product_times_gaussian A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [real_place_exp_product, real_place_product_times_gaussian]
  · obtain ⟨v, boolean_component_weight⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [real_place_product_times_gaussian, hA, ite_false]
    rw [Finset.prod_eq_zero boolean_component_weight (by simp)]
    simp

private lemma archimedean_factor_continuous (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) (a : K) :
    Continuous fun y : logSpace K ↦
      w a * (real_place_exp_product A y * real_place_product_times_gaussian A a (fun v ↦ t * log_space_weight_exp y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ log_space_weight y v := log_map_continuous
  unfold real_place_exp_product real_place_product_times_gaussian log_space_weight_exp
  fun_prop

open scoped Classical in
theorem fractional_ideal_integral_formula (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in fundamental_domain_log_space K,
      ‖w b * (real_place_exp_product A y * real_place_product_times_gaussian A (b : K) (fun v ↦ t * log_space_weight_exp y v))‖ₑ ≠ ⊤) :
    weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in fundamental_domain_log_space K,
        w b * (real_place_exp_product A y * real_place_product_times_gaussian A (b : K) (fun v ↦ t * log_space_weight_exp y v)) := by
  have := type_K_is_countable (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (real_place_exp_product A y * real_place_product_times_gaussian A a (fun v ↦ t * log_space_weight_exp y v)) with hF
  set μ := volume.restrict (fundamental_domain_log_space K) with hμ
  have zero_in_s : (0 : K) ∈ (S : Set K) := S.zero_mem
  have hint : weighted_integral_over_fundamental_domain (S : Set K) w A t = ∫ y in fundamental_domain_log_space K, ∑' a : (S : Set K), F a y := by
    unfold weighted_integral_over_fundamental_domain
    congr 1
    funext y
    rw [as_tsum_x, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF, real_place_exp_product]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ product_at_zero_element w A y _
  have l_pos : ∫⁻ y in fundamental_domain_log_space K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top enorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (fundamental_domain_finite_volume_mellin_transform_zeta_2 (K := K)).ne)
  have h_weight_bound : ∑' a : (S : Set K), ∫⁻ y in fundamental_domain_log_space K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [tsum_split_at_zero (S : Set K) zero_in_s (fun a ↦ ∫⁻ y in fundamental_domain_log_space K, ‖F a y‖ₑ)
      ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨l_pos, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (archimedean_factor_continuous w A t a).aestronglyMeasurable) h_weight_bound]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in fundamental_domain_log_space K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal h_weight_bound) (fun a ↦ ?_)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top h_weight_bound (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in fundamental_domain_log_space K, ‖F a y‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hI0 : ∫ y in fundamental_domain_log_space K, F 0 y = trivial_case_value K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, trivial_case_value]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [tsum_split_at_zero (S : Set K) zero_in_s (fun a ↦ ∫ y in fundamental_domain_log_space K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

end mellin_transform_zeta

end invariant_function_structure
