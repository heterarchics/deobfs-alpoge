import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def
import Proofs.zeta_fundamental_cone
import Proofs.ideal_sum_fundamental_domain
import Proofs.exp_integral_evaluation
import Proofs.fundamental_domain_mellin
import Proofs.fractional_ideal_integral_formula

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem sign_as_complex_squared_eq_one (x : ℝ) : sign_as_complex x * sign_as_complex x = 1 := by
  unfold sign_as_complex; split_ifs <;> norm_num

private theorem is_involution_mellin_transform_zeta_3 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    real_place_product A x * real_place_product A x = 1 := by
  unfold real_place_product
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ sign_as_complex_squared_eq_one _

private theorem times_x_equals_abs (x : ℝ) : sign_as_complex x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold sign_as_complex
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem zeta_real_part_symmetry (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    shifted_exponent_real_places K A (s.re : ℂ) = (((shifted_exponent_real_places K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [shifted_exponent_real_places]

private theorem norm_cast_zeta_integrand (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    ((‖(t : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
        (real_place_exp_product A y * real_place_product_times_gaussian A a (fun v ↦ t * log_space_weight_exp y v))‖ : ℝ) : ℂ) =
      real_place_product A a * ((t : ℂ) ^ (shifted_exponent_real_places K A (s.re : ℂ) - 1) *
        (real_place_exp_product A y * real_place_product_times_gaussian A a (fun v ↦ t * log_space_weight_exp y v))) := by
  have h1 : shifted_exponent_real_places K A (s.re : ℂ) - 1 = (((shifted_exponent_real_places K A s).re - 1 : ℝ) : ℂ) := by
    rw [zeta_real_part_symmetry]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow ht.le]
  simp only [real_place_exp_product, real_place_product_times_gaussian, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Complex.norm_exp, norm_prod, Complex.sub_re, Complex.one_re]
  have h2 : real_place_product A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold real_place_product; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ times_x_equals_abs _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

section
open scoped Classical

private theorem mellin_integral_evaluation (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
        (real_place_exp_product A p.2 * real_place_product_times_gaussian A a (fun v ↦ p.1 * log_space_weight_exp p.2 v))‖ₑ
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * partial_gamma_factor A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|Algebra.norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hI := (integral_evaluation_formula A s hs a ha).1
  have integral_eval_bound := (integral_evaluation_formula A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Set.Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
        (real_place_exp_product A p.2 * real_place_product_times_gaussian A a (fun v ↦ p.1 * log_space_weight_exp p.2 v))‖ : ℝ) : ℂ) =
      real_place_product A a * ((p.1 : ℂ) ^ (shifted_exponent_real_places K A (s.re : ℂ) - 1) *
        (real_place_exp_product A p.2 * real_place_product_times_gaussian A a (fun v ↦ p.1 * log_space_weight_exp p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact norm_cast_zeta_integrand A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
        (real_place_exp_product A p.2 * real_place_product_times_gaussian A a (fun v ↦ p.1 * log_space_weight_exp p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * partial_gamma_factor A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, integral_eval_bound]
    linear_combination (((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * partial_gamma_factor A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * is_involution_mellin_transform_zeta_3 A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
        (real_place_exp_product A p.2 * real_place_product_times_gaussian A a (fun v ↦ p.1 * log_space_weight_exp p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hc, ofReal_norm, enorm_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

end

private theorem mellin_integrand_continuous (A : Finset {v : InfinitePlace K // v.IsReal}) (b : K) :
    Continuous (fun p : ℝ × logSpace K ↦
      real_place_exp_product A p.2 * real_place_product_times_gaussian A b (fun v ↦ p.1 * log_space_weight_exp p.2 v)) := by
  have hl := log_map_continuous (K := K)
  unfold real_place_exp_product real_place_product_times_gaussian log_space_weight_exp
  fun_prop

private theorem mellin_integrand_measurable (A : Finset {v : InfinitePlace K // v.IsReal}) (c : ℂ) (b : K) :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (real_place_exp_product A p.2 * real_place_product_times_gaussian A b (fun v ↦ p.1 * log_space_weight_exp p.2 v))) :=
  ((Complex.measurable_ofReal.comp measurable_fst).pow_const c).mul
    (mellin_integrand_continuous A b).measurable

private instance number_field_countable_mellin_transform_zeta : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem fundamental_cone_nonzero (x : K) (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

theorem mellin_transform_fractional_ideal (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A) (shifted_exponent_real_places K A s) ∧
    mellin (fun t ↦ weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A) (shifted_exponent_real_places K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * partial_gamma_factor A s *
        zeta_integral_sum (S : Set K) (fun a ↦ w a * real_place_product A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
    (real_place_exp_product A p.2 * real_place_product_times_gaussian A b (fun v ↦ p.1 * log_space_weight_exp p.2 v))) with h_zero_2
  have measurable_g : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (mellin_integrand_measurable A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [h_zero_2]
    rw [unit_scaling_identity_mellin_transform_zeta, ← hunit ε a ha]
    ring
  have h_linear_map_2 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * partial_gamma_factor A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [h_zero_2, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp only [← enorm_mul]
    rw [mellin_integral_evaluation A s hs0 a (fundamental_cone_nonzero _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [h_linear_map_2]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * partial_gamma_factor A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (fundamental_cone_norm_summable S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := complex_ideal_summable_and_interchange (volume.restrict (Set.Ioi 0)) S G
    (fun b ↦ (measurable_g b).aestronglyMeasurable) hinv hfin
  have hU' := ideal_sum_measurable_version (volume.restrict (Set.Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (measurable_g b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (Set.univ ×ˢ fundamental_domain_log_space K) =
      (volume.restrict (Set.Ioi 0)).prod (volume.restrict (fundamental_domain_log_space K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have h_dedekind_finite : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (fundamental_domain_log_space K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have analytic_approx := integral_tsum (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (fundamental_domain_log_space K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (measurable_g b).aestronglyMeasurable) h_dedekind_finite
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (fundamental_domain_log_space K))) := fun b ↦
    ⟨(measurable_g b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (fundamental_domain_log_space K)))) b)
      (lt_top_iff_ne_top.mpr h_dedekind_finite)⟩
  have iterated_tower_bounds_2 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫ p, G b p ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (fundamental_domain_log_space K))) =
        ∫ t, ∫ y, G b (t, y) ∂(volume.restrict (fundamental_domain_log_space K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (fundamental_domain_log_space K))) (volume.restrict (Set.Ioi 0)) :=
    fun b ↦ (measurable_g b).aestronglyMeasurable.integral_prod_right'
  have h_forall_b_in_s : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (fundamental_domain_log_space K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (fundamental_domain_log_space K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ lintegral_prod _ (measurable_g b).enorm.aemeasurable
  have inverse_poly_exists : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (fundamental_domain_log_space K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top h_dedekind_finite (ENNReal.tsum_le_tsum fun b ↦ by
      rw [h_forall_b_in_s]; exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have implies_chain_step := integral_tsum hgm inverse_poly_exists
  have h_ae_summable : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (fundamental_domain_log_space K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (measurable_g b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (fundamental_domain_log_space K)))
      fun b ↦ ((measurable_g b).enorm.lintegral_prod_right').aemeasurable]
    simp only [← h_forall_b_in_s]
    exact h_dedekind_finite
  have existence_special_eigenvector : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (t : ℂ) ^ (shifted_exponent_real_places K A s - 1) • (weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (fundamental_domain_log_space K)) := by
    filter_upwards [h_ae_summable, ae_restrict_mem measurableSet_Ioi] with t height_eq_one_when_in_ring height_of_pair_u_one
    have ht : (0 : ℝ) < t := height_of_pair_u_one
    have hc : (t : ℂ) ^ (shifted_exponent_real_places K A s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have wronskian_valuation_bounds_2 : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (shifted_exponent_real_places K A s - 1) *
        (w b * (real_place_exp_product A y * real_place_product_times_gaussian A b (fun v ↦ t * log_space_weight_exp y v))) := fun b y ↦ by
      simp only [h_zero_2]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (fundamental_domain_log_space K)) =
        ‖(t : ℂ) ^ (shifted_exponent_real_places K A s - 1)‖ₑ * ∫⁻ y in fundamental_domain_log_space K,
          ‖w b * (real_place_exp_product A y * real_place_product_times_gaussian A (b : K) (fun v ↦ t * log_space_weight_exp y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [wronskian_valuation_bounds_2, enorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in fundamental_domain_log_space K,
        ‖w b * (real_place_exp_product A y * real_place_product_times_gaussian A (b : K) (fun v ↦ t * log_space_weight_exp y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (enorm_ne_zero.mpr hc)] at height_eq_one_when_in_ring
      exact lt_irrefl _ height_eq_one_when_in_ring
    rw [fractional_ideal_integral_formula S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [wronskian_valuation_bounds_2]
    exact (integral_const_mul _ _).symm
  have h_mellin_bound : mellin (fun t ↦ weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A) (shifted_exponent_real_places K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (fundamental_domain_log_space K))
        ∂(volume.restrict (Set.Ioi 0)) := integral_congr_ae existence_special_eigenvector
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (shifted_exponent_real_places K A s - 1) •
        (weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A)) (Set.Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((epstein_zeta_continuity S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (shifted_exponent_real_places K A s - 1) • (weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A)‖ₑ
          ∂(volume.restrict (Set.Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (fundamental_domain_log_space K))‖ₑ
          ∂(volume.restrict (Set.Ioi 0)) := lintegral_congr_ae (existence_special_eigenvector.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (fundamental_domain_log_space K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (fundamental_domain_log_space K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr inverse_poly_exists
  · rw [h_mellin_bound, implies_chain_step]
    simp only [← iterated_tower_bounds_2]
    rw [← analytic_approx, hU]
    have w_analytic_at : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * partial_gamma_factor A s *
            ((w a * real_place_product A a) * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [h_zero_2]
      rw [integral_const_mul, (integral_evaluation_formula A s hs0 a (fundamental_cone_nonzero _ a.2.2)).2]
      ring
    rw [tsum_congr w_analytic_at, tsum_mul_left]
    rfl


end mellin_transform_zeta

end invariant_function_structure
