import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.good_factorization_zeta

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem number_field_extension_property_hecke_characters_and_lseries (h_valuation_elem : dedekind_zeta_rh) {K : Type} [Field K] [NumberField K]
    {c : HeckeCharacter K} {M : Type} [Field M] [NumberField M] (h : has_good_factorization c M) : c.has_rh_like_property := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, h_e4_nonzero, fiber_product_construction⟩ := h
  obtain ⟨Z, h_diff_on_ball, h_diag_decomposition, h_finite_zero_set_2⟩ := h_valuation_elem M
  refine ⟨f, hf, hfeq, ?_⟩
  intro s hs bilinear_form_sub_left
  have hF : Differentiable ℂ (fun t => f t * g t - E t * Z t) :=
    (hf.mul hg).sub (hE.mul h_diff_on_ball)
  have hFa : AnalyticOnNhd ℂ (fun t => f t * g t - E t * Z t) Set.univ :=
    fun z _ => hF.analyticAt z
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun t => f t * g t - E t * Z t) =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h2] with t ht
    have ht' : 1 < t.re := ht
    simp only [Pi.zero_apply]
    rw [h_diag_decomposition t ht', fiber_product_construction t ht', sub_self]
  have house_zero_eq_zero_house_function_and_theta_polynomials := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) homogeneous_form_eval_diophantine_approximation_main_2 (Set.mem_univ s)
  simp only [Pi.zero_apply, bilinear_form_sub_left, zero_mul, zero_sub, neg_eq_zero] at house_zero_eq_zero_house_function_and_theta_polynomials
  have h_coeff_bounded_3 : Z s = 0 := (mul_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials).resolve_left (h_e4_nonzero s hs)
  exact h_finite_zero_set_2 s hs h_coeff_bounded_3

end

end invariant_function_structure.hecke_characters_and_lseries
