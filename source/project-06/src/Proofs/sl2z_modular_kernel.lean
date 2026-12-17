module

public import Proofs.eisenstein_sl2_action
public import Proofs.eisenstein_series_symmetry
public import Proofs.double_qparam_series
public import Proofs.sl2_modular_forms
import Proofs.modular_j_sl2z_equivalence

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold Modular

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

private lemma sl2z_det_mod_p (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  simpa using h

private lemma map_mul_psi_det_eq_t (g : SL(2, ℤ)) (hψ : ψ.submodule_predicate_via_naturals t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).submodule_predicate_via_naturals t := by
  exact hψ.lift_to_pair_construction g

private lemma adjugate_det_eq_t (hψ : ψ.submodule_predicate_via_naturals t) : ψ.adjugate_image_submodule.submodule_predicate_via_naturals t := by
  exact hψ.adjugate_2

omit [Fact p.Prime] in
private lemma qParam_norm_formula (τ : ℍ) : ‖qParam p τ‖ = Real.exp (-2 * π * τ.im / p) := by
  rw [norm_qParam, coe_im]

private lemma kernel_nonvanishing (c : cocycle_type p) (ψ : subgroup_type p) (m₀ : ℕ) {τ₁ τ₂ : ℍ}
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ ≠ 0 := by
  unfold triple_product_valuation_height_bounds_5
  refine Finset.prod_ne_zero_iff.mpr fun a ha => Finset.prod_ne_zero_iff.mpr fun d hd =>
    Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (sub_ne_zero.mpr fun heq => ?_)
  have hn := congrArg norm heq
  rw [norm_mul, norm_pow, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
    qParam_norm_formula, qParam_norm_formula, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_eq_exp] at hn
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply h a d ha₁ ha₂ hd₁ hd₂
  field_simp at hn
  nlinarith [Real.pi_pos]

private lemma double_term_nonvanishing (c : cocycle_type p) (ψ : subgroup_type p) (m₀ N₀ : ℕ) {τ₁ τ₂ : ℍ}
    (hj : modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂)
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    main_formula c ψ m₀ N₀ τ₁ τ₂ ≠ 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : main_expression_two_var c ψ m₀ τ₁ τ₂ ≠ 0 := by
    unfold main_expression_two_var
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (qParam_ne_zero _))
      (zpow_ne_zero _ (qParam_ne_zero _))) (kernel_nonvanishing c ψ m₀ h)) (Complex.exp_ne_zero _)
  unfold main_formula
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hS))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (theta_series_nonvanishing_eisenstein_series_modular_forms _ _))
      (mul_ne_zero (pow_ne_zero _ hp) (theta_series_nonvanishing_eisenstein_series_modular_forms _ _))))
    (zpow_ne_zero _ (sub_ne_zero.mpr hj))

private lemma fundamental_domain_subset_valuation_height_bounds_5 {τ : ℍ} (hasFDeriv_re_of_hasDerivAt : |τ.re| < 1 / 2) (hasFDeriv_im_of_hasDerivAt : 1 < τ.im) : τ ∈ 𝒟ᵒ := by
  refine ⟨?_, hasFDeriv_re_of_hasDerivAt⟩
  rw [Complex.normSq_apply]
  have h0 : (τ : ℂ).im = τ.im := rfl
  rw [h0]
  nlinarith [mul_self_nonneg (τ : ℂ).re]

private lemma j_injective_on_fundamental_domain {w τ : ℍ} (hw : w ∈ 𝒟) (hτ : τ ∈ 𝒟ᵒ) (hasFDeriv_im_of_hasDerivAt : w.im < τ.im) :
    modular_j_invariant_ratio w ≠ modular_j_invariant_ratio τ := by
  intro h
  obtain ⟨g, hg⟩ := same_image_implies_SL2Z_equivalence h.symm
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hτ (hg ▸ hw) with rfl | rfl
  · rw [one_smul] at hg
    rw [hg] at hasFDeriv_im_of_hasDerivAt
    exact lt_irrefl _ hasFDeriv_im_of_hasDerivAt
  · rw [ModularGroup.SL_neg_smul, one_smul] at hg
    rw [hg] at hasFDeriv_im_of_hasDerivAt
    exact lt_irrefl _ hasFDeriv_im_of_hasDerivAt

private lemma near_imaginary_axis_bounds {z : ℂ} {M : ℝ} (h : dist z ((M + 1 : ℝ) * Complex.I) < 1 / 4) :
    |z.re| < 1 / 2 ∧ M < z.im := by
  rw [dist_eq_norm] at h
  have h1 := (Complex.abs_re_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  rw [abs_lt] at h1 h2
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · linarith

private lemma analytic_continuation_upper_half_plane {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z | 0 < z.im})
    (hg : DifferentiableOn ℂ (fun z => g (ofComplex z)) {z | 0 < z.im}) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ : ℍ, |τ.re| < 1 / 2 → M < τ.im → f τ = g τ) (τ : ℍ) : f τ = g τ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz₀ : ((M + 1 : ℝ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z => f (ofComplex z)) =ᶠ[nhds ((M + 1 : ℝ) * Complex.I)]
      (fun z => g (ofComplex z)) := by
    filter_upwards [Metric.ball_mem_nhds ((M + 1 : ℝ) * Complex.I) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ := near_imaginary_axis_bounds hz
    have norm_nonneg_z : 0 < z.im := by linarith
    rw [ofComplex_apply_of_im_pos norm_nonneg_z]
    exact h _ hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  have heq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ homogeneous_form_eval_diophantine_approximation_main_2
  have h' := heq (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa only [ofComplex_apply] using h'

private def lower_unipotent (p : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (p : ℤ), 1], by simp [det_fin_two]⟩

private lemma lower_unipotent_reduces_to_identity_mod_p : (lower_unipotent p).1.map ((↑) : ℤ → ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower_unipotent]

private lemma lower_unipotent_decreases_im (τ : ℍ) (h : 1 < τ.im) :
    (lower_unipotent p • τ).im < τ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp only [lower_unipotent, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, Int.cast_natCast, Int.cast_one, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.natCast_re, coe_re, Complex.natCast_im, coe_im, zero_mul, sub_zero,
    Complex.one_re, Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h2 : τ.im * τ.im ≤ p * τ.im * (p * τ.im) := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp1 zero_le_one (by linarith))
      (mul_pos τ.im_pos τ.im_pos).le]
  have hD : 1 < (p * τ.re + 1) * (p * τ.re + 1) + p * τ.im * (p * τ.im) := by
    nlinarith [mul_self_nonneg ((p : ℝ) * τ.re + 1)]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma theta_invariance_under_sl2z (hF : fourier_analytic_identities) (H : good_coefficient_system t N₀ m₀ c F)
    (ht : t ≠ 0) (hψ : ψ.submodule_predicate_via_naturals t) (g : SL(2, ℤ)) {A r n : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → teichmuller_ring p} {m : subgroup_type p → Fin r → Fin r → teichmuller_ring p}
    {R : subgroup_type p → ℍ → ℍ → ℂ} (hn : 0 < n) (hb : ∀ i, qparam_expansion_property p A (b i) fun k => β i k)
    (hR : ∀ (ψ : subgroup_type p) τ₁ τ₂, ψ.submodule_predicate_via_naturals t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂)
    (h_sum_le_tower : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im →
      modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ → R ψ τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂) :
    exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = exponent_a c ψ m₀ N₀ := by
  have quadratic_form_real_part_nonnegativity : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_mem_span_4 : ∀ (φ : subgroup_type p) τ₁ τ₂, φ.submodule_predicate_via_naturals t →
      R φ τ₁ τ₂ = (n : ℂ)⁻¹ * ∑ i, ∑ i', (m φ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    intro φ τ₁ τ₂ hφ
    rw [← hR φ τ₁ τ₂ hφ, inv_mul_cancel_left₀ quadratic_form_real_part_nonnegativity]
  have h_derivative_2 : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
    fun i => mdifferentiable_iff.mp (hb i).1
  have hL : ∀ φ : subgroup_type p, φ.submodule_predicate_via_naturals t → ∀ τ₂,
      DifferentiableOn ℂ (fun z => R φ (ofComplex z) τ₂) {z | 0 < z.im} := by
    intro φ hφ τ₂
    simp_rw [h_mem_span_4 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => ((h_derivative_2 i).const_mul _).mul_const _) _
  have option_equiv_eq : ∀ φ : subgroup_type p, φ.submodule_predicate_via_naturals t → ∀ τ₁,
      DifferentiableOn ℂ (fun z => R φ τ₁ (ofComplex z)) {z | 0 < z.im} := by
    intro φ hφ τ₁
    simp_rw [h_mem_span_4 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => (h_derivative_2 i').const_mul _) _
  have hinv : ∀ φ : subgroup_type p, φ.submodule_predicate_via_naturals t → ∀ τ₁ τ₂, R φ (lower_unipotent p • τ₁) τ₂ = R φ τ₁ τ₂ := by
    intro φ hφ τ₁
    obtain ⟨C, hC⟩ := h_sum_le_tower φ hφ
    obtain ⟨Y, hY⟩ := H.sl2_transformation_law ht (adjugate_det_eq_t hφ) (lower_unipotent p) τ₁
    obtain ⟨h', hw⟩ := ModularGroup.exists_smul_mem_fd τ₁
    refine analytic_continuation_upper_half_plane (option_equiv_eq φ hφ _) (option_equiv_eq φ hφ τ₁)
      (M := max (max Y 1) (max (|C| / τ₁.im) (max (|C| / (lower_unipotent p • τ₁).im)
        (h' • τ₁).im))) (le_max_of_le_left (le_max_of_le_right zero_le_one)) ?_
    intro τ₂ hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    simp only [max_lt_iff] at hasFDeriv_im_of_hasDerivAt
    obtain ⟨⟨hY', h1⟩, spectrum_map_comp, implication_chain, hw'⟩ := hasFDeriv_im_of_hasDerivAt
    have hj : modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ := by
      rw [← j_invariant_sl2z_invariance_valuation_height_bounds_5_2 h' τ₁]
      exact j_injective_on_fundamental_domain hw (fundamental_domain_subset_valuation_height_bounds_5 hasFDeriv_re_of_hasDerivAt h1) hw'
    have h_j_neq : modular_j_invariant_ratio (lower_unipotent p • τ₁) ≠ modular_j_invariant_ratio τ₂ := by
      rw [j_invariant_sl2z_invariance_valuation_height_bounds_5_2]
      exact hj
    have norm_bound_4 : C < τ₁.im * τ₂.im := by
      have := (div_lt_iff₀ τ₁.im_pos).mp spectrum_map_comp
      nlinarith [le_abs_self C]
    have h_im_product : C < (lower_unipotent p • τ₁).im * τ₂.im := by
      have := (div_lt_iff₀ (lower_unipotent p • τ₁).im_pos).mp implication_chain
      nlinarith [le_abs_self C]
    have e := hY τ₂ hY'
    rw [lower_unipotent_reduces_to_identity_mod_p, subgroup_type.one_mul_submodule, sub_self, zpow_zero, one_mul] at e
    rw [hC _ _ h_im_product h_j_neq, hC _ _ norm_bound_4 hj, H.adjugate_swap hF hφ _ τ₂, H.adjugate_swap hF hφ τ₁ τ₂, e]
  rw [← sub_eq_zero]
  by_contra hk
  set K := exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - exponent_a c ψ m₀ N₀ with hK
  have h_measurable_rep := map_mul_psi_det_eq_t g hψ
  let τ₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
  have tau2_im_eq_two : τ₂.im = 2 := by
    change (2 * Complex.I).im = 2
    simp
  have hτ₂ : τ₂ ∈ 𝒟ᵒ := by
    refine fundamental_domain_subset_valuation_height_bounds_5 ?_ (by rw [tau2_im_eq_two]; norm_num)
    change |(2 * Complex.I).re| < 1 / 2
    norm_num
  obtain ⟨C₁, hC₁⟩ := h_sum_le_tower ψ hψ
  obtain ⟨C₂, hC₂⟩ := h_sum_le_tower _ h_measurable_rep
  obtain ⟨Y, hY⟩ := H.sl2_transformation_law ht hψ g τ₂
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  set M : ℝ := max (max Y (2 * (m₀ + 1) + 2)) (max (|C₁| / 2) (|C₂| / (g • τ₂).im)) with hM
  have omega1_relation : 0 ≤ M := le_max_of_le_left (le_max_of_le_right (by linarith))
  have cone_satisfaction : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ ∧
      C₁ < τ₁.im * τ₂.im ∧ C₂ < τ₁.im * (g • τ₂).im ∧ Y < τ₁.im ∧ 2 * (m₀ + 1) + 2 < τ₁.im := by
    intro τ₁ hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    simp only [hM, max_lt_iff] at hasFDeriv_im_of_hasDerivAt
    obtain ⟨⟨hY', h_det_norm_lower_bound⟩, hc1, norm_inv_two_complex_le_one⟩ := hasFDeriv_im_of_hasDerivAt
    refine ⟨Ne.symm (j_injective_on_fundamental_domain (ModularGroup.fdo_subset_fd hτ₂)
      (fundamental_domain_subset_valuation_height_bounds_5 hasFDeriv_re_of_hasDerivAt (by linarith)) (by rw [tau2_im_eq_two]; linarith)), ?_, ?_, hY', h_det_norm_lower_bound⟩
    · rw [tau2_im_eq_two]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hc1
      nlinarith [le_abs_self C₁]
    · have := (div_lt_iff₀ (g • τ₂).im_pos).mp norm_inv_two_complex_le_one
      nlinarith [le_abs_self C₂]
  have hreg : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im →
      R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g • τ₂) = qParam p τ₁ ^ K * R ψ τ₁ τ₂ := by
    intro τ₁ hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    obtain ⟨hj, hc1, norm_inv_two_complex_le_one, hY', -⟩ := cone_satisfaction τ₁ hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    have h_partition_prop : modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio (g • τ₂) := by
      rw [j_invariant_sl2z_invariance_valuation_height_bounds_5_2]
      exact hj
    rw [hC₂ _ _ norm_inv_two_complex_le_one h_partition_prop, hC₁ _ _ hc1 hj, hY τ₁ hY']
  have hq : DifferentiableOn ℂ (fun z => qParam p (ofComplex z : ℂ) ^ K * R ψ (ofComplex z) τ₂)
      {z | 0 < z.im} := by
    refine DifferentiableOn.mul ?_ (hL ψ hψ τ₂)
    refine DifferentiableOn.congr (f := fun z => qParam p z ^ K) ?_ ?_
    · intro z _
      exact ((differentiable_qParam z).zpow (Or.inl (qParam_ne_zero z))).differentiableWithinAt
    · intro z hz
      simp only [ofComplex_apply_of_im_pos hz]
  have cubic_diophantine_bound_for_helper_fn := analytic_continuation_upper_half_plane (hL _ h_measurable_rep (g • τ₂)) hq omega1_relation hreg
  let τ₀ : ℍ := UpperHalfPlane.mk ((M + 3 : ℝ) * Complex.I) (by simp; linarith)
  have tau_im_eq : τ₀.im = M + 3 := by
    change (((M + 3 : ℝ) : ℂ) * Complex.I).im = M + 3
    simp
  have h_tau_re_bound : |τ₀.re| < 1 / 2 := by
    change |(((M + 3 : ℝ) : ℂ) * Complex.I).re| < 1 / 2
    simp
  obtain ⟨sieve_bound, hc₀, -, -, tail_bound_2⟩ := cone_satisfaction τ₀ h_tau_re_bound (by rw [tau_im_eq]; linarith)
  have e₁ := cubic_diophantine_bound_for_helper_fn (lower_unipotent p • τ₀)
  rw [hinv _ h_measurable_rep, hinv _ hψ, hreg τ₀ h_tau_re_bound (by rw [tau_im_eq]; linarith)] at e₁
  have kernel_nonzero : R ψ τ₀ τ₂ ≠ 0 := by
    rw [hC₁ _ _ hc₀ sieve_bound]
    refine double_term_nonvanishing c ψ m₀ N₀ sieve_bound fun a d ha₁ _ _ hd₂ heq => ?_
    rw [tau2_im_eq_two] at heq
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
    have hd : (d : ℝ) ≤ m₀ := by exact_mod_cast hd₂
    nlinarith [τ₀.im_pos]
  have h_approx_2 := congrArg norm (mul_right_cancel₀ kernel_nonzero e₁)
  rw [norm_zpow, norm_zpow, qParam_norm_formula, qParam_norm_formula,
    zpow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le hk, Real.exp_eq_exp] at h_approx_2
  have hlt := lower_unipotent_decreases_im (p := p) τ₀ (by rw [tau_im_eq]; linarith)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp at h_approx_2
  nlinarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem good_coefficient_system.theta_mod_p_invariance (hF : fourier_analytic_identities) (H : good_coefficient_system t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.submodule_predicate_via_naturals t) (g : SL(2, ℤ)) :
    exponent_a c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = exponent_a c ψ m₀ N₀ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ x : subgroup_type p × Fin 2, (exponent_b x.2 c x.1 m₀ N₀).toNat ≤ A :=
    ⟨Finset.univ.sup fun x : subgroup_type p × Fin 2 => (exponent_b x.2 c x.1 m₀ N₀).toNat,
      fun x => Finset.le_sup (f := fun x : subgroup_type p × Fin 2 => (exponent_b x.2 c x.1 m₀ N₀).toNat)
        (Finset.mem_univ x)⟩
  have hA' : ∀ φ : subgroup_type p, φ.submodule_predicate_via_naturals t → ∀ k, exponent_b k c φ m₀ N₀ ≤ A := fun φ _ k =>
    (Int.self_le_toNat _).trans (Nat.cast_le.mpr (hA (φ, k)))
  obtain ⟨r, b, β, n, m, R, hn, hb, hR, h_sum_le_tower⟩ := H.p_adelic_kernel_decomposition hF hp ht hA'
  exact theta_invariance_under_sl2z hF H ht hψ g hn hb hR h_sum_le_tower

theorem good_coefficient_system.kernel_invariance_second_arg (hF : fourier_analytic_identities) (H : good_coefficient_system t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.submodule_predicate_via_naturals t) (g : SL(2, ℤ)) (τ₂ : ℍ) :
    ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      main_formula c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) = main_formula c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.sl2_transformation_law ht hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  rw [hY τ₁ hτ₁, H.theta_mod_p_invariance hF hp ht hψ g, sub_self, zpow_zero, one_mul]

theorem good_coefficient_system.kernel_invariance_first_arg (hF : fourier_analytic_identities) (H : good_coefficient_system t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.submodule_predicate_via_naturals t) (g : SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ Y : ℝ, ∀ τ₂ : ℍ, Y < τ₂.im →
      main_formula c ψ m₀ N₀ (g • τ₁) τ₂ = main_formula c (ψ * g.1.map ((↑) : ℤ → ZMod p)) m₀ N₀ τ₁ τ₂ := by
  have map_seq_eq_g : (ψ * g.1.map ((↑) : ℤ → ZMod p)).submodule_predicate_via_naturals t := by
    exact hψ.right (by simp [sl2z_det_mod_p])
  have hadj : g.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)).adjugate_image_submodule =
      ψ.adjugate_image_submodule := by
    rw [subgroup_type.adjugate_mul_2, subgroup_type.mul_assoc_left, mul_adjugate, sl2z_det_mod_p, one_smul, subgroup_type.one_mul_submodule]
  obtain ⟨Y, hY⟩ := H.kernel_invariance_second_arg hF hp ht (adjugate_det_eq_t map_seq_eq_g) g τ₁
  refine ⟨Y, fun τ₂ hτ₂ => ?_⟩
  have h := hY τ₂ hτ₂
  rw [hadj] at h
  rw [H.adjugate_swap hF hψ, h, ← H.adjugate_swap hF map_seq_eq_g]

end modular_forms_core.E
