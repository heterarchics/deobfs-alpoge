module
public import Proofs.qparam_log_expansion
public import Proofs.eisenstein_difference_series
public import Proofs.power_series_vanishing

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

private theorem j_invariant_mdifferentiable : MDiff modular_j_invariant_ratio :=
  (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private theorem j_surjective_onto_C (a : ℂ) : ∃ τ : ℍ, modular_j_invariant_ratio τ ≠ a := by
  obtain ⟨δ, hδ, hj⟩ := qparam_injective_near_cusp
  set x : ℝ := min δ (1 / 2) with hx
  have hx0 : 0 < x := lt_min hδ (by norm_num)
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨τ₁, h₁⟩ := qparam_surjective_onto_interval one_pos hx0 hx1
  obtain ⟨τ₂, h₂⟩ := qparam_surjective_onto_interval one_pos (half_pos hx0) (by linarith)
  have kernel_nonzero : modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ := by
    refine hj τ₁ τ₂ ?_ ?_ ?_
    · rw [h₁, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact min_le_left _ _
    · rw [h₂, Complex.norm_real, Real.norm_of_nonneg (half_pos hx0).le]
      linarith [min_le_left δ (1 / 2)]
    · rw [h₁, h₂]
      intro h
      have := Complex.ofReal_injective h
      linarith
  by_cases h : modular_j_invariant_ratio τ₁ = a
  · exact ⟨τ₂, fun h' => kernel_nonzero (h.trans h'.symm)⟩
  · exact ⟨τ₁, h⟩

private theorem discriminant_of_linear_transform_mdiff {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex ((a : ℂ) * τ + b)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  have hmaps : Set.MapsTo (fun z : ℂ => (a : ℂ) * z + b) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at hz ⊢
    positivity
  refine (hΔ.comp (by fun_prop : Differentiable ℂ fun z : ℂ => (a : ℂ) * z + b).differentiableOn
    hmaps).congr fun z hz => ?_
  rw [Function.comp_apply, ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  rfl

private theorem eisenstein_series_mdiff (k : Fin 2) (ψ : mat2_zmod_p p) : MDiff (discriminant_modular_form_valuation_height_bounds_5 k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases h : ψ 1 0 = 0
  · have e : discriminant_modular_form_valuation_height_bounds_5 k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((p : ℝ) : ℂ) * τ + ((0 : ℝ) : ℂ))) := by
      funext τ
      simp [discriminant_modular_form_valuation_height_bounds_5, h]
    rw [e]
    exact discriminant_of_linear_transform_mdiff hp 0
  · set n : ℕ := (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val with hn
    have e : discriminant_modular_form_valuation_height_bounds_5 k ψ = fun τ : ℍ =>
        ModularForm.discriminant (ofComplex (((1 / p : ℝ) : ℂ) * τ + ((n / p : ℝ) : ℂ))) := by
      funext τ
      simp only [discriminant_modular_form_valuation_height_bounds_5, h, ite_false, hn]
      congr 2
      push_cast
      ring
    rw [e]
    exact discriminant_of_linear_transform_mdiff (by positivity) _

private noncomputable def auxiliary_complex_function_def (c : cocycle_type p) (ψ : mat2_zmod_p p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * main_expression_two_var c ψ m₀ τ₁ τ₂ ^ 24 *
    (discriminant_modular_form_valuation_height_bounds_5 0 ψ τ₁ * discriminant_modular_form_valuation_height_bounds_5 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀

private theorem coefficient_ratio_formula (τ₁ τ₂ : ℍ) : main_formula c ψ m₀ N₀ τ₁ τ₂ =
    auxiliary_complex_function_def c ψ m₀ N₀ τ₁ τ₂ / (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ correction_exponent_valuation_height_bounds_5 c ψ m₀ := rfl

private theorem differentiable_on {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => main_expression_two_var c ψ m₀ (ofComplex z) w) U) :
    DifferentiableOn ℂ (fun z => auxiliary_complex_function_def c ψ m₀ N₀ (ofComplex z) w) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (eisenstein_series_mdiff (p := p) 0 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    (((hL.mul (differentiableOn_const _)).div (hΔ.mul (differentiableOn_const _))
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem differentiability_preserved_under_N0_substitution {U : Set ℂ} (hU : U ⊆ {z | 0 < z.im}) (w : ℍ)
    (hS : DifferentiableOn ℂ (fun z => main_expression_two_var c ψ m₀ w (ofComplex z)) U) :
    DifferentiableOn ℂ (fun z => auxiliary_complex_function_def c ψ m₀ N₀ w (ofComplex z)) U := by
  have hL := (UpperHalfPlane.mdifferentiable_iff.mp (eisenstein_series_mdiff (p := p) 1 ψ)).mono hU
  have hΔ := (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').mono hU
  exact ((differentiableOn_const _).mul (hS.pow 24)).mul
    ((((differentiableOn_const _).mul hL).div ((differentiableOn_const _).mul hΔ)
      fun z _ => mul_ne_zero (ModularForm.discriminant_ne_zero _)
        (ModularForm.discriminant_ne_zero _)).pow N₀)

private theorem rational_function_identity_extension {B Y : ℝ} (hB : 0 ≤ B) {r n d : ℂ → ℂ} {e : ℤ}
    (hr : DifferentiableOn ℂ r {z | B < z.im}) (hn : DifferentiableOn ℂ n {z | B < z.im})
    (hd : DifferentiableOn ℂ d {z | 0 < z.im}) (moller_character_formula : ∃ z : ℂ, 0 < z.im ∧ d z ≠ 0)
    (h : ∀ z : ℂ, B < z.im → Y < z.im → d z ≠ 0 → r z = n z / d z ^ e)
    {z : ℂ} (hz : B < z.im) (h_extra_36 : d z ≠ 0) : r z = n z / d z ^ e := by
  set U : Set ℂ := {z | B < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h_mem_set_2 : U ⊆ {z : ℂ | 0 < z.im} := fun z hz => lt_of_le_of_lt hB hz
  have key : ∀ z : ℂ, d z ≠ 0 →
      (r z = n z / d z ^ e ↔ r z * d z ^ e.toNat - n z * d z ^ (-e).toNat = 0) := by
    intro z hz
    have hA : d z ^ e.toNat ≠ 0 := pow_ne_zero _ hz
    have hB' : d z ^ (-e).toNat ≠ 0 := pow_ne_zero _ hz
    have he : d z ^ e = d z ^ e.toNat / d z ^ (-e).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz, Int.toNat_sub_toNat_neg]
    rw [he, eq_div_iff (div_ne_zero hA hB'), ← mul_div_assoc, div_eq_iff hB', sub_eq_zero]
  have hiso : ∀ z₀ ∈ U, ∀ᶠ z in 𝓝[≠] z₀, d z ≠ 0 := by
    intro z₀ hz₀
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have h0 := (hd.analyticOnNhd hH).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected (h_mem_set_2 hz₀) (hcon.mono fun z hz => not_not.mp hz)
    obtain ⟨z₁, hz₁, kernel_nonzero⟩ := moller_character_formula
    exact kernel_nonzero (h0 hz₁)
  set G : ℂ → ℂ := fun z => r z * d z ^ e.toNat - n z * d z ^ (-e).toNat with hG
  have hdU : DifferentiableOn ℂ d U := hd.mono h_mem_set_2
  have h_log_height_bound_6 : DifferentiableOn ℂ G U := (hr.mul (hdU.pow _)).sub (hn.mul (hdU.pow _))
  set z₀ : ℂ := ((max B Y + 1 : ℝ) : ℂ) * Complex.I with z_zero_def
  have im_eq_max : z₀.im = max B Y + 1 := by simp [z_zero_def]
  have hz₀ : z₀ ∈ U := by
    change B < z₀.im
    rw [im_eq_max]
    linarith [le_max_left B Y]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝[≠] z₀, G w = 0 := by
    have hV : {w : ℂ | max B Y < w.im} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by change max B Y < z₀.im; rw [im_eq_max]; linarith)
    filter_upwards [hiso z₀ hz₀, mem_nhdsWithin_of_mem_nhds hV] with w hw hwV
    exact (key w hw).mp (h w (lt_of_le_of_lt (le_max_left _ _) hwV)
      (lt_of_le_of_lt (le_max_right _ _) hwV) hw)
  have h0 := (h_log_height_bound_6.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt B).isPreconnected hz₀ homogeneous_form_eval_diophantine_approximation_main_2.frequently
  exact (key z h_extra_36).mpr (h0 hz)

private theorem ofComplex_im_eq_im {z : ℂ} (hz : 0 < z.im) : (ofComplex z).im = z.im := by
  rw [ofComplex_apply_of_im_pos hz]
  rfl

theorem poincare_series_coefficient_conditions.uniform_lower_bound_for_R_approximation (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    {R : ℍ → ℍ → ℂ} (h₁ : ∀ τ₂, MDiff fun τ₁ => R τ₁ τ₂) (h₂ : ∀ τ₁, MDiff (R τ₁))
    (hY : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
      R τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂) :
    ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
      R τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := hY
  obtain ⟨C₁, hC₁⟩ := H.theta_series_alt_diff_on_region hψ
  obtain ⟨C₂, hC₂⟩ := H.theta_series_alt_diff_in_tau hψ
  set C : ℝ := max (max C₁ C₂) 0 with hC
  have valuation_compat_3 : 0 ≤ C := le_max_right _ _
  have h_c1_le_c : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h_c2_le_c : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hj := UpperHalfPlane.mdifferentiable_iff.mp j_invariant_mdifferentiable
  have step : ∀ τ₁ τ₂ : ℍ, Y < τ₂.im → C < τ₁.im * τ₂.im → modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ →
      R τ₁ τ₂ = main_formula c ψ m₀ N₀ τ₁ τ₂ := by
    intro τ₁ τ₂ h_map_im_eq hτ kernel_nonzero
    have hy := τ₂.im_pos
    have hB : 0 ≤ C / τ₂.im := div_nonneg valuation_compat_3 hy.le
    have hreg : ∀ z : ℂ, C / τ₂.im < z.im ↔ C < z.im * τ₂.im := fun z => div_lt_iff₀ hy
    have h_mem_set_2 : {z : ℂ | C / τ₂.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
      fun z hz => lt_of_le_of_lt hB hz
    have hS : DifferentiableOn ℂ (fun z => main_expression_two_var c ψ m₀ (ofComplex z) τ₂)
        {z | C / τ₂.im < z.im} :=
      (hC₁ τ₂).mono fun z hz => lt_of_le_of_lt h_c1_le_c ((hreg z).mp hz)
    have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₁ τ₂)).mono h_mem_set_2
    have hd : DifferentiableOn ℂ (fun z => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₂) {z | 0 < z.im} :=
      hj.sub (differentiableOn_const _)
    obtain ⟨τ₀, h_tau0_nonneg⟩ := j_surjective_onto_C (modular_j_invariant_ratio τ₂)
    have key := rational_function_identity_extension (Y := Y) (e := correction_exponent_valuation_height_bounds_5 c ψ m₀) hB hr
      (differentiable_on (N₀ := N₀) h_mem_set_2 τ₂ hS) hd
      ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr h_tau0_nonneg⟩
      (fun z h_indexed_eq h_y_lt_im h_extra_36 => by
        have norm_nonneg_z : 0 < z.im := lt_of_le_of_lt hB h_indexed_eq
        have := hY (ofComplex z) τ₂ (by rwa [ofComplex_im_eq_im norm_nonneg_z]) h_map_im_eq (sub_ne_zero.mp h_extra_36)
        simpa only [Function.comp_apply, coefficient_ratio_formula] using this)
      (z := τ₁) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr kernel_nonzero)
    simpa only [Function.comp_apply, ofComplex_apply, coefficient_ratio_formula] using key
  refine ⟨C, fun τ₁ τ₂ hτ kernel_nonzero => ?_⟩
  have hy := τ₁.im_pos
  have hB : 0 ≤ C / τ₁.im := div_nonneg valuation_compat_3 hy.le
  have hreg : ∀ z : ℂ, C / τ₁.im < z.im ↔ C < τ₁.im * z.im := fun z => div_lt_iff₀' hy
  have h_mem_set_2 : {z : ℂ | C / τ₁.im < z.im} ⊆ {z : ℂ | 0 < z.im} :=
    fun z hz => lt_of_le_of_lt hB hz
  have hS : DifferentiableOn ℂ (fun z => main_expression_two_var c ψ m₀ τ₁ (ofComplex z))
      {z | C / τ₁.im < z.im} :=
    (hC₂ τ₁).mono fun z hz => lt_of_le_of_lt h_c2_le_c ((hreg z).mp hz)
  have hr := (UpperHalfPlane.mdifferentiable_iff.mp (h₂ τ₁)).mono h_mem_set_2
  have hd : DifferentiableOn ℂ (fun z => modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio (ofComplex z)) {z | 0 < z.im} :=
    (differentiableOn_const _).sub hj
  obtain ⟨τ₀, h_tau0_nonneg⟩ := j_surjective_onto_C (modular_j_invariant_ratio τ₁)
  have key := rational_function_identity_extension (Y := Y) (e := correction_exponent_valuation_height_bounds_5 c ψ m₀) hB hr
    (differentiability_preserved_under_N0_substitution (N₀ := N₀) h_mem_set_2 τ₁ hS) hd
    ⟨τ₀, τ₀.im_pos, by simpa [ofComplex_apply] using sub_ne_zero.mpr (Ne.symm h_tau0_nonneg)⟩
    (fun z h_indexed_eq h_y_lt_im h_extra_36 => by
      have norm_nonneg_z : 0 < z.im := lt_of_le_of_lt hB h_indexed_eq
      have := step τ₁ (ofComplex z) (by rwa [ofComplex_im_eq_im norm_nonneg_z])
        (by rw [ofComplex_im_eq_im norm_nonneg_z]; exact (hreg z).mp h_indexed_eq) (sub_ne_zero.mp h_extra_36)
      simpa only [Function.comp_apply, coefficient_ratio_formula] using this)
    (z := τ₂) ((hreg _).mpr hτ) (by simpa [ofComplex_apply] using sub_ne_zero.mpr kernel_nonzero)
  simpa only [Function.comp_apply, ofComplex_apply, coefficient_ratio_formula] using key

end valuation_height_bounds_4
