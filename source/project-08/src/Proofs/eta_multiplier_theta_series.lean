module
public import Proofs.theta_series_gaussian_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Real UpperHalfPlane valuation_height_bounds_4
open scoped Classical

namespace eta_multiplier_and_cross_term

noncomputable def term (p : ℕ) (τ : ℍ) (m : ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))

lemma eta_term_summable (p : ℕ) [Fact p.Prime] (τ : ℍ) : Summable fun m : ℤ => ‖term p τ m‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ m : ℤ, term p τ m =
      jacobiTheta₂_term m 0 (((1 / (24 * p) : ℝ) : ℂ) * τ) := by
    intro m
    simp only [term, jacobiTheta₂_term]
    congr 1
    push_cast
    ring
  have hs : Summable fun m : ℤ => jacobiTheta₂_term m 0 (((1 / (24 * p) : ℝ) : ℂ) * τ) := by
    rw [summable_jacobiTheta₂_term_iff, Complex.im_ofReal_mul, coe_im]
    exact mul_pos (by positivity) τ.im_pos
  simp_rw [key]
  exact summable_norm_iff.mpr hs

noncomputable def meet_step_sub (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) (m : ℤ) : ℂ :=
  if (m : ZMod 48) = c ∧ (m : ZMod p) = x then term p τ m else 0

lemma theta_series_equals_tsum (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    theta_series_component c τ x = ∑' m : ℤ, meet_step_sub p c τ x m := rfl

lemma theta_series_summable_eta_multiplier_and_cross_term (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    Summable fun m : ℤ => ‖meet_step_sub p c τ x m‖ :=
  (eta_term_summable p τ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => by unfold meet_step_sub; split_ifs <;> simp)

noncomputable def cross_term (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p)
    (z : ℤ × ℤ) : ℂ :=
  if (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a then
    term p τ z.1 * starRingEnd ℂ (term p τ z.2) * scaled_additive_character (-((z.1 : ZMod p) + (z.2 : ZMod p)) * b)
  else 0

lemma gauss_sum_unit_norm (p : ℕ) [Fact p.Prime] (t : ZMod p) : ‖scaled_additive_character t‖ = 1 := by
  simp [scaled_additive_character, ZMod.stdAddChar_apply]

lemma theta_shift_identity_eta_multiplier_and_cross_term (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    theta_series_component c τ (x + a) * starRingEnd ℂ (theta_series_component c τ x) * scaled_additive_character (-(2 * x + a) * b) =
      ∑' z : ℤ × ℤ, meet_step_sub p c τ (x + a) z.1 * starRingEnd ℂ (meet_step_sub p c τ x z.2) *
        scaled_additive_character (-(2 * x + a) * b) := by
  have h1 := theta_series_summable_eta_multiplier_and_cross_term p c τ (x + a)
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (meet_step_sub p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using theta_series_summable_eta_multiplier_and_cross_term p c τ x
  rw [theta_series_equals_tsum, theta_series_equals_tsum, Complex.conj_tsum, tsum_mul_tsum_of_summable_norm h1 h2,
    tsum_mul_right]

lemma theta_shift_summable (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    Summable fun z : ℤ × ℤ => meet_step_sub p c τ (x + a) z.1 * starRingEnd ℂ (meet_step_sub p c τ x z.2) *
      scaled_additive_character (-(2 * x + a) * b) := by
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (meet_step_sub p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using theta_series_summable_eta_multiplier_and_cross_term p c τ x
  exact (summable_mul_of_summable_norm (theta_series_summable_eta_multiplier_and_cross_term p c τ (x + a)) h2).mul_right _

lemma sum_over_zmod_p_equals_cross_term (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (z : ℤ × ℤ) :
    ∑ x : ZMod p, meet_step_sub p c τ (x + a) z.1 * starRingEnd ℂ (meet_step_sub p c τ x z.2) *
      scaled_additive_character (-(2 * x + a) * b) = cross_term p c τ a b z := by
  rw [Finset.sum_eq_single (z.2 : ZMod p)]
  · have e : (z.1 : ZMod p) = (z.2 : ZMod p) + a ↔ (z.1 : ZMod p) - (z.2 : ZMod p) = a := sub_eq_iff_eq_add'.symm
    by_cases h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
    · obtain ⟨h1, h2, h3⟩ := h
      have hw : -(2 * (z.2 : ZMod p) + a) * b = -((z.1 : ZMod p) + (z.2 : ZMod p)) * b := by
        rw [← h3]; ring
      rw [hw]
      simp [meet_step_sub, cross_term, h1, h2, h3, e]
    · simp only [cross_term, h, ↓reduceIte]
      simp only [meet_step_sub, and_true, e]
      by_cases h1 : (z.1 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
      · have h2 : (z.2 : ZMod 48) ≠ c := fun h2 => h ⟨h1.1, h2, h1.2⟩
        simp [h2]
      · simp [h1]
  · intro x _ hx
    simp [meet_step_sub, Ne.symm hx]
  · simp

noncomputable def congruence_class_embedding (c : ZMod 48) (k : ℤ × ℤ) : ℤ × ℤ :=
  ((c.val : ℤ) + 48 * k.2 + 48 * k.1, (c.val : ℤ) + 48 * k.2)

lemma congruence_class_embedding_injective (c : ZMod 48) : Function.Injective (congruence_class_embedding c) := by
  intro k l h
  simp only [congruence_class_embedding, Prod.ext_iff] at h
  ext <;> omega

lemma mod48_representative_decomposition {m : ℤ} {c : ZMod 48} (h : (m : ZMod 48) = c) :
    ∃ s : ℤ, m = c.val + 48 * s := by
  have h0 : ((m - c.val : ℤ) : ZMod 48) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mp h0
  exact ⟨s, by push_cast at hs; linarith⟩

lemma cross_term_support_in_range (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Function.support (cross_term p c τ a b) ⊆ Set.range (congruence_class_embedding c) := by
  intro z hz
  have h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a := by
    by_contra h
    exact hz (by simp only [cross_term, h, ↓reduceIte])
  obtain ⟨s, hs⟩ := mod48_representative_decomposition h.1
  obtain ⟨t, ht⟩ := mod48_representative_decomposition h.2.1
  exact ⟨(s - t, t), Prod.ext (by simp only [congruence_class_embedding]; linarith) (by simp only [congruence_class_embedding]; linarith)⟩

lemma cross_term_summable (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Summable (cross_term p c τ a b) := by
  refine Summable.of_norm_bounded
    (Summable.mul_norm (eta_term_summable p τ) (eta_term_summable p τ)) fun z => ?_
  unfold cross_term
  split_ifs
  · simp [gauss_sum_unit_norm]
  · simp only [norm_zero]
    positivity

lemma phase_factor_exp_formula (p : ℕ) [Fact p.Prime] (u : ℤ) (b : ZMod p) :
    scaled_additive_character (-(u : ZMod p) * b) =
      Complex.exp (((-u : ℤ) : ℂ) * (2 * π * Complex.I * ((48 : ZMod p)⁻¹ * b).val / p)) := by
  have e : (48 : ZMod p)⁻¹ * (-(u : ZMod p) * b) = (-u) • ((48 : ZMod p)⁻¹ * b) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [scaled_additive_character, e, AddChar.map_zsmul_eq_zpow, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    Complex.exp_int_mul]

lemma cross_term_evaluated (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (d j : ℤ) :
    cross_term p c τ a b (congruence_class_embedding c (d, j)) =
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0 := by
  have h_four_le_b_pow : (48 : ZMod 48) = 0 := rfl
  have h1 : (((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod 48) = c := by
    push_cast; rw [h_four_le_b_pow, ZMod.natCast_zmod_val]; ring
  have h2 : (((c.val : ℤ) + 48 * j : ℤ) : ZMod 48) = c := by
    push_cast; rw [h_four_le_b_pow, ZMod.natCast_zmod_val]; ring
  have h3 : ((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) - (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = ((48 * d : ℤ) : ZMod p) := by push_cast; ring
  have hu : -((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) + (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = -(((2 * c.val + 48 * d + 96 * j : ℤ)) : ZMod p) := by push_cast; ring
  simp only [cross_term, congruence_class_embedding, h1, h2, h3, true_and]
  split_ifs
  · rw [hu, phase_factor_exp_formula, term, term, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have hτ : (τ : ℂ) = τ.re + τ.im * Complex.I := by
      rw [← coe_re, ← coe_im, Complex.re_add_im]
    simp only [map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      map_intCast, map_ofNat, map_add, hτ]
    push_cast
    linear_combination (2 * π * τ.im * ((((c.val : ℂ) + 48 * j + 48 * d) ^ 2 +
      ((c.val : ℂ) + 48 * j) ^ 2)) / (48 * p)) * Complex.I_sq
  · rfl

end eta_multiplier_and_cross_term

open eta_multiplier_and_cross_term in
theorem main_theorem_modular_forms_eisenstein_galois : eta_multiplier_and_cross_term := by
  intro p _ c τ a b _
  have hs : ∀ x : ZMod p, Summable fun z : ℤ × ℤ => meet_step_sub p c τ (x + a) z.1 *
      starRingEnd ℂ (meet_step_sub p c τ x z.2) * scaled_additive_character (-(2 * x + a) * b) :=
    theta_shift_summable p c τ a b
  rw [bilinear_sum_over_zmod_p, Finset.sum_congr rfl fun x _ => theta_shift_identity_eta_multiplier_and_cross_term p c τ a b x,
    ← Summable.tsum_finsetSum fun x _ => hs x, tsum_congr (sum_over_zmod_p_equals_cross_term p c τ a b),
    ← (congruence_class_embedding_injective c).tsum_eq (cross_term_support_in_range p c τ a b),
    Summable.tsum_prod (f := fun k => cross_term p c τ a b (congruence_class_embedding c k)) ((cross_term_summable p c τ a b).comp_injective (congruence_class_embedding_injective c))]
  exact tsum_congr fun d => tsum_congr fun j => cross_term_evaluated p c τ a b d j

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
