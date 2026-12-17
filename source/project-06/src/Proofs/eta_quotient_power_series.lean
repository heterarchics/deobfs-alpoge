module
public import Proofs.teichmuller_matrix_separation
public import Proofs.eisenstein_series_identities
public import Proofs.modular_forms_sl2z
public import Proofs.qexpansion_algebra
public import Proofs.power_series_multidiff
public import Proofs.eisenstein_power_series
public import Proofs.qparam_discriminant_cusp
public import Proofs.modular_form_vanishing_identity

@[expose] public section


namespace valuation_height_bounds_3.iterate_bound_arithmetic

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def eta_quotient_power_series (k p : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℤ) else 0

private lemma qparam_to_the_p_identity (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = cexp (2 * π * Complex.I * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

private lemma modular_form_coefficient_condition {k : ℕ} (hk : 3 ≤ k) (transfer_prop_a : Even k) (c : ℤ)
    (hc : -(2 * k / bernoulli k : ℂ) = c) (p : ℕ) (hp : 0 < p) :
    has_sum_qparam_condition p 0 (fun τ => ModularForm.E hk τ)
      (PowerSeries.map (Int.castRingHom ℂ) (eta_quotient_power_series k p c)) := by
  intro τ
  set T := Function.Periodic.qParam p τ
  set q := cexp (2 * π * Complex.I * τ)
  have hs := EisensteinSeries.summable_sigma_mul_cexp_pow (by omega : 1 ≤ k) τ
  have complex_sign_to_zmod2 : ModularForm.E hk τ =
      1 + c * ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n := by
    rw [EisensteinSeries.q_expansion_bernoulli hk transfer_prop_a τ]
    simp_rw [zpow_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n),
      hs.tsum_eq_zero_add, ← hc]
    simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]
    ring
  have hsum : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) +
      c * ((ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n)) (ModularForm.E hk τ) := by
    rw [complex_sign_to_zmod2]
    exact (hasSum_ite_eq 0 (1 : ℂ)).add (hs.hasSum.mul_left _)
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b h => by
    simpa [hp.ne'] using h
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) (eta_quotient_power_series k p c)) =
        if m = 0 then 1
        else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℂ) else 0 := by
    simp only [eta_quotient_power_series, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  simp only [pow_zero, one_mul]
  rw [← (hinj).hasSum_iff]
  · convert hsum using 1
    funext n
    simp only [Function.comp_apply, hcoeff, pow_mul, T, qparam_to_the_p_identity p hp τ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : p * n ≠ 0 := by positivity
      have h2 : n ≠ 0 := hn.ne'
      simp [h1, h2, Nat.mul_div_cancel_left n hp, q, mul_assoc]
  · intro m hm
    rw [hcoeff]
    have h0 : m ≠ 0 := fun h => hm ⟨0, by simp [h]⟩
    have hd : ¬ p ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [h0, hd]

private lemma power_series_constant_coeff_one (k p : ℕ) (c : ℤ) :
    PowerSeries.constantCoeff (eta_quotient_power_series k p c) = 1 := by
  simp [eta_quotient_power_series]

private lemma discriminant_inverse_modular_existence (p : ℕ) (hp : 0 < p) :
    ∃ A : PowerSeries ℂ, PowerSeries.constantCoeff A = 1 ∧
      has_sum_qparam_condition p p (fun τ => (ModularForm.discriminant τ)⁻¹ * ModularForm.E₄ τ *
        ModularForm.E₆ τ) A := by
  have h_3 : bernoulli 4 = -1 / 30 := by decide +kernel
  have coefficients_integral : bernoulli 6 = 1 / 42 := by decide +kernel
  have h₄ : has_sum_qparam_condition p 0 (fun τ => ModularForm.E₄ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (eta_quotient_power_series 4 p 240)) :=
    modular_form_coefficient_condition (by norm_num) ⟨2, rfl⟩ 240 (by rw [h_3]; norm_num) p hp
  have h₆ : has_sum_qparam_condition p 0 (fun τ => ModularForm.E₆ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (eta_quotient_power_series 6 p (-504))) :=
    modular_form_coefficient_condition (by norm_num) ⟨3, rfl⟩ (-504) (by rw [coefficients_integral]; norm_num) p hp
  obtain ⟨d, moller_character_formula, hd⟩ := exists_integral_power_series_for_discriminant_inverse p hp
  refine ⟨_, ?_, (hd.mul hp h₄).mul hp h₆⟩
  rw [map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, moller_character_formula,
    power_series_constant_coeff_one, map_one, mul_one]

private lemma neg_one_val_plus_one_eq_p_valuation_height_bounds_5 (p : ℕ) [Fact (1 < p)] : (-1 : ZMod p).val + 1 = p := by
  have : Fact (1 < p) := ⟨(prime_gt_one_props_instance p).one_lt⟩
  rw [ZMod.neg_val, ZMod.val_one]
  simp only [one_ne_zero, ↓reduceIte]
  have := (prime_gt_one_props_instance p).one_lt
  omega

private lemma coeff_zero_of_power_series (p : ℕ) [Fact (1 < p)] (s : ZMod p) :
    PowerSeries.coeff 0 (power_series_from_ZMod_vec p ![s, -1]) = 1 / 12 := by
  have h := neg_one_val_plus_one_eq_p_valuation_height_bounds_5 p
  have ha : (-1 : ZMod p).val ≠ 0 := by
    have := (prime_gt_one_props_instance p).two_le
    omega
  simp [power_series_from_ZMod_vec, Eisenstein_like_power_series, ha]

private lemma coeff_one_of_power_series (p : ℕ) [Fact (1 < p)] (hp : 3 ≤ p) (s : ZMod p) :
    PowerSeries.coeff 1 (power_series_from_ZMod_vec p ![s, -1]) = std_add_char_zmod p ^ s.val := by
  have h := neg_one_val_plus_one_eq_p_valuation_height_bounds_5 p
  have h1 : ¬ (-1 : ZMod p).val ∣ 1 := fun hd => by
    have := Nat.le_of_dvd one_pos hd
    omega
  have h2 : p = 1 + (-1 : ZMod p).val := by omega
  have h3 : p + (-1 : ZMod p).val ≠ 1 := by omega
  have h4 : p ≠ 1 := by omega
  simp only [power_series_from_ZMod_vec, Eisenstein_like_power_series, PowerSeries.coeff_mk]
  simpa [h1, h3, h4] using fun h' => absurd h2 h'

private lemma congruence_relation_for_power_series (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (boolean_component_weight : v ≠ 0)
    (A : PowerSeries ℂ) (hA : has_sum_qparam_condition p p (fun τ => (ModularForm.discriminant τ)⁻¹ *
      ModularForm.E₄ τ * ModularForm.E₆ τ) A) :
    has_sum_qparam_condition p p (fun τ => (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p v τ)
      (-(PowerSeries.C (12 * (p : ℂ)) * (A * power_series_from_ZMod_vec p v))) := by
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have morphism_evaluation_at_points := (power_series_identity_mod_p p v boolean_component_weight).qexpansion_smul (-(12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹))
  rw [← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel_right₀ hπ, map_neg, neg_mul] at morphism_evaluation_at_points
  have h := hA.mul hp morphism_evaluation_at_points
  rw [add_zero, mul_neg, mul_left_comm] at h
  intro τ
  convert h τ using 2
  have hΔ := ModularForm.discriminant_ne_zero τ
  simp only [power_of_twelve_p, scaled_weierstrass_triple, equals_pi4_E4, equals_pi6_E6, equals_pi12_discriminant]
  push_cast
  norm_num
  field_simp
  ring

theorem beta_difference_divisibility_holds_valuation_height_bounds_5 : beta_difference_divisibility_valuation_height_bounds_5 := by
  intro p _ hp3
  have hp : 0 < p := (prime_gt_one_props_instance p).pos
  obtain ⟨A, h_poly_coeff_nonneg, hA⟩ := discriminant_inverse_modular_existence p hp
  have boolean_component_weight : ∀ t : ZMod p, (![t, -1] : Fin 2 → ZMod p) ≠ 0 := fun t h => by
    have := congrFun h 1
    simp at this
  have key : ∀ (t : ZMod p) (β : ℕ → ℂ),
      qparam_expansion_property p p (fun τ => power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p ![t, -1] τ) β →
      β 0 = -p ∧ β 1 = -(12 * p * std_add_char_zmod p ^ t.val) - PowerSeries.coeff 1 A * p := by
    intro t β hβ
    have hq : has_sum_qparam_condition p p (fun τ => (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p ![t, -1] τ)
        (PowerSeries.mk β) := fun τ => by simpa only [PowerSeries.coeff_mk] using hβ.2 τ
    have e := has_sum_qparam_condition.unique_2 hp hq (congruence_relation_for_power_series p _ (boolean_component_weight t) A hA)
    have c₀ := congrArg (PowerSeries.coeff 0) e
    have c₁ := congrArg (PowerSeries.coeff 1) e
    have h_second_component_10 : PowerSeries.coeff 0 A = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_poly_coeff_nonneg]
    simp only [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_C_mul] at c₀ c₁
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₀
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := 0),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₁
    constructor
    · rw [c₀, h_second_component_10, coeff_zero_of_power_series]
      ring
    · rw [c₁]
      simp only [zero_add, h_second_component_10, coeff_zero_of_power_series, coeff_one_of_power_series p hp3]
      ring
  refine ⟨-12 * p, by have := (prime_gt_one_props_instance p).ne_zero; omega, ⟨-1, by ring⟩, ?_⟩
  intro s s' β β' hβ hβ'
  obtain ⟨h0, h1⟩ := key s β hβ
  obtain ⟨k_nonneg, h_coeff_eq_8⟩ := key s' β' hβ'
  refine ⟨h0.trans k_nonneg.symm, ?_⟩
  rw [h1, h_coeff_eq_8]
  push_cast
  ring

end valuation_height_bounds_3.iterate_bound_arithmetic
