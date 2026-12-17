import Proofs.transcendence_basis_derivations
import Proofs.finite_place_residue_char
import Proofs.place_valuation_ideal_order

section

noncomputable section
namespace multivariate_polynomial_homogeneous.seminorm_approximation_pairings.weighted_family.finite_place_evaluation
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_unit_value (w : FinitePlace F) {m : ℕ} (h : ¬ valuation_transfer_main.residue_char_finite_place_residue_characteristic w ∣ m) :
    w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [valuation_transfer_main.maximal_ideal_membership_char]
    exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'

theorem padic_norm_prime_power_finite_place_evaluation (p : ℕ) [Fact p.Prime] (k : ℕ) : padicNorm p ((p : ℚ) ^ k) =
    ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]

theorem infinite_place_nat_eq_place_value_bounds (w : FinitePlace F) {f : ℕ} (rational_in_zmultiples_implies_zero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = valuation_transfer_main.residue_char_finite_place_residue_characteristic w ^ f) (m : ℕ) :
    w (m : F) = ((padicNorm (valuation_transfer_main.residue_char_finite_place_residue_characteristic w) m : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have := w.maximalIdeal.isPrime
  have : Fact (valuation_transfer_main.residue_char_finite_place_residue_characteristic w).Prime := ⟨valuation_transfer_main.residue_char_is_prime_finite_place_characteristic w⟩
  have he : 0 < w.maximalIdeal.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
  rcases eq_or_ne m 0 with rfl | hm
  · simp [(Nat.mul_pos he rational_in_zmultiples_implies_zero).ne']
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (valuation_transfer_main.residue_char_is_prime_finite_place_characteristic
      w).ne_one
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, finite_place_unit_value w hm',
    valuation_transfer_main.finite_place_eval_equals_norm_inv_ramification, hf, Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ),
        padic_norm_prime_power_finite_place_evaluation,
    (padicNorm.nat_eq_one_iff m').mpr hm']
  push_cast
  ring

theorem finite_place_int_eval_formula_finite_place_evaluation (w : FinitePlace F) {f : ℕ} (rational_in_zmultiples_implies_zero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = valuation_transfer_main.residue_char_finite_place_residue_characteristic w ^ f) (z : ℤ) :
    w (z : F) = ((padicNorm (valuation_transfer_main.residue_char_finite_place_residue_characteristic w) z : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (valuation_transfer_main.residue_char_finite_place_residue_characteristic w).Prime := ⟨valuation_transfer_main.residue_char_is_prime_finite_place_characteristic w⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using infinite_place_nat_eq_place_value_bounds w rational_in_zmultiples_implies_zero hf m
  · simpa [padicNorm.neg] using infinite_place_nat_eq_place_value_bounds w rational_in_zmultiples_implies_zero hf m

theorem finite_place_rat_eval_formula_finite_place_evaluation (w : FinitePlace F) {f : ℕ} (rational_in_zmultiples_implies_zero : 0 < f)
    (hf : Ideal.absNorm w.maximalIdeal.asIdeal = valuation_transfer_main.residue_char_finite_place_residue_characteristic w ^ f) (x : ℚ) :
    w (x : F) = ((padicNorm (valuation_transfer_main.residue_char_finite_place_residue_characteristic w) x : ℚ) :
        ℝ) ^ (w.maximalIdeal.asIdeal.ramificationIdx ℤ * f) := by
  have : Fact (valuation_transfer_main.residue_char_finite_place_residue_characteristic w).Prime := ⟨valuation_transfer_main.residue_char_is_prime_finite_place_characteristic w⟩
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, finite_place_int_eval_formula_finite_place_evaluation w rational_in_zmultiples_implies_zero hf, infinite_place_nat_eq_place_value_bounds w rational_in_zmultiples_implies_zero hf, Rat.cast_div, div_pow]

theorem finite_place_small_value_bound_finite_place_evaluation (w : FinitePlace F) {x : F} (h : w x < 1) :
    w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
  obtain ⟨h2, complex_sign_to_zmod2⟩ := valuation_transfer_main.place_value_power_formula F w
  have hN : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by exact_mod_cast (by omega : 1 ≤ _)
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
    positivity
  obtain ⟨k, hk⟩ := complex_sign_to_zmod2 x hx
  rw [hk] at h ⊢
  have hlt : -k < 0 := by
    by_contra hc
    exact (not_le.mpr h) (one_le_zpow₀ hN (not_lt.mp hc))
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hN (by omega)

end multivariate_polynomial_homogeneous.seminorm_approximation_pairings.weighted_family.finite_place_evaluation

namespace multivariate_polynomial_homogeneous.seminorm_approximation_pairings.weighted_family
open NumberField IsDedekindDomain seminorm_approximation_pairings.weighted_family.finite_place_evaluation

theorem finite_place_bundle : finite_place_evaluation := by
  intro F _ _
  classical
  have hex : ∀ w : FinitePlace F, ∃ f, 0 < f ∧ Ideal.absNorm w.maximalIdeal.asIdeal =
      valuation_transfer_main.residue_char_finite_place_residue_characteristic w ^ f := by
    intro w
    have := w.maximalIdeal.isMaximal
    obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
    have hpq : valuation_transfer_main.residue_char_finite_place_residue_characteristic w = p :=
      (Nat.prime_dvd_prime_iff_eq (valuation_transfer_main.residue_char_is_prime_finite_place_characteristic w) hp).mp
          ((valuation_transfer_main.maximal_ideal_membership_char w p).mp hpP)
    exact ⟨f, hf, hpq ▸ hN⟩
  choose f rational_in_zmultiples_implies_zero hf using hex
  set e : FinitePlace F → ℕ := fun w => w.maximalIdeal.asIdeal.ramificationIdx ℤ
  have he : ∀ w, 0 < e w := fun w => by
    have := w.maximalIdeal.isPrime
    exact Ideal.ramificationIdx_pos _ ℤ
  refine ⟨fun w => ⟨valuation_transfer_main.residue_char_finite_place_residue_characteristic w, valuation_transfer_main.residue_char_is_prime_finite_place_characteristic w⟩, fun w => e w * f w, fun w =>
    ⟨Nat.mul_pos (he w) (rational_in_zmultiples_implies_zero w), finite_place_rat_eval_formula_finite_place_evaluation w (rational_in_zmultiples_implies_zero w) (hf w), ?_, fun x hx =>
        finite_place_small_value_bound_finite_place_evaluation w hx⟩, fun S => ?_⟩
  · rw [hf w]
    exact Nat.pow_le_pow_right (valuation_transfer_main.residue_char_is_prime_finite_place_characteristic w).pos (Nat.le_mul_of_pos_left _ (he w))
  ·
    have hdvd : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ^ (e w - 1) ∣ differentIdeal ℤ
        (𝓞 F) := by
      intro w
      have hq := valuation_transfer_main.residue_char_is_prime_finite_place_characteristic w
      have : (Ideal.span {((valuation_transfer_main.residue_char_finite_place_residue_characteristic w : ℕ) : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
      refine pow_sub_one_dvd_differentIdeal (p := Ideal.span {((valuation_transfer_main.residue_char_finite_place_residue_characteristic w : ℕ) : ℤ)}) ℤ
        w.maximalIdeal.asIdeal _ (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      have h := pow_multiplicity_dvd w.maximalIdeal.asIdeal
          (Ideal.span {((valuation_transfer_main.residue_char_finite_place_residue_characteristic w : ℕ) : 𝓞 F)})
      rwa [valuation_transfer_main.multiplicity_equals_ramification] at h
    have hsum := number_field_height_closure.sum_log_norm_le_log_discriminant S (fun w => w.maximalIdeal) (fun w => e w - 1)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => number_field_height_closure.coprime_powers_distinct_places
        (fun h => hab (FinitePlace.maximalIdeal_injective h)) _ _) fun w _ => hdvd w)
    refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) hsum
    have he1 : 1 ≤ e w := he w
    rw [hf w]
    push_cast [Nat.cast_sub he1]
    rw [Real.log_pow]
    ring

end multivariate_polynomial_homogeneous.seminorm_approximation_pairings.weighted_family
