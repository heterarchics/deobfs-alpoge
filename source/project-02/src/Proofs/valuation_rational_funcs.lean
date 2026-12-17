import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open Polynomial

variable {k : Type} [Field k]

private theorem algebra_map_X_sub_C_eq_X_sub_algebra_map (a : k) :
    algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - algebraMap k (RatFunc k) a := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

private theorem algebra_map_polynomial_ne_zero {p : k[X]} (hp : p ≠ 0) : algebraMap k[X] (RatFunc k) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp

private theorem X_sub_algebra_map_ne_zero (a : k) : RatFunc.X - algebraMap k (RatFunc k) a ≠ 0 := by
  rw [← algebra_map_X_sub_C_eq_X_sub_algebra_map]
  exact algebra_map_polynomial_ne_zero (X_sub_C_ne_zero a)

private theorem valuation_vanishes_on_scalar_shift (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {F : Type} [Field F]
    [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F) {c : k} (hc : c ≠ 0) {v : F} (frame_derivative_formula : P.upper_tail_sup 1 v) :
    P.to_fin_conversion (algebraMap k F c + v) = 0 := by
  have h0 : P.upper_tail_sup 0 (algebraMap k F c + v) :=
    hA k F P 0 _ _ (P.zero_algebraMap hC c) (P.val_mono_valuation_algebraic_properties_3 (by norm_num) frame_derivative_formula)
  have kernel_nonzero : algebraMap k F c + v ≠ 0 := by
    intro h
    have h_s_c_ne_zero : algebraMap k F c = -v := eq_neg_of_add_eq_zero_left h
    apply hc
    apply P.valuation_algebra_map_one_iff_zero hC
    rw [h_s_c_ne_zero]
    exact P.val_neg_valuation_algebraic_properties_3 hM frame_derivative_formula
  rcases h0 with h | h
  · exact absurd h kernel_nonzero
  by_contra h1
  have independent_on_Z : P.upper_tail_sup 1 (algebraMap k F c + v) := Or.inr (by omega)
  have hsub := P.val_sub_valuation_algebraic_properties_3 hM hA independent_on_Z frame_derivative_formula
  rw [add_sub_cancel_right] at hsub
  exact hc (P.valuation_algebra_map_one_iff_zero hC hsub)

private theorem valuation_ring_has_unit_valuation_one (hD : discrete_valuation_rings) {F : Type} [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (P : valuation_subring_data_reduced_basis_valuation k F) : ∃ z : F, P.to_fin_conversion z = 1 := by
  have := hD k F P
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.R
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨(ϖ : F), ?_⟩
  have hmem : (ϖ : F) ∈ P.R := ϖ.2
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  simp only [hmem, ↓reduceIte]
  unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  have hS : {n : ℕ | ∃ h : (ϖ : F) ∈ P.R, (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}
      ⊆ {n | n ≤ 1} := by
    rintro n ⟨_, hn⟩
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have h2 : ϖ ∈ (IsLocalRing.maximalIdeal P.R) ^ 2 := Ideal.pow_le_pow_right hlt hn
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    obtain ⟨r, hr⟩ := h2
    have house_one_le_one_house_function_and_theta_polynomials : ϖ * (ϖ * r) = ϖ * 1 := by rw [mul_one, ← mul_assoc, ← pow_two]; exact hr.symm
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hϖ.ne_zero house_one_le_one_house_function_and_theta_polynomials))
  have h1 : 1 ∈ {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
    ⟨hmem, by rw [pow_one, hmax]; exact Ideal.mem_span_singleton_self ϖ⟩
  have hsup : sSup {n : ℕ | ∃ h : (ϖ : F) ∈ P.R,
      (⟨ϖ, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = 1 :=
    le_antisymm (csSup_le ⟨1, h1⟩ fun n hn => hS hn) (le_csSup ⟨1, fun n hn => hS hn⟩ h1)
  rw [hsup]
  rfl

section Rat

variable [alg_closed_char_zero_with_transcendental_ext k (RatFunc k)]

private theorem valuation_of_product_X_sub_C (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)) (s : Multiset k) :
    P.to_fin_conversion (algebraMap k[X] (RatFunc k) ((s.map fun a => X - C a).prod)) =
      (s.map fun a => P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [P.height_one_valuation_one hM]
  | cons a s ih =>
    have hs : (s.map fun a => X - C a).prod ≠ 0 :=
      Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
      hM k _ P _ _ (algebra_map_polynomial_ne_zero (X_sub_C_ne_zero a)) (algebra_map_polynomial_ne_zero hs),
      algebra_map_X_sub_C_eq_X_sub_algebra_map, ih, Multiset.map_cons, Multiset.sum_cons]

private theorem valuation_of_quotient_reduced_basis_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)) {f : RatFunc k}
    (hf : f ≠ 0) : P.to_fin_conversion f = P.to_fin_conversion (algebraMap k[X] (RatFunc k) f.num) -
      P.to_fin_conversion (algebraMap k[X] (RatFunc k) f.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  exact P.valuation_div_subtracts hM (algebra_map_polynomial_ne_zero (RatFunc.num_ne_zero hf))
    (algebra_map_polynomial_ne_zero (RatFunc.denom_ne_zero f))

variable [IsAlgClosed k]

private theorem valuation_of_polynomial_via_roots (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)) {p : k[X]}
    (hp : p ≠ 0) : P.to_fin_conversion (algebraMap k[X] (RatFunc k) p) =
      (p.roots.map fun a => P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a)).sum := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  have hs : (p.roots.map fun a => X - C a).prod ≠ 0 :=
    Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  rw [map_mul, hM k _ P _ _ (algebra_map_polynomial_ne_zero (C_ne_zero.mpr hl)) (algebra_map_polynomial_ne_zero hs),
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hC k _ P _ hl, zero_add,
    valuation_of_product_X_sub_C hM P]

private theorem divisibility_of_valuation_via_linear_factors (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)) (d : ℤ)
    (hd : ∀ a : k, d ∣ P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a)) {f : RatFunc k}
    (hf : f ≠ 0) : d ∣ P.to_fin_conversion f := by
  have hsum : ∀ s : Multiset k,
      d ∣ (s.map fun a => P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a)).sum := fun s =>
    Multiset.dvd_sum fun x hx => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hd a
  rw [valuation_of_quotient_reduced_basis_valuation hM P hf, valuation_of_polynomial_via_roots hM hC P (RatFunc.num_ne_zero hf),
    valuation_of_polynomial_via_roots hM hC P (RatFunc.denom_ne_zero f)]
  exact dvd_sub (hsum _) (hsum _)

private theorem valuation_determines_rational_function (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation)
    (P Q : valuation_subring_data_reduced_basis_valuation k (RatFunc k))
    (h : ∀ a : k, P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) =
      Q.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a)) : P = Q := by
  have add_order_eq_n : ∀ f : RatFunc k, f ≠ 0 → P.to_fin_conversion f = Q.to_fin_conversion f := by
    intro f hf
    rw [valuation_of_quotient_reduced_basis_valuation hM P hf, valuation_of_quotient_reduced_basis_valuation hM Q hf,
      valuation_of_polynomial_via_roots hM hC P (RatFunc.num_ne_zero hf),
      valuation_of_polynomial_via_roots hM hC P (RatFunc.denom_ne_zero f),
      valuation_of_polynomial_via_roots hM hC Q (RatFunc.num_ne_zero hf),
      valuation_of_polynomial_via_roots hM hC Q (RatFunc.denom_ne_zero f)]
    simp only [h]
  apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
  ext f
  rw [hR k _ P, hR k _ Q]
  by_cases hf : f = 0
  · exact ⟨fun _ => Or.inl hf, fun _ => Or.inl hf⟩
  rw [P.iff_le_valuation hf, Q.iff_le_valuation hf, add_order_eq_n f hf]

private theorem valuation_classification (hD : discrete_valuation_rings) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hR : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)) :
    (∃ a : k, ∀ b : k, P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0) ∨
      ∀ b : k, P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  obtain ⟨z, hz⟩ := valuation_ring_has_unit_valuation_one hD P
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    rw [P.valuation_alt_zero_maps_to_zero] at hz
    exact absurd hz (by norm_num)
  by_cases hX : P.upper_tail_sup 0 (RatFunc.X : RatFunc k)
  · left
    have hnn : ∀ b : k, 0 ≤ P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) b) := fun b => by
      rcases P.val_sub_valuation_algebraic_properties_3 hM hA hX (P.zero_algebraMap hC b) with h | h
      · exact absurd h (X_sub_algebra_map_ne_zero b)
      · exact h
    have hex : ∃ a : k, P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply P.ne_top
      rw [eq_top_iff]
      intro f _
      rw [hR k _ P]
      by_cases hf : f = 0
      · exact Or.inl hf
      have h0 := divisibility_of_valuation_via_linear_factors hM hC P 0 (fun a => by rw [cubic_diophantine_bound_for_helper_fn a]) hf
      rw [zero_dvd_iff] at h0
      exact Or.inr h0.ge
    obtain ⟨a, ha⟩ := hex
    have hpos : 1 ≤ P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) := by
      have := hnn a
      omega
    have term_lpgmrt : ∀ b : k, b ≠ a → P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) b) = 0 := by
      intro b hb
      have heq : RatFunc.X - algebraMap k (RatFunc k) b =
          algebraMap k (RatFunc k) (a - b) + (RatFunc.X - algebraMap k (RatFunc k) a) := by
        rw [map_sub]
        ring
      rw [heq]
      exact valuation_vanishes_on_scalar_shift hM hA hC P (sub_ne_zero.mpr (Ne.symm hb)) (Or.inr hpos)
    have hdvd : P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) ∣ P.to_fin_conversion z := by
      refine divisibility_of_valuation_via_linear_factors hM hC P _ (fun b => ?_) norm_nonneg_z
      by_cases hb : b = a
      · rw [hb]
      · rw [term_lpgmrt b hb]
        exact dvd_zero _
    rw [hz] at hdvd
    have h1 : P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) = 1 :=
      le_antisymm (Int.le_of_dvd one_pos hdvd) hpos
    refine ⟨a, fun b => ?_⟩
    split_ifs with hb
    · rw [hb, h1]
    · exact term_lpgmrt b hb
  · right
    have h_log_height_nonneg_4 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    have hneg : P.to_fin_conversion (RatFunc.X : RatFunc k) < 0 := by
      rw [P.iff_le_valuation h_log_height_nonneg_4] at hX
      omega
    have cubic_diophantine_bound_for_helper_fn : ∀ b : k, P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) b) =
        P.to_fin_conversion (RatFunc.X : RatFunc k) := by
      intro b
      have hinv : P.upper_tail_sup 1 (algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        have hi : P.upper_tail_sup 1 (RatFunc.X⁻¹ : RatFunc k) :=
          Or.inr (by rw [P.valuation_inv_negates hM h_log_height_nonneg_4]; omega)
        simpa using P.field_valuation_mul hM (P.zero_algebraMap hC (-b)) hi
      have heq : RatFunc.X - algebraMap k (RatFunc k) b = RatFunc.X *
          (algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹) := by
        rw [map_one, map_neg]
        field_simp
        ring
      have kernel_nonzero : algebraMap k (RatFunc k) 1 + algebraMap k (RatFunc k) (-b) * RatFunc.X⁻¹ ≠ 0 := by
        intro h
        rw [h, mul_zero] at heq
        exact X_sub_algebra_map_ne_zero b heq
      rw [heq, hM k _ P _ _ h_log_height_nonneg_4 kernel_nonzero, valuation_vanishes_on_scalar_shift hM hA hC P one_ne_zero hinv, add_zero]
    have hdvd : P.to_fin_conversion (RatFunc.X : RatFunc k) ∣ P.to_fin_conversion z :=
      divisibility_of_valuation_via_linear_factors hM hC P _ (fun b => by rw [cubic_diophantine_bound_for_helper_fn b]) norm_nonneg_z
    rw [hz] at hdvd
    have hle : -P.to_fin_conversion (RatFunc.X : RatFunc k) ≤ 1 := Int.le_of_dvd one_pos (neg_dvd.mpr hdvd)
    intro b
    rw [cubic_diophantine_bound_for_helper_fn b]
    omega

end Rat

private noncomputable def height_one_spectrum_of_linear_ideal (a : k) : IsDedekindDomain.HeightOneSpectrum k[X] where
  asIdeal := Ideal.span {X - C a}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero a

private theorem valuation_of_constant_bounded_by_one (a c : k) :
    (height_one_spectrum_of_linear_ideal a).valuation (RatFunc k) (algebraMap k (RatFunc k) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _

private theorem finite_val_at_linear_factor (a : k) :
    (height_one_spectrum_of_linear_ideal a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a) < 1 := by
  rw [← algebra_map_X_sub_C_eq_X_sub_algebra_map, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem inverse_linear_factor_not_in_subring (a : k) :
    ¬ (height_one_spectrum_of_linear_ideal a).valuation (RatFunc k) (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ≤ 1 := by
  rw [not_le, Valuation.one_lt_val_iff _ (inv_ne_zero (X_sub_algebra_map_ne_zero a)), inv_inv]
  exact finite_val_at_linear_factor a

private noncomputable def finite_place_at_a (a : k) : valuation_subring_data_reduced_basis_valuation k (RatFunc k) where
  R := ((height_one_spectrum_of_linear_ideal a).valuation (RatFunc k)).valuationSubring
  h_algebra_map_mem_3 c := valuation_of_constant_bounded_by_one a c
  ne_top h := inverse_linear_factor_not_in_subring a (by
    have hm : (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ ∈
        ((height_one_spectrum_of_linear_ideal a).valuation (RatFunc k)).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    exact hm)

private noncomputable def infinite_place : valuation_subring_data_reduced_basis_valuation k (RatFunc k) where
  R := (RatFunc.inftyValuation k).valuationSubring
  h_algebra_map_mem_3 c := by
    show RatFunc.inftyValuation k (algebraMap k (RatFunc k) c) ≤ 1
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C k hc]
  ne_top h := by
    have hm : (RatFunc.X : RatFunc k) ∈ (RatFunc.inftyValuation k).valuationSubring := by
      rw [h]
      exact ValuationSubring.mem_top _
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega

section h_section_25

variable [alg_closed_char_zero_with_transcendental_ext k (RatFunc k)] [IsAlgClosed k]

private theorem valuation_linear_factor_dichotomy (hD : discrete_valuation_rings) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hR : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)) {a : k}
    (ha : P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) = 1) (b : k) :
    P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) b) = if b = a then 1 else 0 := by
  rcases valuation_classification hD hM hA hC hR P with ⟨a', h⟩ | h
  · have h_idempotent_6 : a = a' := by
      by_contra kernel_nonzero
      rw [h a] at ha
      simp [kernel_nonzero] at ha
    subst h_idempotent_6
    exact h b
  · rw [h a] at ha
    exact absurd ha (by norm_num)

private theorem valuation_linear_factor_at_infinite_place (hD : discrete_valuation_rings) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hR : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k (RatFunc k)) (hX : P.to_fin_conversion (RatFunc.X : RatFunc k) = -1) (b : k) :
    P.to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) b) = -1 := by
  rcases valuation_classification hD hM hA hC hR P with ⟨a', h⟩ | h
  · have h0 := h 0
    rw [map_zero, sub_zero, hX] at h0
    have hnn : (0 : ℤ) ≤ if (0 : k) = a' then 1 else 0 := by split_ifs <;> norm_num
    omega
  · exact h b

private theorem finite_place_val_at_a_is_one (hD : discrete_valuation_rings) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hR : valuation_ring_characterization_reduced_basis_valuation) (a : k) :
    (finite_place_at_a a).to_fin_conversion (RatFunc.X - algebraMap k (RatFunc k) a) = 1 := by
  have hmem : (finite_place_at_a a).upper_tail_sup 0 (RatFunc.X - algebraMap k (RatFunc k) a) :=
    (hR k _ (finite_place_at_a a) _).mp (finite_val_at_linear_factor a).le
  have hinv : ¬ (finite_place_at_a a).upper_tail_sup 0 (RatFunc.X - algebraMap k (RatFunc k) a)⁻¹ := fun h =>
    inverse_linear_factor_not_in_subring a ((hR k _ (finite_place_at_a a) _).mpr h)
  have kernel_nonzero := X_sub_algebra_map_ne_zero a
  rw [(finite_place_at_a a).iff_le_valuation kernel_nonzero] at hmem
  rw [(finite_place_at_a a).iff_le_valuation (inv_ne_zero kernel_nonzero), (finite_place_at_a a).valuation_inv_negates hM kernel_nonzero] at hinv
  rcases valuation_classification hD hM hA hC hR (finite_place_at_a a) with ⟨a', h⟩ | h
  · rw [h a] at hinv ⊢
    split_ifs at hinv ⊢ <;> omega
  · rw [h a] at hmem
    omega

private theorem infinite_place_val_at_X_is_neg_one (hD : discrete_valuation_rings) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hR : valuation_ring_characterization_reduced_basis_valuation) : (infinite_place (k := k)).to_fin_conversion RatFunc.X = -1 := by
  have hX : ¬ (infinite_place (k := k)).upper_tail_sup 0 RatFunc.X := fun h => by
    have hm := (hR k _ infinite_place _).mpr h
    change RatFunc.inftyValuation k RatFunc.X ≤ 1 at hm
    rw [RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
    omega
  rcases valuation_classification hD hM hA hC hR (infinite_place (k := k)) with ⟨a', h⟩ | h
  · refine absurd (Or.inr ?_) hX
    have h0 := h 0
    rw [map_zero, sub_zero] at h0
    rw [h0]
    split_ifs <;> norm_num
  · have h0 := h 0
    rwa [map_zero, sub_zero] at h0

end h_section_25

theorem main_result_prop_c : prop_c_implication_chain_reduced_basis_valuation := by
  intro hX hD hM hA hC hR k _ _ _
  have := hX k
  refine ⟨fun P => ?_, fun a => ?_, ?_⟩
  · rcases valuation_classification hD hM hA hC hR P with ⟨a, ha⟩ | h
    · exact Or.inl ⟨a, by rw [ha a]; simp⟩
    · right
      have h0 := h 0
      rwa [map_zero, sub_zero] at h0
  · refine ⟨finite_place_at_a a, finite_place_val_at_a_is_one hD hM hA hC hR a, fun Q hQ => ?_⟩
    apply valuation_determines_rational_function hM hC hR
    intro b
    rw [valuation_linear_factor_dichotomy hD hM hA hC hR Q hQ b,
      valuation_linear_factor_dichotomy hD hM hA hC hR (finite_place_at_a a) (finite_place_val_at_a_is_one hD hM hA hC hR a) b]
  · refine ⟨infinite_place, infinite_place_val_at_X_is_neg_one hD hM hA hC hR, fun Q hQ => ?_⟩
    apply valuation_determines_rational_function hM hC hR
    intro b
    rw [valuation_linear_factor_at_infinite_place hD hM hA hC hR Q hQ b,
      valuation_linear_factor_at_infinite_place hD hM hA hC hR infinite_place (infinite_place_val_at_X_is_neg_one hD hM hA hC hR) b]

end bounded_height_framework.reduced_basis_valuation
