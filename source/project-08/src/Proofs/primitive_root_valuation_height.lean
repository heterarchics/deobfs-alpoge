module
public import Proofs.torsion_x_shift_bound

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField Module Polynomial

private lemma root_of_unity_has_unit_absolute_value {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {μ : K}
    {n : ℕ} (hn : n ≠ 0) (h : μ ^ n = 1) : v μ = 1 := by
  have house_pow_le_pow_house : v μ ^ n = 1 := by rw [← v.map_pow, h, v.map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg μ) hn).mp house_pow_le_pow_house

private lemma nonarchimedean_power_difference_bound {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) {μ : K} (hμ : v μ = 1) (k : ℕ) : v (1 - μ ^ k) ≤ v (1 - μ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : 1 - μ ^ (k + 1) = (1 - μ ^ k) + μ ^ k * (1 - μ) := by ring
    rw [hsplit]
    refine (boolean_component_weight _ _).trans (max_le ih ?_)
    rw [v.map_mul, v.map_pow, hμ, one_pow, one_mul]

private lemma primitive_roots_equal_valuation {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) {p : ℕ} (hp0 : p ≠ 0) {ζ μ : K} (hζ : IsPrimitiveRoot ζ p)
    (hμ : IsPrimitiveRoot μ p) : v (1 - μ) = v (1 - ζ) := by
  have : NeZero p := ⟨hp0⟩
  have h1 : v ζ = 1 := root_of_unity_has_unit_absolute_value v hp0 hζ.pow_eq_one
  have h2 : v μ = 1 := root_of_unity_has_unit_absolute_value v hp0 hμ.pow_eq_one
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
  apply le_antisymm
  · rw [← hi]
    exact nonarchimedean_power_difference_bound boolean_component_weight h1 i
  · rw [← hj]
    exact nonarchimedean_power_difference_bound boolean_component_weight h2 j

private lemma prime_valuation_via_primitive_root {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    v (p : K) = v (1 - ζ) ^ (p - 1) := by
  have := Fact.mk hp
  have H_product_rule : (p : K) = ∏ μ ∈ primitiveRoots p K, (1 - μ) := by
    rw [← eval_one_cyclotomic_prime (R := K) (p := p), cyclotomic_eq_prod_X_sub_primitiveRoots hζ,
      eval_prod]
    simp
  rw [H_product_rule, map_prod, Finset.prod_congr rfl fun μ hμ =>
      primitive_roots_equal_valuation boolean_component_weight hp.ne_zero hζ ((mem_primitiveRoots hp.pos).mp hμ),
    Finset.prod_const, hζ.card_primitiveRoots, Nat.totient_prime hp]

private lemma height_one_spectrum_abs_norm_gt_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
  omega

private lemma height_one_spectrum_valuation_bound_valuation_height_bounds_5_3 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {x : F} (hx : x ≠ 0) (h : w.valuation F x < 1) : 1 ≤ local_deficiency w x := by
  have hx0 : w.valuation F x ≠ 0 := by simpa using hx
  have nonvanishing_log_representation := (WithZero.log_lt_log hx0 one_ne_zero).mpr h
  rw [WithZero.log_one] at nonvanishing_log_representation
  simp only [local_deficiency]
  omega

private lemma height_one_spectrum_prime_bound_valuation_height_bounds_5_3 {F : Type} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) : local_deficiency w (p : F) ≤ finrank ℚ F := by
  have complex_sign_to_zmod2 : w.valuation F (p : F) = w.intValuation (p : 𝓞 F) := by
    rw [← w.valuation_of_algebraMap (K := F)]
    simp
  have hx0 : w.valuation F (p : F) ≠ 0 := by simpa using hp.ne_zero
  have hx1 : w.valuation F (p : F) ≤ 1 := complex_sign_to_zmod2 ▸ w.intValuation_le_one _
  have nonvanishing_log_representation := (WithZero.log_le_log hx0 one_ne_zero).mpr hx1
  rw [WithZero.log_one] at nonvanishing_log_representation
  obtain ⟨k, hk⟩ : ∃ k : ℕ, local_deficiency w (p : F) = k :=
    ⟨(local_deficiency w (p : F)).toNat, (Int.toNat_of_nonneg (by simp only [local_deficiency]; omega)).symm⟩
  have hxk : w.valuation F (p : F) = WithZero.exp (-(k : ℤ)) := by
    rw [← hk]
    simp only [local_deficiency, neg_neg, WithZero.exp_log hx0]
  have hdvd : w.asIdeal ^ k ∣ Ideal.span {(p : 𝓞 F)} :=
    (w.intValuation_le_pow_iff_dvd _ k).mp (complex_sign_to_zmod2 ▸ hxk.le)
  have hnorm : Algebra.norm ℤ (p : 𝓞 F) = (p : ℤ) ^ finrank ℚ F := by
    rw [show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
  have hN : Ideal.absNorm w.asIdeal ^ k ∣ p ^ finrank ℚ F := by
    have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_pow, Ideal.absNorm_span_singleton, hnorm, Int.natAbs_pow, Int.natAbs_natCast] at h
  rcases Nat.eq_zero_or_pos k with rfl | h_k_pos
  · rw [hk]
    simp
  have hN1 : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℚ F := (dvd_pow_self _ h_k_pos.ne').trans hN
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).mp hN1
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · have := height_one_spectrum_abs_norm_gt_one w
      rw [hf, pow_zero] at this
      omega
    · exact hf
  rw [hf, ← pow_mul] at hN
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hN
  rw [hk]
  have : k ≤ f * k := Nat.le_mul_of_pos_left k hf1
  exact_mod_cast this.trans hle

theorem bounded_conjugates_implies_height_condition : bounded_implies_height_condition := by
  intro complex_sign_to_zmod2 F _ _ K w v D p ζ hp hK hw group_morphism_eq_of_hom_eq hζ
  obtain ⟨s, c, e, hs, he1, h_all_e_in_k2, hc⟩ := complex_sign_to_zmod2 F K w v D hK group_morphism_eq_of_hom_eq (1 - ζ)
  obtain ⟨hna, -, hF, -, -⟩ := group_morphism_eq_of_hom_eq
  have hζ1 : ζ ≠ 1 := hζ.ne_one hp.one_lt
  have hr0 : 0 < v (1 - ζ) := v.pos (sub_ne_zero.mpr (Ne.symm hζ1))
  have h_near_id_set_eq : {y | ∃ σ, near_identity_galois_element K v σ ∧ σ ζ = y} =
      (fun z => 1 - z) '' (s : Set (AlgebraicClosure F)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, hs]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ (1 - ζ), ⟨σ, hσ, rfl⟩, by simp⟩
    · rintro ⟨z, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, by simp⟩
  have hcard : {y | ∃ σ, near_identity_galois_element K v σ ∧ σ ζ = y}.ncard = s.card := by
    rw [h_near_id_set_eq, Set.ncard_image_of_injective _ sub_right_injective, Set.ncard_coe_finset]
  have integrality_under_hasse_derivative_property : v (∏ y ∈ s, y) = v (1 - ζ) ^ s.card := by
    rw [map_prod, Finset.prod_congr rfl fun y hy => ?_, Finset.prod_const]
    obtain ⟨σ, -, rfl⟩ := (hs y).mp hy
    rw [map_sub, map_one]
    exact primitive_roots_equal_valuation hna hp.ne_zero hζ (hζ.map_of_injective σ.injective)
  have fiber_product_construction : near_identity_galois_element K v 1 :=
    ⟨K.fixingSubgroup.one_mem, fun x _ => by simp⟩
  have hs1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨1 - ζ, (hs _).mpr ⟨1, fiber_product_construction, rfl⟩⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 : v (1 - ζ) ^ (s.card * e) = 0 := by rw [pow_mul, ← integrality_under_hasse_derivative_property, hc, map_zero, map_zero]
    exact (pow_pos hr0 _).ne' h0
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hvp : v (algebraMap F _ (p : F)) = v (1 - ζ) ^ (p - 1) := by
    rw [map_natCast]
    exact prime_valuation_via_primitive_root hna hp hζ
  have hN1 : (1 : ℝ) < Ideal.absNorm w.asIdeal := by exact_mod_cast height_one_spectrum_abs_norm_gt_one w
  have key : (Ideal.absNorm w.asIdeal : ℝ) ^ (-local_deficiency w (p : F) * ((s.card * e : ℕ) : ℤ)) =
      (Ideal.absNorm w.asIdeal : ℝ) ^ (-local_deficiency w c * ((p - 1 : ℕ) : ℤ)) := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← hF _ hp0, ← hF _ hc0, hvp, ← hc, integrality_under_hasse_derivative_property,
      ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  rw [zpow_right_inj₀ (by linarith) hN1.ne'] at key
  push_cast at key
  have imaginary_part_inequality := height_one_spectrum_valuation_bound_valuation_height_bounds_5_3 w hp0 hw
  have han := height_one_spectrum_prime_bound_valuation_height_bounds_5_3 w hp
  have hP : (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by have := hp.two_le; omega
  have h_s1_ne_zero : (1 : ℤ) ≤ (s.card : ℤ) := by exact_mod_cast hs1
  have one_lt_e : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he1
  have e_le_finrank : (e : ℤ) ≤ (finrank F K : ℤ) := by exact_mod_cast h_all_e_in_k2
  have orthogonal_bracket_yields_scalar : (1 : ℤ) ≤ (s.card : ℤ) * e := by nlinarith
  have hb : 1 ≤ local_deficiency w c := by
    by_contra hb
    have corollary_Q : local_deficiency w c ≤ 0 := by omega
    nlinarith
  have h1 : ((p - 1 : ℕ) : ℤ) ≤ local_deficiency w c * ((p - 1 : ℕ) : ℤ) := by nlinarith
  have h2 : local_deficiency w (p : F) * ((s.card : ℤ) * e) ≤ (finrank ℚ F : ℤ) * ((s.card : ℤ) * e) :=
    mul_le_mul_of_nonneg_right han (by positivity)
  have h3 : (s.card : ℤ) * e ≤ (s.card : ℤ) * (finrank F K : ℤ) :=
    mul_le_mul_of_nonneg_left e_le_finrank (by positivity)
  rw [hcard]
  have : ((p - 1 : ℕ) : ℤ) ≤ (finrank F K : ℤ) * (finrank ℚ F : ℤ) * (s.card : ℤ) := by
    nlinarith
  exact_mod_cast this

end valuation_height_bounds_4
