module
public import Proofs.eisenstein_galois_main

public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open IsDedekindDomain NumberField

private theorem nonarch_sum_le_bound {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v)
    {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) ≤ c) :
    v (∑ i ∈ s, g i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (boolean_component_weight _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem nonarch_sum_lt_bound {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v)
    {c : ℝ} (hc : 0 < c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) < c) :
    v (∑ i ∈ s, g i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (boolean_component_weight _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem root_of_unity_has_unit_absolute_value {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    (hN : N ≠ 0) {η : K} (hη : η ^ N = 1) : v η = 1 := by
  have h : v η ^ N = 1 := by rw [← map_pow, hη, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg η) hN).1 h

private theorem one_minus_root_of_unity_abs_value_one {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) {N : ℕ} (hN : v N = 1) {η : K} (hη : η ^ N = 1) (eta_le_one_2 : η ≠ 1) :
    v (1 - η) = 1 := by
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have house_pow_le_pow_house : ∀ i : ℕ, v (η ^ i) = 1 := fun i => by
    rw [map_pow, root_of_unity_has_unit_absolute_value v valuation_bound_submodule_2 hη, one_pow]
  have hle : v (1 - η) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (boolean_component_weight _ _).trans (max_le (by simp) ?_)
    rw [AbsoluteValue.map_neg, ← pow_one η, house_pow_le_pow_house]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have log_height_bound : ∀ i ∈ Finset.range N, v (1 - η ^ i) < 1 := fun i _ => by
    rw [← mul_neg_geom_sum, map_mul]
    have hs : v (∑ k ∈ Finset.range i, η ^ k) ≤ 1 :=
      nonarch_sum_le_bound boolean_component_weight zero_le_one _ _ fun k _ => (house_pow_le_pow_house k).le
    exact (mul_le_of_le_one_right (v.nonneg _) hs).trans_lt hlt
  have hsum : (N : K) = ∑ i ∈ Finset.range N, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq eta_le_one_2, hη, sub_self, zero_div, sub_zero]
    simp
  have := nonarch_sum_lt_bound boolean_component_weight zero_lt_one _ _ log_height_bound
  rw [← hsum, hN] at this
  exact lt_irrefl _ this

private theorem large_set_of_separated_roots_of_unity {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v) {N M : ℕ} (hN : v N = 1) (hMN : M < N) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) :
    ∃ S : Finset K, M < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1 := by
  classical
  have valuation_bound_submodule_2 : N ≠ 0 := by omega
  have bounded_integral_power_and_root : ∀ a ∈ (Finset.range N).image (ζ ^ ·), a ^ N = 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨(Finset.range N).image (ζ ^ ·), ?_, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact hMN
    · intro i hi k hk hik
      exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hik
  · exact (root_of_unity_has_unit_absolute_value v valuation_bound_submodule_2 (bounded_integral_power_and_root a ha)).le
  · have imaginary_part_inequality : v a = 1 := root_of_unity_has_unit_absolute_value v valuation_bound_submodule_2 (bounded_integral_power_and_root a ha)
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at imaginary_part_inequality
    have hdiff : a - b = a * (1 - b / a) := by field_simp
    have hη : (b / a) ^ N = 1 := by rw [div_pow, bounded_integral_power_and_root a ha, bounded_integral_power_and_root b hb, div_one]
    have eta_le_one_2 : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha0).1 h).symm
    rw [hdiff, map_mul, imaginary_part_inequality, one_minus_root_of_unity_abs_value_one boolean_component_weight hN hη eta_le_one_2, one_mul]

theorem height_one_spectrum_consequence_modular_forms_eisenstein_galois_3 : height_one_spectrum_consequence_modular_forms_eisenstein_galois_2 := by
  intro F _ _ φ j w p M _ hp hj
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set h_height_fn : ℂ := (ZMod.stdAddChar (1 : ZMod p) : ℂ) with std_add_char
  set N : ℕ := p ^ (M + 1) with h_n_def
  have valuation_bound_submodule_2 : N ≠ 0 := pow_ne_zero _ hp0
  have h_zeta_pow : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N valuation_bound_submodule_2
  set root_unity : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have h_rank_bound_4 : h_height_fn ^ p = 1 := by
    rw [std_add_char, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  let K₀ : IntermediateField ℚ ℂ := φ.toRatAlgHom.fieldRange
  let E : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ {h_height_fn, root_unity}
  have : FiniteDimensional ℚ K₀ :=
    (AlgEquiv.ofInjectiveField φ.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({h_height_fn, root_unity} : Set ℂ)) := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | rfl
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hp0) (by rw [h_rank_bound_4]; exact isIntegral_one)
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero valuation_bound_submodule_2) (by rw [h_zeta_pow.pow_eq_one]; exact isIntegral_one)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := { }
  have galois_root : ∀ x, φ x ∈ E := fun x =>
    (le_sup_left : K₀ ≤ E) ⟨x, rfl⟩
  have hadj : ∀ z ∈ ({h_height_fn, root_unity} : Set ℂ), z ∈ E := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ {h_height_fn, root_unity} ≤ E) (IntermediateField.subset_adjoin ℚ _ hz)
  let _ : Algebra F E := (φ.codRestrict E galois_root).toAlgebra
  have halg : ∀ x, ((algebraMap F E x : E) : ℂ) = φ x := fun x => rfl
  obtain ⟨P, prime_annihilator_max, h_lies_over_3⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  have h_ideal_neq : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField prime_annihilator_max (RingOfIntegers.not_isField E)
  let W : HeightOneSpectrum (𝓞 E) := ⟨P, prime_annihilator_max.isPrime, h_ideal_neq⟩
  have : W.asIdeal.LiesOver w.asIdeal := h_lies_over_3
  have he : w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver W.asIdeal w.ne_bot
  have hb : (1 : NNReal) < 2 := by norm_num
  let v : AbsoluteValue E ℝ := W.adicAbv hb
  have boolean_component_weight : ∀ x : F, v (algebraMap F E x) =
      (WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (w.valuation F x ^ w.asIdeal.ramificationIdx' W.asIdeal) : ℝ) := by
    intro x
    rw [HeightOneSpectrum.valuation_liesOver E w W x]
    rfl
  have h_component_3 : IsNonarchimedean v := HeightOneSpectrum.isNonarchimedean_adicAbv W hb
  have hvp : v (p : E) = 1 := by
    rw [← map_natCast (algebraMap F E) p, boolean_component_weight, hp, one_pow, map_one, NNReal.coe_one]
  have h_j_bound : 1 < v (algebraMap F E j) := by
    rw [boolean_component_weight]
    have h1 := WithZeroMulInt.toNNReal_strictMono hb (one_lt_pow₀ hj he)
    rw [map_one] at h1
    exact_mod_cast h1
  have h_weight_cond_2 : v (N : E) = 1 := by rw [h_n_def, Nat.cast_pow, map_pow, hvp, one_pow]
  have h_prim_root_3 : IsPrimitiveRoot (⟨root_unity, hadj root_unity (by simp)⟩ : E) N :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) h_zeta_pow Subtype.val_injective
  have hMN : M < N := (Nat.lt_succ_self M).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨S, hS⟩ := large_set_of_separated_roots_of_unity h_component_3 h_weight_cond_2 hMN h_prim_root_3
  refine ⟨E.toSubfield, v, h_component_3, galois_root, hadj h_height_fn (by simp), ?_, ?_, S, hS⟩
  · intro a ha
    have h : a = algebraMap F E j := Subtype.ext (ha.trans (halg j).symm)
    rw [h]
    exact h_j_bound
  · intro a ha
    have h : a = (p : E) := Subtype.ext (by rw [ha]; simp)
    rw [h]
    exact hvp

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
