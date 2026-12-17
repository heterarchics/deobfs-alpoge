module
public import Proofs.formal_group_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve

private lemma formal_group_map_ring_hom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : formal_group_curve_eq W P) :
    formal_group_curve_eq (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    h1, map_zero], by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, h2, map_zero], ?_⟩
  have := congrArg (PowerSeries.map f) h3
  simpa [map_add, map_mul, map_pow] using this

private lemma weierstrass_polynomial_map_commutes {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    formal_group_derivative_factor (W.map f) (P.1.map f, P.2.map f) = (formal_group_derivative_factor W P).map f := by
  simp [formal_group_derivative_factor, map_sub, map_mul, map_pow, map_ofNat]

private lemma algHom_map_C_eq_algebraMap {A : Type} [CommRing A] (g : A⟦X⟧ →ₐ[A] A⟦X⟧) (a : A) : g (C a) = C a := by
  have := g.commutes a
  simpa using this

private lemma weierstrass_pair_substitution {A : Type} [CommRing A] {W : WeierstrassCurve A}
    {w₀ t : A⟦X⟧} (hw₀ : formal_group_curve_eq W (X, w₀)) (ht : constantCoeff t = 0) :
    formal_group_curve_eq W (t, w₀.subst t) := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  obtain ⟨-, h2, h3⟩ := hw₀
  refine ⟨ht, ?_, ?_⟩
  · exact constantCoeff_subst_eq_zero ht _ h2
  · have := congrArg (substAlgHom (R := A) hs) h3
    simp only [map_add, map_mul, map_pow, algHom_map_C_eq_algebraMap, substAlgHom_X] at this
    rw [coe_substAlgHom] at this
    exact this

private lemma substitution_identity {A : Type} [CommRing A] (W : WeierstrassCurve A)
    {w₀ t : A⟦X⟧} (ht : constantCoeff t = 0) :
    formal_group_derivative_factor W (t, w₀.subst t) = (formal_group_derivative_factor W (X, w₀)).subst t := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  have hg : ∀ f : A⟦X⟧, f.subst t = substAlgHom (R := A) hs f := fun f => by
    rw [coe_substAlgHom]
  rw [hg, hg]
  simp only [formal_group_derivative_factor, map_sub, map_mul, map_pow, map_one, map_ofNat, algHom_map_C_eq_algebraMap, substAlgHom_X]

private lemma denominator_sum_mod_p {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : ¬ p ∣ (x / p).den)
    (hy : ¬ p ∣ (y / p).den) : ¬ p ∣ ((x + y) / p).den := by
  rw [add_div]
  intro h
  rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _)) with h | h
  exacts [hx h, hy h]

private lemma denominator_int_mul_mod_p {p : ℕ} (z : ℤ) {x : ℚ} (hx : ¬ p ∣ (x / p).den) :
    ¬ p ∣ ((z * x) / p).den := by
  rw [mul_div_assoc]
  intro h
  have := h.trans (Rat.mul_den_dvd _ _)
  simp only [Rat.den_intCast, one_mul] at this
  exact hx this

private lemma denominator_p_pow_div_p {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ¬ p ∣ (((p : ℚ) ^ d / d) / p).den := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hp.one_lt.ne']
  obtain ⟨v, m, hm, hdm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have boolean_component_weight : v < d := by
    calc v < p ^ v := Nat.lt_pow_self hp.one_lt
      _ ≤ d := by rw [hdm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  obtain ⟨e, he⟩ : ∃ e, d = e + v + 1 := ⟨d - 1 - v, by omega⟩
  have key : ((p : ℚ) ^ d / d) / p = (((p ^ e : ℕ) : ℤ) : ℚ) / ((m : ℤ) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h_q_ne_zero_3 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have h_q_in_omega_set : (d : ℚ) = (p : ℚ) ^ v * m := by exact_mod_cast hdm
    rw [h_q_in_omega_set]
    conv_lhs => rw [he]
    push_cast
    field_simp
    ring
  rw [key, ← Rat.divInt_eq_div]
  intro h
  have := (Int.natCast_dvd_natCast.mpr h).trans (Rat.den_dvd _ _)
  exact hm (Int.natCast_dvd_natCast.mp this)

private noncomputable def integral_antiderivative (β : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((coeff (n - 1) β : ℤ) : ℚ) / n

private lemma integral_antiderivative_derivative (β : ℤ⟦X⟧) :
    derivative (integral_antiderivative β) = β.map (Int.castRingHom ℚ) := by
  ext n
  rw [coeff_derivative, coeff_map]
  simp only [integral_antiderivative, coeff_mk, Nat.add_sub_cancel, eq_intCast]
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma integral_antiderivative_zero_constant (β : ℤ⟦X⟧) :
    constantCoeff (integral_antiderivative β) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [integral_antiderivative]

theorem coefficient_divisibility_implication_holds : coefficient_divisibility_implication := by
  intro hU W P φ p hp nonvanishing_log_representation hdvd
  obtain ⟨t, w⟩ := P
  obtain ⟨hP, phi_bound, hφ⟩ := nonvanishing_log_representation
  dsimp only at hφ hdvd
  obtain ⟨w₀, hw₀, -⟩ := hU ℤ W X (by simp)
  set f := Int.castRingHom ℚ with hf
  have ht : constantCoeff t = 0 := hP.1
  have helper_prop_in_P : constantCoeff (t.map f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ht,
      map_zero]
  have hs : HasSubst (t.map f) := HasSubst.of_constantCoeff_zero' helper_prop_in_P
  have bounded_height_bound : formal_group_curve_eq (W.map f) (X, w₀.map f) := by
    simpa using formal_group_map_ring_hom f hw₀
  have hw : w.map f = (w₀.map f).subst (t.map f) :=
    (hU ℚ (W.map f) (t.map f) helper_prop_in_P).unique (formal_group_map_ring_hom f hP) (weierstrass_pair_substitution bounded_height_bound helper_prop_in_P)
  set u₀ := formal_group_derivative_factor W (X, w₀)
  have h_u0_le_u : constantCoeff u₀ = ((1 : ℤˣ) : ℤ) := by
    simp [u₀, formal_group_derivative_factor, hw₀.2.1]
  set β := invOfUnit u₀ 1
  have c_beta_is_unit : u₀ * β = 1 := mul_invOfUnit u₀ 1 h_u0_le_u
  have hunit : formal_group_derivative_factor (W.map f) (t.map f, w.map f) = (u₀.map f).subst (t.map f) := by
    rw [hw, substitution_identity _ helper_prop_in_P]
    congr 1
    simpa using weierstrass_polynomial_map_commutes f W (X, w₀)
  have h_dep_2 : (u₀.map f).subst (t.map f) * (β.map f).subst (t.map f) = 1 := by
    rw [← subst_mul hs, ← map_mul, c_beta_is_unit, map_one]
    have := map_one (substAlgHom (R := ℚ) hs)
    rwa [coe_substAlgHom] at this
  have h_phi_eq_i : φ = (integral_antiderivative β).subst (t.map f) := by
    apply derivative.ext
    · rw [derivative_subst hs, integral_antiderivative_derivative, ← hf]
      rw [hunit] at hφ
      linear_combination (-derivative φ) * h_dep_2 + (β.map f).subst (t.map f) * hφ
    · rw [phi_bound]
      exact (constantCoeff_subst_eq_zero helper_prop_in_P _ (integral_antiderivative_zero_constant β)).symm
  obtain ⟨s, height_one_spectrum_of_maximal⟩ : ∃ s : ℤ⟦X⟧, t = C (p : ℤ) * s :=
    ⟨PowerSeries.mk fun n => coeff n t / p, by
      ext n
      rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hdvd n)]⟩
  intro n
  rw [h_phi_eq_i, coeff_subst' hs]
  apply finsum_induction (fun q : ℚ => ¬ p ∣ (q / p).den)
  · simp [hp.one_lt.ne']
  · intro x y hx hy
    exact denominator_sum_mod_p hp hx hy
  · intro d
    have key : coeff d (integral_antiderivative β) • coeff n (t.map f ^ d) =
        ((coeff (d - 1) β * coeff n (s ^ d) : ℤ) : ℚ) * ((p : ℚ) ^ d / d) := by
      rw [← map_pow, coeff_map, height_one_spectrum_of_maximal, mul_pow, ← map_pow, coeff_C_mul]
      simp only [integral_antiderivative, coeff_mk, smul_eq_mul, hf, map_mul, map_pow, eq_intCast]
      push_cast
      ring
    rw [key]
    exact denominator_int_mul_mod_p _ (denominator_p_pow_div_p hp d)

end valuation_height_bounds_4
