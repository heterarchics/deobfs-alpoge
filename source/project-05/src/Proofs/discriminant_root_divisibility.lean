module

public import Proofs.valuation_log_sum_conditions

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial

private theorem divisor_of_discr_from_root_and_derivative {g : ℤ[X]} (hg : g.Monic) (total_coeff_degree : 0 < g.natDegree)
    {d k : ℤ} (h₁ : d ∣ g.eval k) (h₂ : d ∣ g.derivative.eval k) : d ∣ g.discr := by
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl
    (natDegree_derivative_le g) (Or.inl total_coeff_degree.ne')
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp total_coeff_degree)
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (eval k) hab
  simp only [eval_add, eval_mul, eval_C] at homogeneous_form_eval_diophantine_approximation_main_2
  have hd : d ∣ resultant g g.derivative g.natDegree (g.natDegree - 1) :=
    homogeneous_form_eval_diophantine_approximation_main_2 ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  rw [hres, hg.leadingCoeff, mul_one] at hd
  exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hd

theorem eval_divisibility_condition_proved : eval_divisibility_condition := by
  intro r f g k y hg total_coeff_degree _ hfr hgf hfg hfy rational_in_zmultiples_implies_zero p hp hpg h_dvd_discr
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_p_dvd_g : ¬ (p : ℤ) ∣ g.derivative.eval k := fun h =>
    h_dvd_discr (divisor_of_discr_from_root_and_derivative hg (by omega) hpg h)
  obtain ⟨φ, h_phi_in_field, h_map_eq_8⟩ :
      ∃ φ ∈ UniqueFactorizationMonoid.factors g, (p : ℤ) ∣ φ.eval k := by
    have h := eval_dvd (x := k) (UniqueFactorizationMonoid.factors_prod hg.ne_zero).symm.dvd
    rw [eval_multiset_prod] at h
    obtain ⟨a, ha, hpa⟩ := hp'.exists_mem_multiset_dvd (hpg.trans h)
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨φ, hφ, hpa⟩
  have h_irreducible_5 := UniqueFactorizationMonoid.irreducible_of_factor φ h_phi_in_field
  obtain ⟨ψ, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors h_phi_in_field
  have product_formula_result : ¬ (p : ℤ) ∣ ψ.eval k := fun h => h_p_dvd_g <| by
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left h_map_eq_8 _)
  have hφψ : IsRelPrime φ ψ :=
    h_irreducible_5.isRelPrime_iff_not_dvd.mpr fun h => product_formula_result (h_map_eq_8.trans (eval_dvd h))
  have h_equiv_eq : f ≠ 0 := by rintro rfl; simp at rational_in_zmultiples_implies_zero
  obtain ⟨u, h, h_phi_nonzero, rfl⟩ := WfDvdMonoid.max_power_factor h_equiv_eq h_irreducible_5
  have h_divides_3 : h ∣ ψ ^ r := by
    rw [mul_pow] at hfg
    exact ((h_irreducible_5.isRelPrime_iff_not_dvd.mpr h_phi_nonzero).symm.pow_right).dvd_of_dvd_mul_left
      ((dvd_mul_left h _).trans hfg)
  have h_psi_inclusion_2 : ψ ∣ h := (hφψ.symm.pow_right (n := u)).dvd_of_dvd_mul_left
    ((dvd_mul_left ψ φ).trans hgf)
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; simp at rational_in_zmultiples_implies_zero
  have phi_bound : φ ≠ 0 := h_irreducible_5.ne_zero
  have psi_zero_eq : ψ ≠ 0 := by rintro rfl; simp at total_coeff_degree
  have h_nat_degree_pos : 0 < φ.natDegree := by
    by_contra! h0
    have hlc := hg.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff, Nat.le_zero.mp h0] at hlc
    exact h_irreducible_5.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), isUnit_C]
      exact .of_mul_eq_one _ hlc)
  have hu : 1 ≤ u := by
    by_contra! hu0
    obtain rfl : u = 0 := by omega
    exact h_phi_nonzero (by simpa using (dvd_mul_right φ ψ).trans hgf)
  have h_psi_bound_2 := natDegree_le_of_dvd h_psi_inclusion_2 height_bound_with_discriminant_height_and_lattice_definitions
  rw [natDegree_mul phi_bound psi_zero_eq] at total_coeff_degree
  rw [natDegree_mul (pow_ne_zero _ phi_bound) height_bound_with_discriminant_height_and_lattice_definitions, natDegree_pow] at hfr
  have nonvanishing_on_closed_ball : u < r := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_mul]
  refine dvd_mul_of_dvd_left ?_ _
  by_contra hp2
  rw [eval_mul, eval_pow] at rational_in_zmultiples_implies_zero hfy
  have h_phi_trans : φ.eval k ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : u ≠ 0)] at rational_in_zmultiples_implies_zero
  have hhk : h.eval k ≠ 0 := right_ne_zero_of_mul rational_in_zmultiples_implies_zero
  have hy : y ≠ 0 := ne_zero_pow (by omega) (hfy ▸ rational_in_zmultiples_implies_zero)
  have boolean_component_weight : padicValInt p (φ.eval k) = 1 := by
    have h1 := (padicValInt_dvd_iff 1 _).mp (by simpa using h_map_eq_8)
    have h2 := mt (padicValInt_dvd_iff 2 _).mpr hp2
    omega
  have h_tensor_table_evaluate : padicValInt p (h.eval k) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hd => product_formula_result (hp'.dvd_of_dvd_pow (hd.trans (by
      simpa using eval_dvd (x := k) h_divides_3)))
  have house_pow_le_pow_house (a : ℤ) (n : ℕ) : padicValInt p (a ^ n) = n * padicValInt p a := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  have complex_sign_to_zmod2 := congrArg (padicValInt p) hfy
  rw [padicValInt.mul (pow_ne_zero _ h_phi_trans) hhk, house_pow_le_pow_house, house_pow_le_pow_house, boolean_component_weight, h_tensor_table_evaluate] at complex_sign_to_zmod2
  obtain h0 | h0 := (padicValInt p y).eq_zero_or_pos
  · rw [h0, mul_zero] at complex_sign_to_zmod2
    omega
  · nlinarith

end valuation_height_bounds_4
