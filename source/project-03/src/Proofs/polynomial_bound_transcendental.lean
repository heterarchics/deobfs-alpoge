module
public import Proofs.valuation_unit_ball_subalgebra
public import Proofs.transition_function_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] {z t : L}

theorem polynomial_bound_via_exponential (hz : dual_separation_condition k z) {P : place_type_measure_minkowski_constructions k L} {f : L} (hf : P.1 f ≤ 1) :
    P.1 (dual_derivation k z f) ≤ WithZero.exp (finsupp_valuation k z P) := by
  rw [tangent_vector_chain_rule hz (underlying_element_is_tangent_vector P) f, map_mul, transition_function_exp_formula hz P]
  exact mul_le_of_le_one_right' (residue_valuation_le_one P hf)

private theorem exp_derivation_factorization (hz : dual_separation_condition k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ bounded_element_submodule (finsupp_valuation k z)) {P : place_type_measure_minkowski_constructions k L} (hP : P.1 t ≤ 1) :
    ∃ a ∈ bounded_lift_subalgebra k t, P.1 a = 1 ∧ ∃ c ∈ bounded_lift_subalgebra k t, ∃ b ∈ bounded_lift_subalgebra k t,
      a * h = c * dual_derivation k z b := by
  classical
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨1, one_mem _, map_one _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  obtain ⟨m₀, hm₀⟩ := approximation_with_prescribed_valuation ht hP
  obtain ⟨b, hbL, -, hb1, -⟩ := hm₀ m₀ le_rfl ∅
  have bound_le_t : b ∈ bounded_lift_subalgebra k t := ((rr_space_membership_characterization t0 m₀).1 hbL).1
  obtain ⟨h_valuation_5, -⟩ := transition_function_nonzero_valuation hz hb1
  have hdb := (transition_function_nonzero_valuation hz hb1).2
  obtain ⟨w, linear_map_diff⟩ : ∃ w, w * dual_derivation k z b = h := ⟨_, div_mul_cancel₀ h h_valuation_5⟩
  have kronecker_delta_index : w ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← linear_map_diff, zero_mul])
  have hwP : 0 ≤ P.valuation_log_val w := by
    have h1 := (mem_bounded_iff_valuation_lower_bound h0).1 hh P
    rw [← linear_map_diff, P.valuation_mul_brunn_minkowski_lattice kronecker_delta_index h_valuation_5, hdb] at h1
    omega
  have hH : 0 < ((monomial_weight k t)⁻).degree := transcendental_valuation_degree_positive ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (genus_2 k L : ℤ) + ((monomial_weight k w)⁻).degree ≤ m :=
    ⟨2 * genus_2 k L + ((monomial_weight k w)⁻).degree.toNat, by
      have := Int.self_le_toNat ((monomial_weight k w)⁻).degree
      push_cast
      linarith⟩
  have total_coeff_degree : 2 * (genus_2 k L : ℤ) ≤ (m • (monomial_weight k t)⁻ - (monomial_weight k w)⁻).degree := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have h1 : (m : ℤ) * 1 ≤ m * ((monomial_weight k t)⁻).degree :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg m)
    linarith
  obtain ⟨a, h_a_le_l, a0, h_in_annihilator⟩ := existence_bounded_function_valuation total_coeff_degree {P}
  have h_mem_singleton := h_in_annihilator P (Finset.mem_singleton_self P)
  have h_conjugation : (monomial_weight k w)⁻ P = 0 := by rw [inverse_valuation_formula, max_eq_right (by omega)]
  rw [Finsupp.sub_apply, Finsupp.smul_apply, inverse_valuation_zero_iff.2 hP, h_conjugation, smul_zero,
    sub_zero, neg_zero] at h_mem_singleton
  have h_mem_product : a ∈ bounded_element_submodule (m • (monomial_weight k t)⁻) := valuation_set_monotone_valuation_derivation_degree (sub_le_self _ (negPart_nonneg _)) h_a_le_l
  have h_in_commutator_prod : a * w ∈ bounded_element_submodule (m • (monomial_weight k t)⁻) := by
    refine (mem_bounded_iff_valuation_lower_bound (mul_ne_zero a0 kronecker_delta_index)).2 fun Q => ?_
    have h1 := (mem_bounded_iff_valuation_lower_bound a0).1 h_a_le_l Q
    rw [Finsupp.sub_apply, inverse_valuation_formula] at h1
    rw [Q.valuation_mul_brunn_minkowski_lattice a0 kronecker_delta_index]
    have h2 := le_max_left (-Q.valuation_log_val w) 0
    omega
  refine ⟨a, ((rr_space_membership_characterization t0 m).1 h_mem_product).1, by rw [P.v_as_polynomial_in_V a0, h_mem_singleton, neg_zero,
    WithZero.exp_zero], a * w, ((rr_space_membership_characterization t0 m).1 h_in_commutator_prod).1, b, bound_le_t, ?_⟩
  rw [mul_assoc, linear_map_diff]
theorem ideal_element_finite_sum (hz : dual_separation_condition k z) (ht : Transcendental k t) {h : L}
    (hh : h ∈ bounded_element_submodule (finsupp_valuation k z)) : ∃ (n : ℕ) (a b : Fin n → L), (∀ i, a i ∈ bounded_lift_subalgebra k t) ∧
      (∀ i, b i ∈ bounded_lift_subalgebra k t) ∧ h = ∑ i, a i * dual_derivation k z (b i) := by
  classical
  let A := bounded_lift_subalgebra k t
  let N : Submodule A L := Submodule.span A (dual_derivation k z '' (A : Set L))
  let I : Ideal A := N.comap (LinearMap.toSpanSingleton A L h)
  have key (P : place_type_measure_minkowski_constructions k L) (hP : P.1 t ≤ 1) : ∃ a ∈ I, P.1 (a : L) = 1 := by
    obtain ⟨a, ha, imaginary_part_inequality, c, hc, b, hb, e⟩ := exp_derivation_factorization hz ht hh hP
    refine ⟨⟨a, ha⟩, ?_, imaginary_part_inequality⟩
    change (⟨a, ha⟩ : A) • h ∈ N
    have e' : (⟨a, ha⟩ : A) • h = (⟨c, hc⟩ : A) • dual_derivation k z b := e
    rw [e']
    exact N.smul_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  have htA : t ∈ A := fun _ hP => hP
  have hI : I = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨P₀, hP₀⟩ := exists_place_over_prime ht (0 : k)
    obtain ⟨a₀, ha₀, key_result⟩ := key P₀ (by simpa using hP₀.le)
    have hbot : I ≠ ⊥ := fun e => by
      rw [e, Submodule.mem_bot] at ha₀
      rw [ha₀] at key_result
      simp at key_result
    obtain ⟨P, shift_span_pair_third, local_hyp⟩ := ideal_gives_place A I hbot kernel_nonzero
    obtain ⟨a, ha, imaginary_part_inequality⟩ := key P (shift_span_pair_third t htA)
    exact (local_hyp a ha).ne imaginary_part_inequality
  have h1 : h ∈ N := by
    have h2 : (1 : A) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h2
  obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 h1
  choose b hb hbg using fun i => (g i).2
  refine ⟨n, fun i => f i, b, fun i => (f i).2, hb, ?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbg i]
  rfl

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
