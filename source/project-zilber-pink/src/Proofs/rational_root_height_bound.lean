import Proofs.bounded_complex_properties
import Proofs.tower_bound_growth

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.K.bounded_integral_element_bounds
open Polynomial Module IntermediateField

theorem rational_root_bound {R : ℕ} {a b : ℤ} {q : ℚ} (bad_reduction_condition : 1 ≤ R) (a0 : a ≠ 0) (ha : |a| ≤ R) (hb : |b| ≤ R) (e : a * q = b) : vanishing_ideal_cone_geometry R q := by
  refine ⟨C a * X + C (-b), fun z => a0 ((leadingCoeff_linear a0).symm.trans (leadingCoeff_eq_zero.2 z)), natDegree_linear_le.trans bad_reduction_condition,
    fun i => ?_, by simp [e]⟩
  rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  split_ifs with h h'
  · omega
  · simpa using ha
  · simpa using hb
  · simp

theorem root_set_finite_in_char_zero (R : ℕ) : {z : ℂ | vanishing_ideal_cone_geometry R z}.Finite :=
  (finsupp_of_tuple R).elim fun s h => s.finite_toSet.subset fun z m => m.elim fun P k => h.2 P z k.1 k.2.1 k.2.2.1 k.2.2.2

theorem index_type_constructor (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) {R : ℕ} (tower_one_lower_bound : 4 ≤ R) (s : Finset ℂ) (hS : ∀ z ∈ s, vanishing_ideal_cone_geometry R z) : OpSubgroupStructure R 5 s.card ∧
    OpSubgroupStructure R 6 (finrank ℚ (adjoin ℚ (s : Set ℂ))) ∧ ∃ (_ : NumberField (adjoin ℚ (s : Set ℂ))) (ζ : adjoin ℚ (s : Set ℂ)) (M : ℕ) (Δ : ℤ),
      OpSubgroupStructure R 143 M ∧ IsIntegral ℤ ζ ∧ ℚ⟮ζ⟯ = ⊤ ∧ (minpoly ℤ ζ).natDegree ≤ finrank ℚ (adjoin ℚ (s : Set ℂ)) ∧
      (∀ j, |(minpoly ℤ ζ).coeff j| ≤ M * M) ∧ Δ ≠ 0 ∧ |Δ| ≤ M ∧ |NumberField.discr (adjoin ℚ (s : Set ℂ))| ≤ M ∧ ∀ z ∈ s, ∃ q : ℚ[X],
        q.degree < finrank ℚ (adjoin ℚ (s : Set ℂ)) ∧ aeval (ζ : ℂ) q = R.factorial * z ∧ ∀ m, ∃ n : ℤ, |n| ≤ M ∧ Δ * q.coeff m = n := by
  obtain ⟨s₀, c₀, h₀⟩ := finsupp_of_tuple R
  have sub : s ⊆ s₀ := fun z m => (hS z m).elim fun P k => h₀ P z k.1 k.2.1 k.2.2.1 k.2.2.2
  have int_seq_to_bounded_denom : ∀ z ∈ s, IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ R := fun z m => by
    obtain ⟨P, a, b, -, c⟩ := hS z m
    have a := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
    rw [← aeval_map_algebraMap ℚ] at c
    exact ⟨IsAlgebraic.isIntegral ⟨_, a, c⟩, (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ z a c)).trans (natDegree_map_le.trans b)⟩
  have r : OpSubgroupStructure R 0 R := ⟨by omega, le_rfl⟩
  have o : OpSubgroupStructure R 0 1 := r.of_exists_and_bound (by omega)
  have n := ((((r.add r).add o).pow (r.add o)).mul r).of_exists_and_bound ((Finset.card_le_card sub).trans c₀)
  have d := (r.pow n).of_exists_and_bound (rank_in_subset R s int_seq_to_bounded_denom)
  have : FiniteDimensional ℚ (adjoin ℚ (s : Set ℂ)) := finiteDimensional_adjoin fun z m => (int_seq_to_bounded_denom z m).1
  have : NumberField (adjoin ℚ (s : Set ℂ)) := {}
  have f_i_nonzero : (R.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  let x : s → adjoin ℚ (s : Set ℂ) := fun z => ⟨z, subset_adjoin _ _ z.2⟩
  let ι := (adjoin ℚ (s : Set ℂ)).val
  obtain ⟨ζ, M, Δ, m, gamma_in_level3_implies, top, m1, double_poly_map, zero_pos_def, D1, D2, co⟩ := pair_action_identity (h := R.factorial * (R + 1)) (k := 6)
    (fun j => R.factorial * x (s.equivFin.symm j))
    (fun j => (isIntegral_algHom_iff (ι.restrictScalars ℤ) Subtype.val_injective).1 (bounded_complex_number_property_holds_root_norm_and_integrality R _ (hS _ (s.equivFin.symm j).2)).2.2.2.2.1)
    (fun φ ψ h => adjoin_algHom_ext ℚ fun z k => mul_left_cancel₀ f_i_nonzero (by
      simpa only [map_mul, map_natCast, Equiv.symm_apply_apply] using h (s.equivFin ⟨z, k⟩)))
    (fun φ j => by
      obtain ⟨P, a, b, c, e⟩ := hS _ (s.equivFin.symm j).2
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left (bounded_complex_number_property_holds_root_norm_and_integrality R _ ⟨P, a, b, c, (aeval_algHom_apply φ.toIntAlgHom _ P).trans ?_⟩).1 (Nat.cast_nonneg _)
      rw [show aeval (x (s.equivFin.symm j)) P = 0 from Subtype.ext ((aeval_algHom_apply (ι.restrictScalars ℤ) _ P).symm.trans e), map_zero])
    (n.mono (by omega)) ((r.bounded_factorial_instance.mul (r.add o)).mono (by omega)) (d.mono (by omega))
  refine ⟨n, d, this, ζ, M, Δ, m, gamma_in_level3_implies, top, m1, double_poly_map, zero_pos_def, D1, D2, fun z k => (co (s.equivFin ⟨z, k⟩)).imp fun q h => ⟨h.1, ?_, h.2.2⟩⟩
  rw [Equiv.symm_apply_apply] at h
  exact (aeval_algHom_apply ι ζ q).trans (congrArg ι h.2.1)

theorem property_holds_for_all_S (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) : bounded_set_finiteness := by
  intro R S tower_one_lower_bound hS
  have tower_one_lower_bound : 65536 ≤ R := tower_one_lower_bound
  obtain ⟨s, rfl⟩ := ((root_set_finite_in_char_zero R).subset hS).exists_finset_coe
  obtain ⟨n, d, _, ζ, M, Δ, m, gamma_in_level3_implies, top, m1, double_poly_map, zero_pos_def, D1, D2, co⟩ := index_type_constructor bounded_complex_number_property_holds_root_norm_and_integrality (by omega) s hS
  have r : OpSubgroupStructure R 0 R := ⟨by omega, le_rfl⟩
  have o : OpSubgroupStructure R 0 1 := r.of_exists_and_bound (by omega)
  let ι := (adjoin ℚ (s : Set ℂ)).val
  have dA := d.fin (by omega)
  have A_j_le_F := Int.ofNat_le.2 (m.fin (by omega))
  refine ⟨s.finite_toSet, (Set.ncard_coe_finset s).trans_le (n.fin (by omega)), ζ, ⟨minpoly ℤ ζ, minpoly.ne_zero gamma_in_level3_implies, m1.trans dA,
    fun j => (double_poly_map j).trans ((Nat.cast_mul M M).ge.trans (Int.ofNat_le.2 ((m.mul m).fin (by omega)))),
    (aeval_algHom_apply (ι.restrictScalars ℤ) ζ _).trans (by rw [minpoly.aeval, map_zero])⟩, gamma_in_level3_implies.map (ι.restrictScalars ℤ),
    (lift_adjoin_simple ℚ _ ζ).symm.trans ((congrArg lift top).trans (lift_top ℚ _)), fun z k => ?_, dA, D2.trans A_j_le_F⟩
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := co z k
  refine ⟨C (R.factorial : ℚ)⁻¹ * q, (natDegree_C_mul_le _ _).trans ((natDegree_le_iff_degree_le.2 q_bracket_bound.le).trans dA), fun j => ?_, ?_⟩
  · obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := ev_negation_identity j
    refine rational_root_bound (a := Δ * R.factorial) (o.fin (by omega)) (mul_ne_zero zero_pos_def (Int.natCast_ne_zero.2 R.factorial_ne_zero)) ?_ (bound_iterated.trans A_j_le_F) ?_
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_right D1 (Int.natCast_nonneg _)).trans ((Nat.cast_mul M _).ge.trans (Int.ofNat_le.2 ((m.mul r.bounded_factorial_instance).fin (by omega))))
    · rw [coeff_C_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 R.factorial_ne_zero), k_leq_R_bound]
  · rw [map_mul, aeval_C, pm_identity, map_inv₀, map_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 R.factorial_ne_zero)]

end fast_growing_bounds_algebraic.K.bounded_integral_element_bounds
