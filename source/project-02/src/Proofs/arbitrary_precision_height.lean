import Proofs.derivation_conductor_abelian
import Proofs.degree8_valuation_membership

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open smooth_proper_integral_curve Polynomial IntermediateField NumberField special_subvariety_dynamical_conjectures full_equivalence_data bezout_identities_and_degree8_polynomials IsLocalRing
open full_equivalence_data.main_result_104 (valuation_subring_at_five two_is_unit_five_adic_dvr_construction unit_iff_not_divisible_by_five five_not_unit_in_valuation_subring squarefree_lift)

theorem arbitrary_precision_height_over_Q_scheme_height_bounds_3 (g : diophantine_approximation_main_3.cone_hypotheses) (formal_derivative_of_bivariate_poly : reduced_basis_valuation.counting_bound_axioms.kappa_formula_for_linear_shift) (hb : extended_structure_field_extension_valuation) (hj : derivation_interpolation_data.every_presentation_admits_compatible_derivation)
    (hr : derivation_interpolation_data.frobenius_energy_measure) (hc : derivation_interpolation_data.cramer_rule_determinant) (hs : derivation_interpolation_data.local_smoothness_from_nonzero_derivation) : arbitrary_precision_height_over_Q_scheme_height_bounds_2 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨drop_first_var_aeval, ceiling_quotient_formula, ackermann_8_realization, ackermann_9_realization⟩ := A_B_coefficients (c : valuation_subring_at_five)
  have a1 : (c : valuation_subring_at_five) ∈ maximalIdeal valuation_subring_at_five ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow five_not_unit_in_valuation_subring m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : valuation_subring_at_five) ^ 3) ^ 2) := .mul (by simpa using unit_iff_not_divisible_by_five 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : valuation_subring_at_five.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : valuation_subring_at_five)).map valuation_subring_at_five.subtype) := by
    rw [map_A_subtype]
    exact (a_c_separable_when_c_unit (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map valuation_subring_at_five.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := number_field_height_control_main hb _ sep (by rw [map_A_subtype, nat_degree_A])
  have : CharZero K := algebraRat.charZero K
  have residual_vector : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have frobenius_composition := coprime_B_derivative_B u
  have h_pi_vanish : IsUnit ((A (c : valuation_subring_at_five)).coeff 8) := ackermann_8_realization ▸ isUnit_one
  have sq := squarefree_lift _ 8 h_pi_vanish sep
  rw [reverse_commutes_with_injective_map (f := valuation_subring_at_five.subtype) Subtype.val_injective, reverse_A_eq_B] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := main_arithmetic_geometry_results.nonempty_gluing_data hb (triple_implication_prop_main_implication_chain_3 hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero residual_vector)
    (adjoin_root_quadratic_presentation hj valuation_ring_membership_main ℚ K valuation_subring_at_five x y _ two_is_unit_five_adic_dvr_construction hd sq ⟨8, h_pi_vanish⟩ (quotient_formally_unramified_five_adic_dvr_construction u))
    (adjoin_root_quadratic_presentation hj valuation_ring_membership_main ℚ K valuation_subring_at_five x⁻¹ (y / x ^ 4) _ two_is_unit_five_adic_dvr_construction hdr (Separable.squarefree frobenius_composition)
      ⟨0, ackermann_9_realization ▸ isUnit_one⟩ (formally_unramified_quotient_by_separable_poly _ frobenius_composition)) frobenius_composition
    (main_arithmetic_geometry_results.squarefree_polynomial_derivation_property (n := m) hj valuation_ring_membership_main two_is_unit_five_adic_dvr_construction hd sq (quotient_formally_unramified_five_adic_dvr_construction u)
      (.inr ⟨proj_X_in_away_one u, fun h => q0 (by rw [← drop_first_var_aeval, h, map_zero]), by rwa [drop_first_var_aeval], ceiling_quotient_formula⟩))
    (main_arithmetic_geometry_results.squarefree_polynomial_derivation_property hj valuation_ring_membership_main two_is_unit_five_adic_dvr_construction hdr (Separable.squarefree frobenius_composition) (formally_unramified_quotient_by_separable_poly _ frobenius_composition) (.inl rfl))
    (by rwa [drop_first_var_aeval]) ceiling_quotient_formula fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (cons_zero_extend u k a h.1 h.2).trans (cons_zero_extend u k d h'.1 h'.2).symm
  obtain ⟨l, counting_function_upper_bound_choice_cardinality_bounds, hl⟩ := axiomatic_witness_structure.step_2a5_reduction g.place
  have h3 := rank_bound_for_differentials hb C K e hK _ hli hreg
  have h0 : ¬exists_bounded_formally_smooth_model C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := diophantine_approximation_main_3.algebraic_element_bivariate_polynomial g.scheme_data_property ℚ C
    obtain ⟨K', _, _, _, _, j, P, valuation_extension_property_via_adjoin, gen, -, -, rat⟩ :=
      diophantine_approximation_main_3.scalar_tower_finrank g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_span_basis g.frame_height_bound_3 g.sub_fin_succ ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, map_A_subtype, map_natCast]
      simp [A]
    have top : adjoin dual_algebraic_closure_Q {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (valuation_extension_property_via_adjoin.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin dual_algebraic_closure_Q {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin dual_algebraic_closure_Q {ι _, ι y} (by simp)
        · exact subset_adjoin dual_algebraic_closure_Q {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.def_X.exists_derivation_unit dual_algebraic_closure_Q K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap dual_algebraic_closure_Q K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := reduced_basis_valuation.alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := dual_algebraic_closure_Q) (F := K')
      have h2 : adjoin dual_algebraic_closure_Q {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have rho_x_equals_T : P.is_fixed ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact no_solution_at_place_five g.def_X formal_derivative_of_bivariate_poly g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr residual_vector) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 rho_x_equals_T counting_function_upper_bound_choice_cardinality_bounds
      (diophantine_approximation_main_3.prop_scheme_chain_to_alias g.def_X g.scheme_data_property g.trans_derivation g.torsor_construction g.frame_transfer_3 ℚ K' C j valuation_extension_property_via_adjoin n P _ l 0 (by omega) rat rho_x_equals_T h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT m0, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
