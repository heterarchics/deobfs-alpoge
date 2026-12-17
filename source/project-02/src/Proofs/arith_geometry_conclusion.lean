import Proofs.height_one_spectrum_conjecture
import Proofs.poly_derivations_arith_geom
import Proofs.valuation_ramification
import Proofs.coprime_derivation_smoothness
import Proofs.quadratic_valuation_counterexample

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.polynomial_derivations_and_arithmetic_geometry

open smooth_proper_integral_curve Polynomial IntermediateField NumberField special_subvariety_dynamical_conjectures full_equivalence_data
open full_equivalence_data.main_result_104 (valuation_subring_at_five two_is_unit_five_adic_dvr_construction five_not_unit_in_valuation_subring valuation_subring_proper squarefree_lift)

theorem done (g : diophantine_approximation_main_3.cone_hypotheses) (formal_derivative_of_bivariate_poly : reduced_basis_valuation.counting_bound_axioms.kappa_formula_for_linear_shift) (hb : extended_structure_field_extension_valuation) (hj : derivation_interpolation_data.every_presentation_admits_compatible_derivation)
    (hr : derivation_interpolation_data.frobenius_energy_measure) (hc : derivation_interpolation_data.cramer_rule_determinant) (hs : derivation_interpolation_data.local_smoothness_from_nonzero_derivation) : conjecture_height_one_spectrum_property := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    number_field_height_control_main hb (A.map valuation_subring_at_five.subtype) map_a_separable.squarefree (by rw [monic_A.natDegree_map, nat_degree_A])
  have frobenius_composition : IsCoprime A.reverse A.reverse.derivative := reverse_A_eq_B ▸ coprime_B_derivative_B
  have h_pi_vanish : IsUnit (A.coeff 8) := a_coeff_8_eq_one ▸ isUnit_one
  have sq := squarefree_lift _ 8 h_pi_vanish map_a_separable.squarefree
  have a1 : A.coeff 0 ∈ IsLocalRing.maximalIdeal valuation_subring_at_five ^ 2 := by
    rw [a_coeff_0_eq_five, show (25 : valuation_subring_at_five) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow five_not_unit_in_valuation_subring 2
  have a0 : A.coeff 0 ≠ 0 := fun h => by
    have := congrArg valuation_subring_at_five.subtype (a_coeff_0_eq_five ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  obtain ⟨C, ⟨e⟩, hT⟩ := nonempty_gluing_data hb (triple_implication_prop_main_implication_chain_3 hr hc hs) hc two_pos hK hd.1
    (adjoin_root_quadratic_presentation hj valuation_ring_membership_main ℚ K valuation_subring_at_five x y A two_is_unit_five_adic_dvr_construction hd sq ⟨8, h_pi_vanish⟩ quotient_formally_unramified_five_adic_dvr_construction)
    (adjoin_root_quadratic_presentation hj valuation_ring_membership_main ℚ K valuation_subring_at_five x⁻¹ (y / x ^ 4) A.reverse two_is_unit_five_adic_dvr_construction
      (reverse_commutes_with_injective_map (f := valuation_subring_at_five.subtype) Subtype.val_injective A ▸ hdr) (Separable.squarefree frobenius_composition)
      ⟨0, by rw [reverse_A_eq_B, b_coeff_0_eq_one]; exact isUnit_one⟩ (formally_unramified_quotient_by_separable_poly _ frobenius_composition)) frobenius_composition
    (squarefree_polynomial_derivation_property hj valuation_ring_membership_main two_is_unit_five_adic_dvr_construction hd sq quotient_formally_unramified_five_adic_dvr_construction proj_X_in_away_one a0 a1 a_coeff_1_eq_zero) fun k _ _ =>
      Set.encard_le_one_iff.mpr fun c d h h' => (cons_zero_extend k c h.1 h.2).trans (cons_zero_extend k d h'.1 h'.2).symm
  obtain ⟨l, counting_function_upper_bound_choice_cardinality_bounds, hl⟩ := axiomatic_witness_structure.step_2a5_reduction g.place
  replace counting_function_upper_bound_choice_cardinality_bounds : l 25 < 1 := by
    rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow]
    exact pow_lt_one₀ (apply_nonneg l 5) counting_function_upper_bound_choice_cardinality_bounds two_ne_zero
  have h3 := rank_bound_for_differentials hb C K e hK _ hli hreg
  have h0 : ¬exists_bounded_formally_smooth_model C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := diophantine_approximation_main_3.algebraic_element_bivariate_polynomial g.scheme_data_property ℚ C
    obtain ⟨K', _, _, _, _, j, P, valuation_extension_property_via_adjoin, gen, -, -, rat⟩ :=
      diophantine_approximation_main_3.scalar_tower_finrank g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_span_basis g.frame_height_bound_3 g.sub_fin_succ ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - 25 * ι x ^ 6 - ι x ^ 2 + 25 := by
      rw [← map_pow, hd.2.2.1, map_A_subtype]
      simp [map_ofNat]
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
    obtain ⟨D, hD⟩ := g.def_X.exists_derivation_unit dual_algebraic_closure_Q K' (ι x) fun c hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 8 - 25 * c ^ 6 - c ^ 2 + 25) two_pos
      have h1 : ι y ^ 2 = algebraMap dual_algebraic_closure_Q K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp [map_ofNat]
      obtain ⟨w, hw, -⟩ := reduced_basis_valuation.alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := dual_algebraic_closure_Q) (F := K')
      have h2 : adjoin dual_algebraic_closure_Q {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ c
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have rho_x_equals_T : P.is_fixed ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact no_solution_at_place_five g.def_X formal_derivative_of_bivariate_poly g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr fun h => hd.2.2.2 (h ▸ zero_mem _)) e2 rho_x_equals_T counting_function_upper_bound_choice_cardinality_bounds
      (diophantine_approximation_main_3.prop_scheme_chain_to_alias g.def_X g.scheme_data_property g.trans_derivation g.torsor_construction g.frame_transfer_3 ℚ K' C j valuation_extension_property_via_adjoin n P _ l 0 (by omega) rat rho_x_equals_T h)
  exact ⟨C, l.maximalIdeal, h3, hl ▸ hT, h0, fun h => h0 (g.zero_length_chain_from_property_result ℚ C _ (hl ▸ valuation_subring_proper) h)⟩

end bounded_height_framework.scheme_height_bounds.polynomial_derivations_and_arithmetic_geometry
