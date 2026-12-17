import Proofs.valuation_subring_denominator

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing adic_subring_valuation valuation_subring_ideal_avoidance

theorem trivial_implication_valuation_ring_axioms (h : level_ten_axiom_instance) : valuation_subring_representation := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, tendsto_phi, h_not_row_op_closed, e_map_i_idempotent, el⟩ := transcendental_element_replacement hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [tower_solution.center_subring, e_map_i_idempotent, el]
  obtain ⟨fin, ne, -, top, cl, -⟩ := h.closure K L W hW φ tendsto_phi
  have of_target := (h.valuation_subring_set K L W hW φ tendsto_phi U hU).2.2.2.2.2.2.1 h_not_row_op_closed
  obtain ⟨a, ha, va⟩ := approximation_by hU hφ h_not_row_op_closed
  have mem : φ - algebraMap K L a ∈ center_subring W φ U := sub_mem (adic_subring_le hφ mem_adic_subring) (algebraMap_mem_2 ha)
  have a0 : φ - algebraMap K L a ≠ 0 := fun e => tendsto_phi (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have two_pow_le_ack_three : ∀ V ∈ relevant_valuations_set W φ, center_subring W φ U ≤ V.V.toSubring → ∃ P, center_subring W φ (tower_solution.ring ⟨V, P⟩) = center_subring W φ U := by
    intro V range_e_mulvec_iff_fixed le
    obtain ⟨_, -⟩ := hV V
    let ρ : center_subring W φ U →+* V.residue_field_of_lift := (residue V.V).comp ((center_subring W φ U).subtype.codRestrict V.V fun y => le y.2)
    have hρ : ∀ y, ρ y = V.subgroup_map y := fun y => (V.extend_valuation_mem (le y.2)).symm
    let I : Ideal (center_subring W φ U) := (maximalIdeal U).comap ((center_subring W φ U).subtype.codRestrict U fun y => subset_U hU y.2)
    have hI : ∀ y, y ∈ I ↔ U.valuation y < 1 := fun y => U.valuation_lt_one_iff _
    obtain ⟨O, hO⟩ := exists_scalar_in_valuation_submodule ρ I fun y hy e => by
      obtain ⟨n, i⟩ := inverse_one_minus_x_in_set y.2 ((hI y).1 hy)
      refine V.valuation_eq_one_iff_unit_map_nonzero.2 (ring_hom_preserves_one_discriminant_height_main n (le (sub_mem (one_mem _) y.2)) (le i)) ?_
      rw [V.red_sub V.V.one_mem (le y.2), V.red_one_eq_one, ← hρ, e, sub_self]
    obtain ⟨P, hP⟩ := valuation_subring_gives_place (k := ResidueField W) O (fun e => by
      have := (valuation_lt_one_characterization _).1 ((hO ⟨_, mem⟩).2 ((hI _).2 va))
      rw [hρ, V.residue_hahn_series_zero_iff (le mem), e] at this
      exact this.elim (range_e_mulvec_iff_fixed.2 a).not_gt fun c => c (ValuationSubring.mem_top _)) fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      rw [← V.extend_valuation_algebra_map]
      exact hρ ⟨_, algebraMap_mem_2 c.2⟩ ▸ (hO _).1
    obtain ⟨index_map_fin2_to_fin7, hr⟩ := hb ⟨V, P⟩
    refine ⟨P, ((valuation_ring_equality_criterion hU index_map_fin2_to_fin7).2 fun x hx => ⟨(hr x).2.1.2 ⟨le hx, (hP _).1 (hρ ⟨x, hx⟩ ▸ (hO _).1)⟩,
      fun l => (hr x).2.2.2 ⟨le hx, ?_⟩⟩).symm⟩
    have := (hO ⟨x, hx⟩).2 ((hI _).2 l)
    rw [hρ, show O = P.1.valuationSubring from ValuationSubring.ext _ _ hP] at this
    exact P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 this
  have pow_four_le_two_pow : ∀ Q : place_type_measure_minkowski_constructions K L, (∀ x ∈ center_subring W φ U, Q.1 x ≤ 1) → center_subring W φ (core_K_indexed W Q) = center_subring W φ U := by
    intro Q le
    obtain ⟨index_map_fin2_to_fin7, hr⟩ := hQ Q
    have lt : ∀ x ∈ center_subring W φ U, U.valuation x < 1 → (core_K_indexed W Q).valuation x < 1 := fun x hx l => by
      refine (hr x).2.2.2 ⟨le x hx, (valuation_lt_one_characterization _).2 (or_iff_not_imp_left.2 fun c0 ci => ?_)⟩
      obtain ⟨n, i⟩ := inverse_one_minus_x_in_set (mul_mem (algebraMap_mem_2 ci) hx) (by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 ((hU _).2 ci))).trans_lt l)
      have := le _ i
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n)), show 1 - algebraMap K L (Q.ev x)⁻¹ * x =
        algebraMap K L (-(Q.ev x)⁻¹) * (x - algebraMap K L (Q.ev x)) by
          rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ c0, map_neg, map_neg, map_one]; ring,
        map_mul, Q.2.2 _ (by simpa using c0), one_mul] at this
      exact this.not_gt (Q.valuation_sub_algebra_map_lt_one (le x hx))
    refine ((valuation_ring_equality_criterion hU index_map_fin2_to_fin7).2 fun x hx => ⟨?_, lt x hx⟩).symm
    obtain ⟨c, hc, l⟩ := of_target x hx
    simpa using (core_K_indexed W Q).add_mem _ _ (((core_K_indexed W Q).valuation_le_one_iff _).1
      (lt _ (sub_mem hx (algebraMap_mem_2 hc)) l).le) ((index_map_fin2_to_fin7 c).2 hc)
  have hB : ∀ V ∈ relevant_valuations_set W φ, integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ V.V.toSubring := fun V range_e_mulvec_iff_fixed => adic_subring_le_valuation_ring V.above range_e_mulvec_iff_fixed.1
  refine ⟨?_, ?_, two_pow_le_ack_three, pow_four_le_two_pow⟩
  · by_contra! c
    choose! t tsum_power_series ht using fun V (range_e_mulvec_iff_fixed : V ∈ relevant_valuations_set W φ) => valuation_closure_element hφ (hB V range_e_mulvec_iff_fixed)
      fun le => (two_pow_le_ack_three V range_e_mulvec_iff_fixed le).elim fun P => c ⟨V, P⟩ range_e_mulvec_iff_fixed
    have eta_to_fourth : ∏ V ∈ fin.toFinset, t V ∈ den W U φ := prod_mem fun V range_e_mulvec_iff_fixed => tsum_power_series V (fin.mem_toFinset.1 range_e_mulvec_iff_fixed)
    obtain ⟨e, e0, ⟨V, range_e_mulvec_iff_fixed, ev⟩, he⟩ := loc_scale fin ne (x := ∏ V ∈ fin.toFinset, t V)
      (fun z => by simpa [z] using eta_to_fourth.2) fun V => (hV V).2.1 _
    have := adic_subring_le_valuation_ring hU hφ ((cl _).2 ⟨by
      rw [div_eq_mul_inv, ← map_inv₀]; exact mul_mem (subring_inclusion_monotonicity le_top eta_to_fourth.1) (algebra_map_mem_adjoin_phi trivial), he⟩)
    refine ((division_in_subring_iff_valuation_le U (by simpa using e0)).1 this).not_gt ?_
    classical
    rw [eta_to_fourth.2, algebraMap_valuation_lt_one_iff hU, ← algebraMap_valuation_lt_one_iff V.above, ← ev, ← Finset.prod_erase_mul _ t (fin.mem_toFinset.2 range_e_mulvec_iff_fixed), map_mul]
    refine (mul_le_of_le_one_left' ((V.V.valuation_le_one_iff _).2 ?_)).trans_lt (ht V range_e_mulvec_iff_fixed)
    exact prod_mem fun V' m' => hB V range_e_mulvec_iff_fixed (tsum_power_series V' (fin.mem_toFinset.1 (Finset.mem_of_mem_erase m'))).1
  · by_contra! c
    obtain ⟨s, eta_to_fourth, hs⟩ := clear (W := W) (x := (φ - algebraMap K L a)⁻¹) hφ top fun Q le => (c Q (pow_four_le_two_pow Q le)).elim
    rw [← div_eq_mul_inv] at hs
    have := adic_subring_le_valuation_ring hU hφ ((cl _).2 ⟨hs, fun V range_e_mulvec_iff_fixed => (division_in_subring_iff_valuation_le _ a0).2
      (((V.V.valuation_le_one_iff _).2 (hB V range_e_mulvec_iff_fixed eta_to_fourth.1)).trans (range_e_mulvec_iff_fixed.2 a))⟩)
    exact ((division_in_subring_iff_valuation_le U a0).1 this).not_gt (eta_to_fourth.2 ▸ va)

end bounded_height_framework.filter_structure_shift_lift_convexity
