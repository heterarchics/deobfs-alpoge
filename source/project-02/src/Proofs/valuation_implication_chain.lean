import Proofs.sum_type_reindex_injection
import Proofs.valuation_scaling_properties

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open scoped Classical

theorem implication_chain_one_holds : valuation_fraction_ring_polynomial_implication := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_zero_locus_line h_ideal_6
  have orbit_separation := G.def_X
  have hMul := orbit_separation.valuation_log_index_multiplicative_height_valuation_decompositio
  have hK := orbit_separation.trivial_on_base
  have h_le_two_s_minus_t : ∀ e : E, S.H_dominates_image e.1 ∉ E := fun e => (hE e.1 e.2).2
  have dominates_implies_bound : ∀ β : S.dependent_pair_type, S.H_dominates_image β ∈ S.count_in_N → β ∈ S.count_in_N := fun β hb =>
    (mem_iff_conj_ne S β).2 (fun h3 => ((mem_iff_conj_ne S _).1 hb) (by rw [S.involution_is_identity, h3]))
  have h_par_nonzero : ∀ β ∈ S.count_in_N, M.par β ≠ 0 := by
    intro β hn h0
    obtain ⟨c0, hc0, -, h1⟩ := (hM.par β).2.2 hn
    rw [h0, zero_mul] at h1
    exact hc0 ((map_eq_zero_iff _ (algebraMap Ω F).injective).mp h1.symm)
  have v1 : ∀ β : S.dependent_pair_type, M.v β.1 (M.par β) = 1 := by
    intro β
    refine (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one (hM.par β).1.2.1).2 fun h0 => ?_
    have := (hM.par β).2.1
    rw [h0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at this
    exact zero_ne_one this
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (h_zero_locus_line e).max_distance.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have hermitian_matrix_eq : ∀ e : E, algebraMap Ω F (c e.1) ≠ 0 := fun e =>
    (map_ne_zero_iff _ (algebraMap Ω F).injective).mpr (hc e)
  have h_convolution_2 : ∀ e : E, (C e).m (C e).z = 1 := fun e => by
    rw [(h_zero_locus_line e).coord]
    exact (h_zero_locus_line e).mid.1.unit_determinant
  have h_height_bound : ∀ e : E, (C e).red (C e).z = (C e).X.x := fun e => ((h_zero_locus_line e).verts.frame ()).2
  have x_coord_injective_on_nontrivial : ∀ e : E, (C e).X.x ≠ 0 := by
    intro e h0
    have := (C e).line.inf 0
    rw [map_zero, sub_zero, h0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at this
    simp at this
  have bound_from_constraints : ∀ (e : E) (c0 : Ω), M.par e.1 * M.par (S.H_dominates_image e.1) = algebraMap Ω F c0 → b.1 (c0 / c e.1) < 1 := by
    intro e c0 h0
    have corollary_Q : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
    have h1 : b.1 c0 = M.v (S.H_dominates_image e.1).1 (M.par e.1) * M.v (S.H_dominates_image e.1).1 (M.par (S.H_dominates_image e.1)) := by
      rw [← hM.ext (S.H_dominates_image e.1).1 c0, ← h0, map_mul]
    have h2 : M.v (S.H_dominates_image e.1).1 (M.par (S.H_dominates_image e.1)) ≤ 1 := (hM.par (S.H_dominates_image e.1)).1.2.1
    have h3 := (h_zero_locus_line e).max_distance.2 (hE _ e.2).1
    have h4 : b.1 c0 < b.1 (c e.1) := by
      rw [h1]
      calc _ ≤ M.v (S.H_dominates_image e.1).1 (M.par e.1) * 1 := by gcongr
        _ = _ := mul_one _
        _ < _ := h3
    rw [map_div₀]
    exact (div_lt_one (pos_iff_ne_zero.mpr corollary_Q)).mpr h4
  intro β'
  rcases h_ideal_6.cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
  · have hpo : p (S.sum_map_inl_x C β) = M.par β := h_ideal_6.sum_map_inl_x β
    by_cases h : β ∈ E
    · let e : E := ⟨β, h⟩
      have key : I.extend_system.H_dominates_image (S.sum_map_inl_x C β) = S.inject_extended_element C e none := I.head e
      have hs : ∀ x, (M.extend_model_from_indexed_family I sp p).Over x (S.sum_map_inl_x C β) → M.Over x β := by
        intro x hx
        have h2 : (M.extend_model_from_indexed_family I sp p).Over x (S.inject_extended_element C e none) := by
          rw [← key]
          rcases hx with h3 | h3
          · exact Or.inr (h3.trans (I.extend_system.involution_is_identity _).symm)
          · exact Or.inl h3
        exact ((h_ideal_6.cut e none x).1 h2).1
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.upper_tail_sup 0 (p (S.sum_map_inl_x C β))
        rw [hpo]
        exact (hM.par β).1.1 x (hs x hx)
      · show M.v β.1 (p (S.sum_map_inl_x C β)) ≤ 1
        rw [hpo]
        exact (hM.par β).1.2.1
      · rw [key]
        show (C e).m (p (S.sum_map_inl_x C β)) ≤ 1
        rw [hpo]
        exact (h_zero_locus_line e).mid.2 _ (hM.par β).1
      · show β.2.to_fin_conversion (M.red β.1 (p (S.sum_map_inl_x C β))) = 1
        rw [hpo]
        exact (hM.par β).2.1
      · refine ⟨c β, hc e, (h_zero_locus_line e).max_distance.1, ?_⟩
        rw [key]
        show p (S.sum_map_inl_x C β) * p (S.inject_extended_element C e none) = _
        rw [hpo, h_ideal_6.inf e, (h_zero_locus_line e).coord]
        show M.par β * (M.par β / algebraMap Ω F (c β))⁻¹ = algebraMap Ω F (c β)
        have := h_par_nonzero β (hE β h).1
        have : algebraMap Ω F (c β) ≠ 0 := hermitian_matrix_eq e
        field_simp
    · by_cases h' : S.H_dominates_image β ∈ E
      · let e : E := ⟨S.H_dominates_image β, h'⟩
        have key : I.extend_system.H_dominates_image (S.sum_map_inl_x C β) = S.inject_extended_element C e (some 0) := by
          have t := I.tail e
          simp only [e, S.involution_is_identity] at t
          exact t
        have hs : ∀ x, (M.extend_model_from_indexed_family I sp p).Over x (S.sum_map_inl_x C β) → M.Over x β := by
          intro x hx
          have h2 : (M.extend_model_from_indexed_family I sp p).Over x (S.inject_extended_element C e (some 0)) := by
            rw [← key]
            rcases hx with h3 | h3
            · exact Or.inr (h3.trans (I.extend_system.involution_is_identity _).symm)
            · exact Or.inl h3
          exact M.over_iff_conjugation_over.mp ((h_ideal_6.cut e (some 0) x).1 h2).1
        have hn : β ∈ S.count_in_N := dominates_implies_bound β (hE _ h').1
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.upper_tail_sup 0 (p (S.sum_map_inl_x C β))
          rw [hpo]
          exact (hM.par β).1.1 x (hs x hx)
        · show M.v β.1 (p (S.sum_map_inl_x C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show (C e).m (p (S.sum_map_inl_x C β)) ≤ 1
          rw [hpo]
          exact (h_zero_locus_line e).mid.2 _ (by rw [M.module_map_invariance]; exact (hM.par β).1)
        · show β.2.to_fin_conversion (M.red β.1 (p (S.sum_map_inl_x C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par β).2.2 hn
          have k_nonneg : M.par e.1 * M.par (S.H_dominates_image e.1) = algebraMap Ω F c0 := by
            show M.par (S.H_dominates_image β) * M.par (S.H_dominates_image (S.H_dominates_image β)) = _
            rw [S.involution_is_identity, mul_comm]
            exact h0
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), bound_from_constraints e c0 k_nonneg, ?_⟩
          rw [key]
          show p (S.sum_map_inl_x C β) * p (S.inject_extended_element C e (some 0)) = _
          rw [hpo, h_ideal_6.fin e 0, map_zero, map_zero, sub_zero, (h_zero_locus_line e).coord, map_div₀, ← mul_div_assoc]
          show M.par β * M.par (S.H_dominates_image β) / _ = _
          rw [h0]
      · have key : I.extend_system.H_dominates_image (S.sum_map_inl_x C β) = S.sum_map_inl_x C (S.H_dominates_image β) := I.keep β h h'
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn => ?_⟩
        · show x.upper_tail_sup 0 (p (S.sum_map_inl_x C β))
          rw [hpo]
          exact (hM.par β).1.1 x ((h_ideal_6.keep β h h' x).1 hx)
        · show M.v β.1 (p (S.sum_map_inl_x C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show M.v (S.H_dominates_image β).1 (p (S.sum_map_inl_x C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.2
        · show β.2.to_fin_conversion (M.red β.1 (p (S.sum_map_inl_x C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, corollary_Q, h0⟩ := (hM.par β).2.2 ((h_ideal_6.nodes.1 β).1 hn)
          refine ⟨c0, hc0, corollary_Q, ?_⟩
          rw [key]
          show p (S.sum_map_inl_x C β) * p (S.sum_map_inl_x C (S.H_dominates_image β)) = _
          rw [hpo, h_ideal_6.sum_map_inl_x]
          exact h0
  ·
    have hn := (hE _ e.2).1
    have h_last_component_5 : ∀ l' : L, (C e).m ((C e).z - algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
      intro l'
      rw [(h_zero_locus_line e).coord, ((h_zero_locus_line e).mid.1 _).2]
      exact max_le le_rfl (b.b_algebraMap_le_one l')
    have h_upper_tail_bound_3 : ∀ x, M.Over x e.1 → x.upper_tail_sup 0 (C e).z := by
      intro x hx
      have h1 : (C e).z = algebraMap Ω F (c e.1)⁻¹ * M.par e.1 := by
        rw [(h_zero_locus_line e).coord, div_eq_mul_inv, ← map_inv₀, mul_comm]
      rw [h1]
      have := x.field_valuation_mul hMul (x.zero_algebraMap hK (c e.1)⁻¹) ((hM.par e.1).1.1 x hx)
      rwa [zero_add] at this
    rcases l with _ | l'
    ·
      have key : I.extend_system.H_dominates_image (S.inject_extended_element C e none) = S.sum_map_inl_x C e.1 := by
        show I.H_dominates_image (S.inject_extended_element C e none) = S.sum_map_inl_x C e.1
        rw [← I.head e, I.involution_is_identity]
      have hpn : p (S.inject_extended_element C e none) = (C e).z⁻¹ := h_ideal_6.inf e
      have central_invertible_element_in_matrix_algebra : (C e).z⁻¹ = algebraMap Ω F (c e.1) * (M.par e.1)⁻¹ := by
        rw [(h_zero_locus_line e).coord, inv_div, div_eq_mul_inv]
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.upper_tail_sup 0 (p (S.inject_extended_element C e none))
        obtain ⟨hx1, hx2⟩ := (h_ideal_6.cut e none x).1 hx
        have hout := ((h_zero_locus_line e).out x hx1).1 hx2
        have independent_on_Z := (hM.par e.1).1.1 x hx1
        have cons_le_sum_pairs : x.val (M.par e.1) ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hout
          simp at hout
        have ho := (x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series orbit_separation (h_par_nonzero _ hn) independent_on_Z).1 cons_le_sum_pairs
        rw [hpn, central_invertible_element_in_matrix_algebra]
        have := x.field_valuation_mul hMul (x.zero_algebraMap hK (c e.1)) (x.integral_inv_of_unit_residue orbit_separation (h_par_nonzero _ hn) ho)
        rwa [zero_add] at this
      · show (C e).m (p (S.inject_extended_element C e none)) ≤ 1
        rw [hpn, map_inv₀, h_convolution_2, inv_one]
      · rw [key]
        show M.v e.1.1 (p (S.inject_extended_element C e none)) ≤ 1
        rw [hpn, central_invertible_element_in_matrix_algebra, map_mul, map_inv₀, v1, inv_one, mul_one, hM.ext]
        exact (h_zero_locus_line e).max_distance.1.le
      · show ((C e).pt none).to_fin_conversion ((C e).red (p (S.inject_extended_element C e none))) = 1
        rw [hpn]
        have := (h_zero_locus_line e).verts.red_inv_val_eq_one (i := ()) (h_convolution_2 e)
        change (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ at this
        rw [this, h_height_bound, valuation_subring_data_reduced_basis_valuation.valuation_inv_negates _ hMul (x_coord_injective_on_nontrivial e)]
        have h1 := (C e).line.inf 0
        rw [map_zero, sub_zero] at h1
        rw [h1]
        rfl
      · refine ⟨c e.1, hc e, (h_zero_locus_line e).max_distance.1, ?_⟩
        rw [key]
        show p (S.inject_extended_element C e none) * p (S.sum_map_inl_x C e.1) = _
        rw [hpn, h_ideal_6.sum_map_inl_x, (h_zero_locus_line e).coord]
        have := h_par_nonzero _ hn
        have := hermitian_matrix_eq e
        field_simp
    · by_cases hl : l' = 0
      · subst hl
        have key : I.extend_system.H_dominates_image (S.inject_extended_element C e (some 0)) = S.sum_map_inl_x C (S.H_dominates_image e.1) := by
          show I.H_dominates_image (S.inject_extended_element C e (some 0)) = S.sum_map_inl_x C (S.H_dominates_image e.1)
          rw [← I.tail e, I.involution_is_identity]
        have hpn : p (S.inject_extended_element C e (some 0)) = (C e).z := by
          rw [h_ideal_6.fin e 0, map_zero, map_zero, sub_zero]
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.upper_tail_sup 0 (p (S.inject_extended_element C e (some 0)))
          rw [hpn]
          exact h_upper_tail_bound_3 x ((h_ideal_6.cut e (some 0) x).1 hx).1
        · show (C e).m (p (S.inject_extended_element C e (some 0))) ≤ 1
          rw [hpn, h_convolution_2]
        · rw [key]
          show M.v (S.H_dominates_image e.1).1 (p (S.inject_extended_element C e (some 0))) ≤ 1
          rw [hpn, (h_zero_locus_line e).coord, map_div₀, hM.ext]
          have corollary_Q : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
          exact ((div_lt_one (pos_iff_ne_zero.mpr corollary_Q)).mpr ((h_zero_locus_line e).max_distance.2 hn)).le
        · show ((C e).pt (some 0)).to_fin_conversion ((C e).red (p (S.inject_extended_element C e (some 0)))) = 1
          rw [hpn, h_height_bound]
          have h1 := (C e).line.fin 0 0
          rw [map_zero, sub_zero, if_pos rfl] at h1
          exact h1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par e.1).2.2 hn
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), bound_from_constraints e c0 h0, ?_⟩
          rw [key]
          show p (S.inject_extended_element C e (some 0)) * p (S.sum_map_inl_x C (S.H_dominates_image e.1)) = _
          rw [hpn, h_ideal_6.sum_map_inl_x, (h_zero_locus_line e).coord, map_div₀, div_mul_eq_mul_div, h0]
      · have hnn : S.inject_extended_element C e (some l') ∉ I.extend_system.count_in_N := fun hn' => by
          rcases (h_ideal_6.nodes.2 e (some l')).1 hn' with h3 | h3 <;> simp_all
        have hpn : p (S.inject_extended_element C e (some l')) = (C e).z - algebraMap Ω F (algebraMap L Ω l') := h_ideal_6.fin e l'
        have key : I.extend_system.H_dominates_image (S.inject_extended_element C e (some l')) = S.inject_extended_element C e (some l') := I.free e l' hl
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn' => absurd hn' hnn⟩
        · show x.upper_tail_sup 0 (p (S.inject_extended_element C e (some l')))
          rw [hpn]
          exact x.val_sub_valuation_algebraic_properties_3 hMul orbit_separation.multiplicative_to_additive_valuation (h_upper_tail_bound_3 x ((h_ideal_6.cut e (some l') x).1 hx).1)
            (x.zero_algebraMap hK (algebraMap L Ω l'))
        · show (C e).m (p (S.inject_extended_element C e (some l'))) ≤ 1
          rw [hpn]
          exact h_last_component_5 l'
        · rw [key]
          show (C e).m (p (S.inject_extended_element C e (some l'))) ≤ 1
          rw [hpn]
          exact h_last_component_5 l'
        · show ((C e).pt (some l')).to_fin_conversion ((C e).red (p (S.inject_extended_element C e (some l')))) = 1
          have hc1 : (C e).m (algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
            rw [(h_zero_locus_line e).verts.ext () _]
            exact b.b_algebraMap_le_one l'
          have := (h_zero_locus_line e).verts.red_sub (i := ()) (h_convolution_2 e).le hc1
          change (C e).red ((C e).z - _) = (C e).red (C e).z - (C e).red _ at this
          rw [hpn, this, h_height_bound]
          have h2 := (h_zero_locus_line e).verts.extend_valuation_algebra_map () l'
          change (C e).red _ = _ at h2
          rw [h2]
          have h1 := (C e).line.fin l' l'
          rw [if_pos rfl] at h1
          exact h1

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
