import Proofs.valuation_approximation_hierarchy
import Proofs.valuation_ring_membership
import Proofs.valuation_patching_existence

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing valuation_structure_existence integral_closure_valuation_membership
open scoped Classical
namespace reduced_form_existence
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L}
  {d : Derivation K L L} {C : valuation_finsupp_type K L} {f η h_complexity_nn : L}
  [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : has_generate_property) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem existence_of_reduced_form (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) (ν : counting_bound_axioms W f Q) (hν : ν.patching_data_valuation_ring_core) (ht : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) :
    ∃ f' η, relevant_valuations_set W f' = relevant_valuations_set W f ∧ existence_data_structure W Q d C f' η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.torsor_construction K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ relevant_valuations_set W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.total_count V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.onepoint_action K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, v_bound⟩ := (h.closure K L W hW f ν.tr).2.1
  have eta_pos : η ≠ 0 := fun z => by simpa [z] using (hV V₀ v_bound).1
  have d0 := nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr
  refine ⟨f', η * η * d f ^ 16, e, ⟨ν', t, fun V hf => ?_⟩, by simp [eta_pos, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.count_in_N V ≤ ν.total_count V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (nu_fields_determined_by_invariants e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, p_adic_val_times_p_pow_m (mul_ne_zero eta_pos eta_pos) (pow_ne_zero _ d0), p_adic_val_times_p_pow_m eta_pos eta_pos, ← zpow_natCast, valuation_pow_valuation_derivation_degree]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, valuation_ratio_eq_one h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem denominator_divisibility_propagation (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) (H : existence_data_structure W Q d C f h_complexity_nn) (hη : η ∈ bounded_element_submodule (16 • (C + ∑ j, scaled_y0 (Q j))))
    (hV : ∀ V ∈ relevant_valuations_set W f, ∀ t, row_op_closed_property K V.V t → η / d t ^ 16 ∈ V.V) (V : lifted_valuation L W) (hf : f ∈ V.V) {t : L}
    (ht : row_op_closed_property K V.V t) : η / d t ^ 16 ∈ V.V := by
  by_cases c : row_op_closed_property K V.V f
  · exact hV V c t ht
  obtain ⟨ν, chain_from_atTop_convergence, -⟩ := H.chain_from_atTop_convergence
  have ord : ∀ P : place_type_measure_minkowski_constructions K L, P.1 f ≤ 1 → P.to_fin_conversion h_complexity_nn = -(16 • (C + ∑ j, scaled_y0 (Q j))) P := fun P hP => by
    have := DFunLike.congr_fun H.div P
    rw [Finsupp.add_apply, valuation_of_element, Finsupp.smul_apply 2, show (monomial_weight K f)⁻ P = (monomial_weight K f P)⁻ from rfl, valuation_of_element,
      negPart_eq_zero.2 ((P.valuation_le_one_implies_int_val_nonneg f).2 hP), smul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨c, -, ⟨-, -, le⟩, g, u0, hu, -⟩ :=
    (h.torsor_construction K L W hW f m Q ν chain_from_atTop_convergence d C hd hC).2.2 16 h_complexity_nn ⟨H.unit, ord⟩ V.V V.above c hf
  obtain ⟨-, -, -, c0, c1, -⟩ := h.closure K L W hW f ν.tr
  have d0 := pow_ne_zero 16 (nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr)
  have q : η / h_complexity_nn ∈ V.V := adic_subring_le_valuation_ring V.above hf ((c1 _).2 ⟨(c0 _).2 fun P hP => by
    rw [map_div₀, P.v_factors_through_W H.ne, ord P hP, neg_neg, div_le_one₀ WithZero.exp_pos]
    exact hη P, fun V' hV' => by
    rw [← div_div_div_cancel_right₀ d0, ← V'.V.valuation_le_one_iff, map_div₀, H.unit V' hV', div_one,
      V'.V.valuation_le_one_iff]
    exact hV V' hV' f hV'⟩)
  have := phi_div_theta_m_in_B g (h.linear_vars_excluding K L m Q _ c g).2.1 (U := V.V) (fun _ a => le a) (h.derive K L W hW d hd V t ht).2.1
  have := mul_mem (mul_mem q (show _ ∈ V.V from le hu)) (pow_mem this 16)
  obtain ⟨u1, primrec_snd_unpair⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ primrec_snd_unpair] at this

end reduced_form_existence
open reduced_form_existence

theorem derivation_divisibility_transfer_from_level_8 (h : prop_level_8_valuation_approximation_hierarchy_2) : valuation_approximation_hierarchy.holds_free_lattice_evaluation := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht hs d C hd hC η hη hV V t hm
  have g : has_generate_property := h.tohas_generate_property
  obtain ⟨φ, h_complexity_nn, e, H⟩ := existence_of_reduced_form g hW hd hC ν hs ht
  have hV' : ∀ V ∈ relevant_valuations_set W φ, ∀ t, row_op_closed_property K V.V t → η / d t ^ 16 ∈ V.V := fun V a t b => by
    rw [e] at a
    have := mul_mem (hV V a) (pow_mem ((V.V.valuation_le_one_iff _).1 (valuation_ratio_eq_one g hW hd V a b).le) 16)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero 16 (nonzero_derivation_nonzero_on_transcendental_valuation_derivation_degree hd ν.tr))] at this
  rcases V.V.mem_or_inv_mem φ with c | c
  · exact denominator_divisibility_propagation g hW hd hC H hη hV' V c hm
  · obtain ⟨ν', -⟩ := H.chain_from_atTop_convergence
    exact denominator_divisibility_propagation g hW hd hC (H.one_inv_x g hW hd hC) hη ((g.closure K L W hW φ ν'.tr).2.2.1 ▸ hV') V c hm

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
