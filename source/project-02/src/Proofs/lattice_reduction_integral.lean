import Proofs.scaled_span_lattice
import Proofs.bilinear_form_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false in
theorem lattice_reduction_bound_integral_section_main (o : valuation_frame_bundle) (hN : bounded_implies_matrix_bound) : inductive_predicate_transfer fun L Ω K _ _ _ _ _ t x r ν P G D full_reduction_construction admissible_degree_instances => ∀ B z G' D',
    bilinear_form_axioms L t x B → arithmetic_intersection_structure L t B (D' + admissible_degree_instances) full_reduction_construction admissible_degree_instances z → bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B D' → Sub L Ω G G' D D' → ∀ ε e M, ε.det ≠ 0 →
    basis_from_matrix_condition ε e → polynomial_conditions_structure L Ω G e M → B full_reduction_construction (M (.last _) - D) = B full_reduction_construction full_reduction_construction ∧
      B (ef K t) (M (.last _) - D) = B (ef K t) full_reduction_construction ∧ (∀ i : Fin (r + 1),
        B full_reduction_construction (M i.castSucc - D) = borel_step (Ω := Ω) ν ε i * B (ef K t) full_reduction_construction ∧ B (ef K t) (M i.castSucc - D) = 0) ∧
      ∀ a, not_algebraically_independent_wrt_bound ν P a ε → (∀ b : ring_hom_data L t, b.1 a = 1 → ∀ V, adjoin_simple_condition b.1 V → good_element_structure_derivation_valuation_approximation admissible_degree_instances V 1) →
        B full_reduction_construction full_reduction_construction - 2 * z ≤ ∑ i, B (M i - D) (M i - D) := by
  intro L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h B z G' D' hI hn n1 hsub ε e M hε he hM
  obtain ⟨k, valuation_extension_property_via_adjoin, product_gaussian_measure, hT, hB, hG⟩ : main_prop_structure ∧ hyperelliptic_data_bundle ∧ valuation_divisibility_axioms ∧ triangular_factorization_fin ∧ bilinear_height_inequality ∧ upper_triangular_repr :=
    ⟨o.k, o.valuation_extension_property_via_adjoin, o.gen, o.triangular_map, o.uniform_boundedness, o.upper_triangular_repr_2⟩
  have := hK.closed
  have extended_model := k.local_existence_main hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.combined_axioms ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h ε e m M he hm hM
  have hf : bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (ef K t) := by
    rw [ef, mk_word, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.effective_hilbert_nullstellensatz_char_zero_reduction_valuation _
  have top : ∀ N, B N (M (.last _) - D) = B N (full_reduction_construction - admissible_degree_instances) := fun N =>
    (valuation_extension_property_via_adjoin.T_r_determine_point L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (valuation_extension_property_via_adjoin.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (product_gaussian_measure K V).1 (full_reduction_construction - admissible_degree_instances)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B N → borel_step (Ω := Ω) ν ε i * B N (ef K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ borel_step (Ω := Ω) ν ε i * B N (ef K t) + B N admissible_degree_instances := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -neg_log (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : ring_hom_data L t => -neg_log (b.1 (m b i i)) :=
      funext fun b => by simp [valuation_inv_reduced_basis_valuation]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ extended_model.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, extended_model.integral_axioms_2.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have threshold_bound_height_bound_thue_siegel : ∀ i : Fin (r + 1), B (ef K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.d_dx2, hn.main_upper_bound_expression] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.matrix_factorization_inductive, sub_zero], by rw [top, map_sub, hn.main_upper_bound_expression, sub_zero], fun i => ⟨?_, threshold_bound_height_bound_thue_siegel i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.h_bilinear_nonneg_2
    rw [hn.matrix_factorization_inductive, hI.symm full_reduction_construction (ef K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(valuation_extension_property_via_adjoin.T_r_determine_point L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, threshold_bound_height_bound_thue_siegel, mul_zero]
  have shift_two_2 := (hN L Ω K t x hb hK B hI).2 r G G' D D' ε e M hsub he hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B full_reduction_construction full_reduction_construction + B admissible_degree_instances admissible_degree_instances := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.matrix_factorization_inductive, hI.symm admissible_degree_instances full_reduction_construction]
    ring
  have t2 := hn.polynomial_automorphism_dynamics
  have a2 := (two (.last r) _ shift_two_2).1
  have a1 := (two (.last r) _ n1).2
  rw [LinearMap.map_add₂, LinearMap.map_add₂, hI.symm _ (ef K t), threshold_bound_height_bound_thue_siegel, zero_add] at a2
  rw [LinearMap.map_add₂] at t2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1]
  linarith [hn.commutation_relation_with_lifting]

theorem implication_chain_e_result : multidegree_valuation := by
  intro o pointwise_eq_of_set_family sigma_fst_is_nat_fn hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h B z G' D' hI hn n1 hsub hst
  obtain ⟨hT, hG, hN, hF⟩ : triangular_factorization_fin ∧ invertible_matrix_existence ∧ base_case_generators_span ∧ graded_family_basis_construction := ⟨o.triangular_map, o.holds, o.thin, o.flag⟩
  have hS := lattice_reduction_bound_integral_section_main o hS L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h B z G' D' hI hn n1 hsub
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.combined_axioms ha0
  obtain ⟨homogeneous_submodule_as_span, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', coroot_commutes_with_other_e⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := pointwise_eq_of_set_family L Ω K t x hb hK _ _ G e homogeneous_submodule_as_span
  obtain ⟨M', hM'⟩ := pointwise_eq_of_set_family L Ω K t x hb hK _ _ G e' homogeneous_submodule_as_span
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := hS ε e M hε he hM
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, -⟩ := hS 1 e' M' (by simp) coroot_commutes_with_other_e hM'
  have s1 := (hT L Ω t hb _ ν h.combined_axioms ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.combined_axioms 1 (by simp)).2.1
  set δ := volume_of_submodule ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (ef K t) := bilinear_form_transfer hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have bounded_element_submodule := hn.bounded_element_submodule
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have zero_character_bounded_denominator : (0 : ℝ) < q := hδ.trans_lt integral_valued_implies_bounded_denominator
  have ev : ∀ N, B (full_reduction_construction + q • ef K t) N = B full_reduction_construction N + q * B (ef K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (full_reduction_construction + q • ef K t) (full_reduction_construction + q • ef K t) = B full_reduction_construction full_reduction_construction + 2 * q * B (ef K t) full_reduction_construction := by
    rw [ev, hI.symm full_reduction_construction, hI.symm (ef K t) (_ + _), ev, ev, hn.d_dx2, hI.symm full_reduction_construction (ef K t)]
    ring
  have Hc : B (full_reduction_construction + q • ef K t) (∑ i, (M i - D)) = B full_reduction_construction full_reduction_construction + (q + δ) * B (ef K t) full_reduction_construction := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (two_pow_le_ack_three i).1, (two_pow_le_ack_three i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B full_reduction_construction full_reduction_construction + 2 * q * B (ef K t) full_reduction_construction := by positivity
  have key := sigma_fst_is_nat_fn L Ω K t x hb hK B hI _ _ G e e' M M' D (full_reduction_construction + q • ef K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D full_reduction_construction admissible_degree_instances h)
  · rw [HH, Hc] at key
    have ceiling_quotient_formula : (B full_reduction_construction full_reduction_construction + (q + δ) * B (ef K t) full_reduction_construction) ^ 2 ≤ (B full_reduction_construction full_reduction_construction + 2 * q * B (ef K t) full_reduction_construction) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have degree_formula_local_embedding_approximation := pow_four_le_two_pow a hg ha
    have unit_shift_lemma : 3 * ∑ i, B (M i - D) (M i - D) ≤ B full_reduction_construction full_reduction_construction + 2 * q * B (ef K t) full_reduction_construction :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have pair_four_eq_neg_2 := mul_lt_mul_of_pos_right norm_inv_two_rat_le_one fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at pair_four_eq_neg_2
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [q_bracket_bound, pm_identity]
      positivity
    · rw [(ev_negation_identity i).1, (ev_negation_identity i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.h_bilinear_nonneg_2 N hN') (mul_nonneg zero_character_bounded_denominator.le (hf N hN'))

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
