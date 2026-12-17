import Proofs.computable_witness_types

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding

namespace computable_witness_evaluation

lemma exists_integer_polynomial_representation (hC : eval_ring_homomorphism_properties) {N : ℕ} (f : MvPolynomial (Fin N) ℤ) :
    ∃ U : signed_nat_list, ∀ η, ev N U η = aeval (fun i : Fin N => η i) f := by
  obtain ⟨r, hr, -⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val f)
  refine ⟨r, fun η => ?_⟩
  unfold ev
  rw [(hC r []).2.2.2.2.2.1 ℂ (indicator_fin2 (List.range N) η), hr, aeval_rename,
    show indicator_fin2 (List.range N) η ∘ Fin.val = fun i : Fin N => η i from funext fun i => by simp [range_eq_ite, i.2]]

lemma ev_nil_is_zero (N : ℕ) (η : ℕ → ℂ) : ev N [] η = 0 := by simp [ev, signed_nat_list.val]

lemma ev_empty_list_eq_one (N : ℕ) (η : ℕ → ℂ) : ev N [(false, [])] η = 1 := by simp [ev, signed_nat_list.val]

lemma sound (h_finrank_bound_2 : computable_polynomial_axioms) (hB : polynomial_l1_norm_height) (const_fn_bound : extension_with_nodup_and_vanishing) {σ : List ℕ × certificate_type → ℕ}
    (hσ : ∀ G : ℕ → ℕ, auxiliary_height_bound_computable_polynomial_axioms_and_schanuel G → ∀ N T c η x s, (∀ i ∈ T, i < N) → good_hypothesis T η →
      certificate_type.good_hypotheses c N T η → equiv_structure N η x → σ (T, c) ≤ s →
        indexed_height_bound (G s + s) T x ∨ main_arithmetic_geometry_results (fun d => d * G (s + d)) N x)
    {N : ℕ} {E : List signed_nat_list} {T : List ℕ} {Q : List signed_nat_list} {s : ℕ} (hT : ∀ i ∈ T, i < N) {w : witness_data_type_computable_witness_evaluation}
    (hw : weight_partition σ ((((N, E), T, Q), s), w)) (G : ℕ → ℕ) (hG : auxiliary_height_bound_computable_polynomial_axioms_and_schanuel G) (hnd : T.Nodup) (x : ℕ → ℂ)
    (hx : satisfiable_by_interleave E x) (hr : covers_indices_or_vanishes N T Q x) : indexed_height_bound (G s + s) T x ∨ main_arithmetic_geometry_results (fun d => d * G (s + d)) N x := by
  dsimp only [weight_partition] at hw
  obtain ⟨period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero, h_val_eq_max⟩ := hw
  by_cases hz : ∃ L ∈ w.2.1, ∀ U ∈ L, ev N U x = 0
  · left
    have hD : w.2.2.val (indicator_fin2 T x) = 0 := by
      by_contra kernel_nonzero
      exact h_val_eq_max x ⟨⟨hx, hr, hz⟩, kernel_nonzero⟩
    exact nonvanishing_implies_root_bound h_finrank_bound_2 hB (s := G s + s) w.2.2 (between_points_inequality.trans (Nat.le_add_left _ _)) weight_vector_root_height_bounds_3_3 hD
  · obtain ⟨η, eta_bound_2, norm_eq_2, h_nonvanishing_5⟩ := const_fn_bound N T Q x hnd hT hr
    have hc : ∃ c ∈ w.1, c.good_hypotheses N T η := by
      by_contra hno
      refine torsion_setup_w_four_eq_zero η ⟨norm_eq_2, fun L hL => ?_, fun c hc boolean_component_weight => hno ⟨c, hc, boolean_component_weight⟩⟩ eta_bound_2
      by_contra cubic_diophantine_bound_for_helper_fn
      exact hz ⟨L, hL, fun U hU => by_contra fun kernel_nonzero => cubic_diophantine_bound_for_helper_fn ⟨U, hU, fun h0 => kernel_nonzero (ev_vanishes_under_agreement h_nonvanishing_5 U h0)⟩⟩
    obtain ⟨c, hc, boolean_component_weight⟩ := hc
    exact hσ G hG N T c η x s hT eta_bound_2 boolean_component_weight h_nonvanishing_5 (period_matrix_col0 c hc)

lemma is_adic_complete_span_p (hC : eval_ring_homomorphism_properties) (hD : arithmetically_definable_relation_axioms) (hT : recursion_scheme_axioms) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : generic_point_condition_nash_blowing_up_tower) (hV : conjunction_two_universal_props)
    (h_norm_bound_12 : existence_of_covering_object_computable_polynomial_axioms_and_schanuel) (h_cond_2 : minimal_prime_specialization) (σ : List ℕ × certificate_type → ℕ) {N : ℕ} {E : List signed_nat_list} {T : List ℕ}
    {Q : List signed_nat_list} (hT' : ∀ i ∈ T, i < N) (kernel_nonzero : T ≠ []) (hgen : ∀ x, satisfiable_by_interleave E x → schanuel_condition (adjoin_initial_segment N x)) :
    ∃ w : witness_data_type_computable_witness_evaluation, ∀ s, (w.1.map fun c => σ (T, c)).sum + size w.2.2 ≤ s → weight_partition σ ((((N, E), T, Q), s), w) := by
  classical
  obtain ⟨⟨Z, morphism_evaluation_at_points⟩, hiso⟩ := h_cond_2 N T Q hT'
  let good : (ℕ → ℂ) → Prop := fun ρ =>
    ∃ x, satisfiable_by_interleave E x ∧ good_hypothesis T x ∧ covers_indices_or_vanishes N T Q x ∧ equiv_structure N x ρ ∧ equiv_structure N ρ x
  obtain ⟨basis_diagonalization, -, hr_applied⟩ := list_choice_surjection Z.toList (fun ζ ρ =>
      (∃ η, good_hypothesis T η ∧ covers_indices_or_vanishes N T Q η ∧ equiv_structure N η ζ ∧ equiv_structure N ζ η) →
        good_hypothesis T ρ ∧ covers_indices_or_vanishes N T Q ρ ∧ equiv_structure N ρ ζ ∧ equiv_structure N ζ ρ) fun ζ _ => by
    by_cases h : ∃ η, good_hypothesis T η ∧ covers_indices_or_vanishes N T Q η ∧ equiv_structure N η ζ ∧ equiv_structure N ζ η
    · obtain ⟨η, hη⟩ := h
      exact ⟨η, fun _ => hη⟩
    · exact ⟨ζ, fun h' => absurd h' h⟩
  have aeval_gen_zero : ∀ η, good_hypothesis T η → covers_indices_or_vanishes N T Q η →
      ∃ ρ ∈ basis_diagonalization, good_hypothesis T ρ ∧ covers_indices_or_vanishes N T Q ρ ∧ equiv_structure N ρ η ∧ equiv_structure N η ρ := by
    intro η hg hr
    obtain ⟨ζ, hζ, h1, h2⟩ := morphism_evaluation_at_points η hg hr
    obtain ⟨ρ, hρ, hp⟩ := hr_applied ζ (Finset.mem_toList.2 hζ)
    obtain ⟨hg', hr', h3, h4⟩ := hp ⟨η, hg, hr, h1, h2⟩
    exact ⟨ρ, hρ, hg', hr', agreement_transitive h3 h2, agreement_transitive h1 h4⟩
  obtain ⟨cs, -, hcs⟩ := list_choice_surjection basis_diagonalization (fun ρ (c : certificate_type) => good ρ →
      ∃ x, satisfiable_by_interleave E x ∧ good_hypothesis T x ∧ covers_indices_or_vanishes N T Q x ∧ equiv_structure N x ρ ∧ equiv_structure N ρ x ∧ c.good_hypotheses N T x) fun ρ _ => by
    by_cases h : good ρ
    · obtain ⟨x, hx, hg, hr, h1, h2⟩ := h
      obtain ⟨c, hc⟩ := h_norm_bound_12 N T Q x kernel_nonzero hT' hg hr (hgen x hx)
      exact ⟨c, fun _ => ⟨x, hx, hg, hr, h1, h2, hc⟩⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  have hsep : ∀ ρ ρ', covers_indices_or_vanishes N T Q ρ → ¬ good ρ → good ρ' → ∃ U : signed_nat_list, ev N U ρ = 0 ∧ ¬ ev N U ρ' = 0 := by
    rintro ρ ρ' hr hb ⟨x', hx', hg', hr', h1, h2⟩
    have hnb : ¬ equiv_structure N ρ ρ' := by
      intro h
      obtain ⟨τ, hτ⟩ := hiso ρ x' hg' hr (agreement_transitive h h2)
      exact hb ⟨x', hx', hg', hr', sigma_maps_eta_to_x τ hτ, agreement_transitive h h2⟩
    obtain ⟨f, rational_in_zmultiples_implies_zero, hf1⟩ : ∃ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => ρ i) f = 0 ∧ ¬ aeval (fun i : Fin N => ρ' i) f = 0 := by
      by_contra hno
      exact hnb fun f hf => by_contra fun h1 => hno ⟨f, hf, h1⟩
    obtain ⟨U, hU⟩ := exists_integer_polynomial_representation hC f
    exact ⟨U, (hU ρ).trans rational_in_zmultiples_implies_zero, fun h => hf1 ((hU ρ').symm.trans h)⟩
  obtain ⟨ad_invariant_set, h_surjection_exists, surjection_witness⟩ := list_choice_surjection basis_diagonalization (fun ρ (L : List signed_nat_list) =>
      ((covers_indices_or_vanishes N T Q ρ ∧ ¬ good ρ) → ∀ U ∈ L, ev N U ρ = 0) ∧
        ∀ ρ' ∈ basis_diagonalization, good ρ' → ∃ U ∈ L, ¬ ev N U ρ' = 0) fun ρ _ => by
    by_cases h : covers_indices_or_vanishes N T Q ρ ∧ ¬ good ρ
    · obtain ⟨L, complexification_tensor_lift, hL2⟩ := list_choice_surjection basis_diagonalization (fun ρ' (U : signed_nat_list) =>
          ev N U ρ = 0 ∧ (good ρ' → ¬ ev N U ρ' = 0)) fun ρ' _ => by
        by_cases h' : good ρ'
        · obtain ⟨U, extension_defect, threshold_bound_indexing_construction⟩ := hsep ρ ρ' h.1 h.2 h'
          exact ⟨U, extension_defect, fun _ => threshold_bound_indexing_construction⟩
        · exact ⟨[], ev_nil_is_zero N ρ, fun h'' => absurd h'' h'⟩
      refine ⟨L, fun _ U hU => ?_, fun ρ' h_one_le_rho hg => ?_⟩
      · obtain ⟨_, _, h1, _⟩ := complexification_tensor_lift U hU
        exact h1
      · obtain ⟨U, hU, _, h2⟩ := hL2 ρ' h_one_le_rho
        exact ⟨U, hU, h2 hg⟩
    · refine ⟨[[(false, [])]], fun h' => absurd h' h, fun ρ' _ _ => ⟨_, List.mem_singleton_self _, ?_⟩⟩
      rw [ev_empty_list_eq_one]
      exact one_ne_zero
  obtain ⟨valuation_subring_integrality_condition_def, -, h_eq_to_matrix⟩ := computable_function_with_real_argument hD hT hV
  have hB' : ∀ x, negative_condition N E T Q ad_invariant_set x ↔ satisfiable_by_interleave (valuation_subring_integrality_condition_def ((((N, E), T, Q), 0), ([], ad_invariant_set, []))) x := fun x => h_eq_to_matrix ((((N, E), T, Q), 0), ([], ad_invariant_set, [])) x
  obtain ⟨D, hD0, hDz⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (valuation_subring_integrality_condition_def ((((N, E), T, Q), 0), ([], ad_invariant_set, []))) T fun x hx hg => by
    obtain ⟨hxE, hxr, L, hL, ps_eq_z⟩ := (hB' x).2 hx
    obtain ⟨ρ, hρ, _, _, h1, h2⟩ := aeval_gen_zero x hg hxr
    obtain ⟨product_triple_homomorphism, -, -, hL2⟩ := h_surjection_exists L hL
    obtain ⟨U, hU, kernel_nonzero⟩ := hL2 ρ hρ ⟨x, hxE, hg, hxr, h2, h1⟩
    exact kernel_nonzero (ev_vanishes_under_agreement h2 U (ps_eq_z U hU))
  refine ⟨(cs, ad_invariant_set, D), fun s hs => ?_⟩
  dsimp only at hs
  have hsum : (cs.map fun c => σ (T, c)).sum ≤ s := le_trans (Nat.le_add_right _ _) hs
  refine ⟨fun c hc => le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => σ (T, c)) hc)) hsum,
    le_trans (Nat.le_add_left _ _) hs, hD0, ?_, ?_⟩
  · rintro η ⟨hr, hU, hc⟩ hg
    obtain ⟨ρ, hρ, _, hρr, h1, _⟩ := aeval_gen_zero η hg hr
    by_cases hgd : good ρ
    · obtain ⟨c, hc', hgx⟩ := hcs ρ hρ
      obtain ⟨x, -, -, hxr, hx1, -, boolean_component_weight⟩ := hgx hgd
      obtain ⟨τ, hτ⟩ := hiso x η hg hxr (agreement_transitive hx1 h1)
      exact hc c hc' (predicate_transfer_via_ring_hom hD hV c hT' τ hτ boolean_component_weight)
    · obtain ⟨L, hL, complexification_tensor_lift, -⟩ := surjection_witness ρ hρ
      obtain ⟨U, hU', kernel_nonzero⟩ := hU L hL
      exact kernel_nonzero (ev_vanishes_under_agreement h1 U (complexification_tensor_lift ⟨hρr, hgd⟩ U hU'))
  · rintro x ⟨hx, kernel_nonzero⟩
    exact kernel_nonzero (hDz x ((hB' x).1 hx))

end computable_witness_evaluation

open computable_witness_evaluation in
theorem main_prop_implication_g : computable_witness_evaluation := by
  intro hC hB h_finrank_bound_2 hE hD hT nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat he_exists hV h_moment_condition h_norm_bound_12 const_fn_bound h_cond_2
  obtain ⟨σ, h_derivation_in, hσ⟩ := h_moment_condition
  refine ⟨fun z => ∃ w : witness_data_type_computable_witness_evaluation, weight_partition σ (z, w), repred_existential_with_computable_witness hC h_finrank_bound_2 hD hT hE he_exists hV h_derivation_in, fun N E T Q hT' => ⟨?_, ?_⟩⟩
  · rintro s ⟨w, hw⟩ G hG hnd x hx hr
    exact sound h_finrank_bound_2 hB const_fn_bound hσ hT' hw G hG hnd x hx hr
  · intro kernel_nonzero hgen
    obtain ⟨w, hw⟩ := is_adic_complete_span_p hC hD hT nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hV h_norm_bound_12 h_cond_2 σ hT' kernel_nonzero hgen
    exact ⟨_, fun s hs => ⟨w, hw s hs⟩⟩

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
