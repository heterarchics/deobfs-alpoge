import Proofs.transcendental_nonvanishing

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable arith_definability_transfer

theorem lattice_reduction_axioms_imply_adjoin_top_point_exists : arith_definability_transfer := by
  intro T tower_monotone_upper SL hK hC hS
  have h_intro_133 : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (E : List signed_nat_list) u => satisfiable_by_interleave E u := ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩
  obtain ⟨mu_transform, -, h_special_derivation⟩ := hC (List signed_nat_list) _ h_intro_133
  have hex : ∀ E x, ∃ p : signed_nat_list, pair_branch_condition (E, p) x := by
    intro E x
    obtain ⟨t₁, -, ht₁⟩ := tower_monotone_upper.avoid ℕ x ∅ Set.countable_empty
    by_cases h : satisfiable_by_interleave E (cons_nat t₁ x)
    · obtain ⟨p, hp, frame_derivative_formula⟩ := index_type_constructor T tower_monotone_upper hK (mu_transform E) x t₁ ht₁ fun h' => (h_special_derivation E _).2 h' h
      exact ⟨p, hp, Or.inr fun t ht => frame_derivative_formula t ((h_special_derivation E _).1 ht)⟩
    · obtain ⟨p, hp, frame_derivative_formula⟩ := index_type_constructor T tower_monotone_upper hK E x t₁ ht₁ h
      exact ⟨p, hp, Or.inl frame_derivative_formula⟩
  have h_sum_in_span : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (q : List signed_nat_list × ℕ) x => pair_branch_condition (q.1, (decode₂ signed_nat_list q.2).getD []) x :=
    T.arith_def_axioms.comp (pair_branch_is T hC) (f := fun q : List signed_nat_list × ℕ => (q.1, (decode₂ signed_nat_list q.2).getD []))
      (Computable.fst.pair (Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.snd)
        (Computable.const []))) (v := fun p : (List signed_nat_list × ℕ) × ℕ => p.2) Computable.snd
  obtain ⟨N, hN, h_family_bound⟩ := hS (List signed_nat_list) _ h_sum_in_span fun E x => by
    obtain ⟨p, hp⟩ := hex E x
    refine ⟨encode p, ?_⟩
    show pair_branch_condition (E, (decode₂ signed_nat_list (encode p)).getD []) x
    rw [decode₂_encode]
    exact hp
  obtain ⟨G, h_aeval_ne_zero_3, hG⟩ := SL.prog (List signed_nat_list) ℕ N hN
  refine ⟨G, h_aeval_ne_zero_3, fun E x => ?_⟩
  obtain ⟨c, hc, cone_satisfaction⟩ := h_family_bound E x
  have hg : pair_branch_condition (E, (decode₂ signed_nat_list c).getD []) x := cone_satisfaction
  cases hd : decode₂ signed_nat_list c with
  | none =>
    rw [hd] at hg
    obtain ⟨⟨t, ht⟩, -⟩ := hg
    exact (ht (by simp [signed_nat_list.val])).elim
  | some p =>
    rw [hd] at hg
    have hg' : pair_branch_condition (E, p) x := hg
    refine ⟨p, ?_, hg'.1, hg'.2⟩
    have hpc : encode p = c := decode₂_eq_some.1 hd
    have hb : encode (N E) ≤ G (encode E) := hG E _ le_rfl
    rw [encode_nat] at hb
    omega

end bounded_height_framework.algebraic_independence_bounding
