import Proofs.transcendental_element_places

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing polynomial_avoidance_place_separation

theorem implies_valuation_ring_axioms_3 (h : has_property_valuation_ring_axioms_2) : strict_cardinality_reduction := by
  classical
  intro K L _ _ _ _ _ _ W hW f m Q ν sigma_tendsto_at_top poincare_series_poincare_series_automorphic_2
  obtain ⟨V₀, h₀, wt⟩ : ∃ V₀ ∈ relevant_valuations_set W f, 2 * V₀.g - 2 + ν.total_count V₀ ≤ 0 := by
    by_contra! c
    exact poincare_series_poincare_series_automorphic_2 c
  have two := (h.exact K L W hW f m Q ν).2.1
  have fin := (h.closure K L W hW f ν.tr).1
  have haar_measure_def := ν.count
  set A := ν.N.filter fun b => b.1 = V₀ with hA
  set M := Finset.univ.filter fun j => (ν.log_val_sum_bound j).1 = V₀ with hM
  have A_j_le_F : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have mM : ∀ j, j ∈ M ↔ (ν.log_val_sum_bound j).1 = V₀ := fun j => by simp [hM]
  replace wt : 2 * V₀.g - 2 + (A.card + M.card) ≤ 0 := by convert wt; simp [counting_bound_axioms.total_count, counting_bound_axioms.count_in_N, hA, hM]
  obtain ⟨b, b', hb, mb', l, alg_indep_tactic⟩ : ∃ b b' : tower_solution L W, b.1 = V₀ ∧ b'.1 ∈ relevant_valuations_set W f ∧ b.center_subring f = b'.center_subring f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    have eA : A = ν.N := Finset.filter_true_of_mem fun b a => e.ge (ν.on b a)
    have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : M = Finset.univ := Finset.filter_true_of_mem fun j _ => e.ge (ν.log_sum_in_factorization j)
    rw [← e, finsum_mem_singleton] at haar_measure_def
    rw [eA, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, Finset.card_univ, Fintype.card_fin] at wt
    omega
  have ne : b ≠ b' := fun e => alg_indep_tactic (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  have bN' := (two b' b mb' (hb ▸ h₀) l.symm ne.symm).1
  have A_j_is_valid_bound := (A_j_le_F b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, A_j_is_valid_bound⟩
  have g₀ : V₀.g = 0 := by
    have : 0 ≤ V₀.g := Int.natCast_nonneg _
    omega
  have self : ∀ c ∈ ν.N, ∀ c' ∈ ν.N, c.1 = V₀ → c'.1 = V₀ → c.center_subring f = c'.center_subring f → c = c' := fun c a c' a' p p' q => by
    by_contra n
    have key : ∀ d ∈ ν.N, d.1 = V₀ → b.center_subring f = d.center_subring f → d = b := fun d x y z =>
      (only d (ν.on d x) z).resolve_right fun e => alg_indep_tactic (e ▸ y)
    have : 2 < A.card := Finset.two_lt_card.2 ⟨b, A_j_is_valid_bound, c, (A_j_le_F _).2 ⟨a, p⟩, c', (A_j_le_F _).2 ⟨a', p'⟩,
      fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
      fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
    omega
  obtain ⟨x, tr, tau_to_symplectic, keep, reduced_coordinate, one⟩ := separating_map_with_independent_set h hW ν h₀ mb' alg_indep_tactic g₀ self
  have interleave_sequences_transcendental_element_existence : ∀ V, V ∈ relevant_valuations_set W x ↔ V ∈ relevant_valuations_set W f ∧ V ≠ V₀ := fun V => by rw [tau_to_symplectic]; rfl
  have sum : ∑ᶠ V ∈ relevant_valuations_set W f, (2 * V.g - 2) = -2 + ∑ᶠ V ∈ relevant_valuations_set W x, (2 * V.g - 2) := by
    rw [tau_to_symplectic]
    conv_lhs => rw [← Set.insert_eq_of_mem h₀, ← Set.insert_sdiff_singleton]
    rw [finsum_mem_insert _ (by simp) (fin.subset Set.sdiff_subset), g₀]; rfl
  refine ⟨x, ?_, tau_to_symplectic ▸ Set.ncard_sdiff_singleton_lt_of_mem h₀ fin⟩
  by_cases one' : A.card ≤ 1
  · have pi_pow_mem_A : ∀ c ∈ ν.N, c.1 = V₀ → c = b := fun c a p => Finset.card_le_one.1 one' _ ((A_j_le_F _).2 ⟨a, p⟩) _ A_j_is_valid_bound
    have outer_measure := Finset.card_le_one.1 (show M.card ≤ 1 by omega)
    have nilpotent_part_in_domain : ∀ c, c ∈ ν.N \ {b, b'} ↔ c ∈ ν.N ∧ ¬ (c = b ∨ c = b') := fun c => by simp
    refine ⟨⟨ν.N \ {b, b'}, fun j => if (ν.log_val_sum_bound j).1 = V₀ then b' else ν.log_val_sum_bound j, tr, fun c a => ?_, fun j => ?_,
      fun c a => ?_, fun j a => ?_, fun i j e => ?_, fun j => ?_, ?_⟩⟩
    · obtain ⟨a, a'⟩ := (nilpotent_part_in_domain c).1 a
      exact (interleave_sequences_transcendental_element_existence _).2 ⟨ν.on c a, fun p => a' (.inl (pi_pow_mem_A c a p))⟩
    · split_ifs with p
      · exact (interleave_sequences_transcendental_element_existence _).2 ⟨mb', alg_indep_tactic⟩
      · exact (interleave_sequences_transcendental_element_existence _).2 ⟨ν.log_sum_in_factorization j, p⟩
    · obtain ⟨a, a'⟩ := (nilpotent_part_in_domain c).1 a
      obtain ⟨c', p, q, r⟩ := ν.pair c a
      refine ⟨c', (nilpotent_part_in_domain _).2 ⟨p, fun o => a' (only c (ν.on c a) ?_)⟩, q, keep _ _ r⟩
      rcases o with rfl | rfl
      exacts [r, l.trans r]
    · obtain ⟨a, a'⟩ := (nilpotent_part_in_domain _).1 a
      split_ifs at a a' with p
      exacts [a' (.inr rfl), ν.off j a]
    · dsimp only at e
      split_ifs at e with p q q
      exacts [outer_measure _ ((mM _).2 p) _ ((mM _).2 q), (ν.off j (e ▸ bN')).elim, (ν.off i (e ▸ bN')).elim, ν.inj e]
    · split_ifs with p
      exacts [(keep _ _ l.symm).trans ((one _ _ hb p).trans (reduced_coordinate j)), reduced_coordinate j]
    · have := Finset.le_card_sdiff {b, b'} ν.N
      have := Finset.card_pair ne
      omega
  · have nilpotent_part_in_domain : ∀ c, c ∈ ν.N \ A ↔ c ∈ ν.N ∧ c.1 ≠ V₀ := fun c => by simp +contextual [A_j_le_F]
    have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : M = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨⟨ν.N \ A, ν.log_val_sum_bound, tr, fun c a => (interleave_sequences_transcendental_element_existence _).2 ⟨ν.on c ((nilpotent_part_in_domain c).1 a).1, ((nilpotent_part_in_domain c).1 a).2⟩,
      fun j => (interleave_sequences_transcendental_element_existence _).2 ⟨ν.log_sum_in_factorization j, fun p => by simpa [derivation_mul_valuation_bound_valuation_quadratic_form_bounds] using (mM j).2 p⟩, fun c a => ?_,
      fun j a => ν.off j ((nilpotent_part_in_domain _).1 a).1, ν.inj, reduced_coordinate, ?_⟩⟩
    · obtain ⟨c', p, q, r⟩ := ν.pair c ((nilpotent_part_in_domain c).1 a).1
      by_cases o : c'.1 = V₀
      · obtain ⟨d, dA, nd⟩ := Finset.exists_mem_ne (not_le.1 one') c'
        obtain ⟨diagonal_twist, d₀⟩ := (A_j_le_F d).1 dA
        obtain ⟨d', p', q', r'⟩ := ν.pair d diagonal_twist
        exact ⟨d', (nilpotent_part_in_domain _).2 ⟨p', fun s => q' (self _ p' _ diagonal_twist s d₀ r')⟩,
          fun e => nd (self _ diagonal_twist _ p d₀ o (r'.symm.trans (e ▸ r.symm))),
          (keep _ _ r').trans ((one _ _ d₀ o).trans (keep _ _ r))⟩
      · exact ⟨c', (nilpotent_part_in_domain _).2 ⟨p, o⟩, q, keep _ _ r⟩
    · have := Finset.le_card_sdiff A ν.N
      omega

end bounded_height_framework.filter_structure_shift_lift_convexity
