import Proofs.equiv_polynomial_axioms
import Proofs.nonsingular_submatrix_transfer

set_option autoImplicit false
noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.E.span_generation_transfer
variable {N n d a b : ℕ} {k J J' : Type} [Field k] [Fintype J] [Fintype J'] {G : J → exponential_map_posdef N k} {G' : J' → exponential_map_posdef N k}
omit [Fintype J] [Fintype J'] in
theorem gen_monotone_span (e : Submodule.span k (Set.range G') ≤ Submodule.span k (Set.range G)) : gen G' ≤ gen G :=
  Ideal.span_le.2 fun _ hf => Submodule.span_subset_span k (exponential_map_posdef N k) _ (e (Submodule.subset_span hf))
theorem gen_transfer_equal_span (o : auxiliary_data_spectral_sl2_analytic) (e : Submodule.span k (Set.range G') = Submodule.span k (Set.range G)) (hG : ∀ j, (G' j).IsHomogeneous d) (h : full_structural_property n d a b G) : full_structural_property n d a b G' := by
  have g : gen G' = gen G := le_antisymm (gen_monotone_span e.le) (gen_monotone_span e.ge)
  refine ⟨⟨hG, (o.smooth N _ k J J' G G' 1 (g.trans (o.move N k _ 1).1.symm)).2 h.1.2.1, ?_⟩, ?_⟩
  · rw [g]
    exact h.1.2.2
  · rw [g, e]
    exact h.2
end ideal_saturation_main_theorems.E.span_generation_transfer

namespace ideal_saturation_main_theorems.E
open span_generation_transfer
theorem seven_hypotheses_implication_chain : auxiliary_data_spectral_sl2_analytic → environment_bundle → is_prime_variety → bounded_by_iterate_transcendence_lift_instances → nondegenerate_implies_isolated_zero → span_characterization_alg_closed_main_implication_chain_5_2 → bounded_degree_equiv_alg_closed → complex_equivalence_condition := by
  intro o _ join_adjoin_refinement tag_of h_tag_2 h_irreducible_monic intro_hyp_5 s N n d a b G hG
  obtain ⟨p1, p2, main_composite_result_height_bounds, primrec2_pair_fst, -⟩ := o.matrix_determinant_polynomial_ideal_saturation_main_theorems s N d ℂ G hG
  have le : Submodule.span ℂ (Set.range (logHeight_sum_bound d (matrix_determinant_polynomial_ideal_saturation_main_theorems G))) ≤ Submodule.span ℂ (Set.range G) := Submodule.span_le.2 (Set.range_subset_iff.2 main_composite_result_height_bounds)
  have eq : matrix_determinant_polynomial_ideal_saturation_main_theorems G ≠ 0 → Submodule.span ℂ (Set.range (logHeight_sum_bound d (matrix_determinant_polynomial_ideal_saturation_main_theorems G))) = Submodule.span ℂ (Set.range G) := fun h => by
    obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h
    exact le_antisymm le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff _ hα).1 (primrec2_pair_fst α j)))
  have relation_compose := (o.matrix_substitution_polynomial s N ℂ (matrix_determinant_polynomial_ideal_saturation_main_theorems G)).2.2.2.2.2.2.1
  constructor
  · intro holds_commutation_under_algebra_map e
    obtain ⟨⟨-, sum_is_type_fn, e₀, γ, cn⟩, nm⟩ := gen_transfer_equal_span o (eq holds_commutation_under_algebra_map.ne).symm hG holds_commutation_under_algebra_map.nice
    have ex_mem_degree_sum := join_adjoin_refinement s N n d a b ℂ _ holds_commutation_under_algebra_map
    rw [witt_ideal, le_antisymm (gen_monotone_span le) (gen_monotone_span (eq holds_commutation_under_algebra_map.ne).ge)] at ex_mem_degree_sum
    obtain ⟨x, hx⟩ : ∃ x, is_pull_family (gen G) (RingHom.id ℂ) x := by
      by_contra hn
      obtain ⟨α, hα⟩ := support_nonempty.2 holds_commutation_under_algebra_map.ne
      have := (Finset.mem_filter.1 (holds_commutation_under_algebra_map.additive_map_vanishes_on_closure hα)).2 0
      obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne holds_commutation_under_algebra_map.pos.ne')
      exact one_ne_zero (congrFun (nm.1 ℂ (RingHom.id ℂ) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
    obtain ⟨w, -, li, -⟩ := cn.2 ℂ _ x hx.1 hx.2
    have nN : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
    refine ⟨⟨holds_commutation_under_algebra_map.pos, nN⟩, hG, fun Y z => ?_, (h_tag_2 N d ℂ _ G hG _).1 sum_is_type_fn e, (h_irreducible_monic N d ℂ _ G hG _ sum_is_type_fn).2 nm e,
      fun h => (intro_hyp_5 N d ℂ _ G hG n a b e nN sum_is_type_fn).2 (tag_of N n d a b ℂ _ G hG ex_mem_degree_sum e fun l => ?_)⟩
    · obtain ⟨I, hI⟩ := holds_commutation_under_algebra_map.trans
      have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => Y r.1 r.2) (funext fun q => (relation_compose Y I q).symm.trans (by rw [z]; rfl))
      exact Matrix.ext fun i j => congrFun this (i, j)
    · obtain ⟨q, -, hq⟩ := h l
      rw [hq]
      exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h
    obtain ⟨⟨d0, nN⟩, -, inj, -⟩ := h 0
    have ne : matrix_determinant_polynomial_ideal_saturation_main_theorems G ≠ 0 := fun z => by
      have := congrFun (congrFun (inj 1 (by rw [z]; simp [matrix_differential_operator_ideal_saturation_main_theorems])) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this
    have sum_is_type_fn := (h_tag_2 N d ℂ _ G hG _).2 fun e => (h e).2.2.2.1
    have hs : ∀ j, (extended_generator_family (N - (n + 1)) G j).IsHomogeneous (Sum.elim (fun _ => d) (fun _ => (N - (n + 1)) * (d - 1)) j) :=
      Sum.forall.2 ⟨hG, fun u => (o.gen N ℂ _ G).2.2.1 d _ hG u.1 u.2⟩
    obtain ⟨u, e, u0, hu⟩ := o.factorial_from_nonvanishing N ℂ _ ℂ (extended_generator_family (N - (n + 1)) G) _ (RingHom.id ℂ) hs fun K _ ψ x hx => by
      have z := (((o.gen N ℂ _ (extended_generator_family (N - (n + 1)) G)).1 K _ x).1.1 hx).2
      obtain ⟨ι, κ, g, -, g2⟩ := sum_is_type_fn K _ x (((o.gen N ℂ _ G).1 K _ x).1.2 ⟨hx.1, fun j => z (.inl j)⟩)
      exact g2 ((eval₂_mul _ _).trans (mul_eq_zero_of_right _ (z (.inr (ι, κ)))))
    have cn := (intro_hyp_5 N d ℂ _ G hG n a b e nN sum_is_type_fn).1 ((h e).2.2.2.2.2 fun l => by
      have m := Ideal.mul_mem_left _ (C u⁻¹) (hu l)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (show u ≠ 0 from u0), map_one, one_mul] at m
      obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := ((o.gen N ℂ _ (extended_generator_family (N - (n + 1)) G)).2.1 _ hs).2.2 _ m e (isHomogeneous_X_pow l e)
      exact ⟨q, fun j => ⟨(field_extension_valuation_closure j).1.totalDegree_le.trans (Nat.sub_le _ _), fun _ => trivial⟩, existence_of_t_and_pi⟩)
    refine ⟨d0, ne, p1, p2, ?_, gen_transfer_equal_span o (eq ne) (((o.logHeight_sum_bound s N d).2 ℂ _ p1).1) ⟨⟨hG, sum_is_type_fn, e, cn⟩, (h_irreducible_monic N d ℂ _ G hG _ sum_is_type_fn).1 fun e => (h e).2.2.2.2.1⟩, ?_⟩
    · rw [eq ne]
      exact (finrank_range_le_card G).trans_eq (Fintype.card_fin _)
    · refine row_at_label (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) (matrix_determinant_polynomial_ideal_saturation_main_theorems G)).coeff α) fun y hy => funext fun r => ?_
      exact congrFun (congrFun (inj (.of fun i j => y (i, j)) (MvPolynomial.ext _ _ fun α => (relation_compose _ (fun _ => α) r).trans (hy α))) r.1) r.2
end ideal_saturation_main_theorems.E
