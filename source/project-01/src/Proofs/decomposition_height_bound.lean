import Proofs.bounded_coeff_dependence

namespace derivation_frame_existence.primcodable_structure
open Filter

theorem decomposition_to_height_bound_implication : conditions → valuation_ring_approximation_computable_height_bounds_4 → pair_with_step_bound → height_bound_adjoin_top := by
  intro sz cc ce ι K _ _ _ p m y τ f top forall_measurable pair_zero_eq_eq h
  obtain ⟨c, u, ξ, D, h1, h2⟩ := ce ι K p m y τ f forall_measurable h
  have q := fun t => (sz ι K y t).1 (top.ge IntermediateField.mem_top)
  have term_inv : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have on : ∀ k : Option (Fin p), k.elim 1 τ ≠ 0 ∧ ∃ i, one_2 τ i = k.elim 1 τ := fun k => by
    cases k with
    | none => exact ⟨one_ne_zero, 0, rfl⟩
    | some a => exact ⟨forall_measurable.ne_zero a, a.succ, rfl⟩
  have c1 := cc Unit (Option (Fin p)) K c (fun _ => 0) (fun j i => to_matrix (u j) (fun a i => D j a (u j i)) ^ m / f / i.elim 1 τ) (fun _ _ => 0) fun O o _ =>
    (h2 O o).imp fun j r k _ => by
      obtain ⟨n, i, e⟩ := on k
      refine term_inv O _ (div_ne_zero (div_ne_zero (pow_ne_zero _ (h1 j).2.1) pair_zero_eq_eq) n) ?_
      have := mul_mem (r.2.1 i) (pow_mem r.1 m)
      rwa [e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero m (h1 j).1), ← inv_div, ← div_div] at this
  have c2 := cc ι (Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)) K c y (fun j => sigma_tendsto_at_top ((to_matrix (u j) (fun a i => D j a (u j i)) * ξ j) ^ m / f) τ (u j) (ξ j))
    (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) fun O o z => (h2 O o).imp fun j r k a => by
      rcases k with k | k
      · obtain ⟨n, i, e⟩ := on k
        refine term_inv O _ (div_ne_zero (div_ne_zero (pow_ne_zero _ (mul_ne_zero (h1 j).2.1 (h1 j).1)) pair_zero_eq_eq) n) ?_
        have := r.2.1 i
        rwa [e, ← inv_div, ← div_div] at this
      have w := (r.2.2 z).resolve_left (term_inv O _ (h1 j).1 a).not_gt
      rcases k with _ | i | i
      · exact term_inv O _ (inv_ne_zero (h1 j).1) ((inv_inv (ξ j)).symm ▸ r.1)
      · exact (w i).ge
      · exact ((map_inv₀ O.valuation (u j i)).trans ((congrArg _ (w i)).trans inv_one)).ge
  have root_of_mapped_polynomial := fun j i => ((sz (Fin p) K τ (u j i)).2 (isAlgebraic_algebraMap (⟨u j i, (h1 j).2.2.2 i⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 (D j) (h1 j).2.2.1
  filter_upwards [c1, c2, eventually_ge_atTop c, eventually_ge_atTop m, q f, eventually_all.2 fun a => q (τ a),
    eventually_all.2 fun j => (q (ξ j)).and (eventually_all.2 fun i => (q (u j i)).and (root_of_mapped_polynomial j i))] with b a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 E
  exact ⟨c, a3, m, a_le_t_minus_invR_times_J_with_Q, u, fun j a i => D j a (u j i), ξ, f,
    fun P _ z => (forall_measurable.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P z, pair_zero_eq_eq, iterated_double_bound_ackermann_five, fun a => ⟨forall_measurable.ne_zero a, iterate_ack_four_le_ack_six a⟩,
    fun j => ⟨(h1 j).1, (h1 j).2.1, a7 j⟩, a1, a2⟩

end derivation_frame_existence.primcodable_structure
