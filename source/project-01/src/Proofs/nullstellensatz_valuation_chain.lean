import Proofs.gauge_data_framework
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open Filter derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E

theorem main_implication_chain_effective_nullstellensatz_framework : structure_gauge_data → derivation_valuation_decomposition → eventual_property_via_valuation := by
  intro o ce ι K _ _ _ p m y τ π top forall_measurable pi_ne_zero_3 h
  obtain ⟨q, c, z, Ξ, t, h1, h2, h3⟩ := ce ι K p m y τ π forall_measurable h
  obtain ⟨δ, e2⟩ := (o.derivation_axioms_2 ℚ K).2.1 p τ forall_measurable
  have term_inv : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have choice_I2_lower_bound : ∀ (O : ValuationSubring K), ∀ x ∈ O, 1 ≤ O.valuation (inv_or_one x) := fun O x a => by
    unfold inv_or_one
    split_ifs with n
    · exact (map_one _).ge
    exact term_inv O _ (inv_ne_zero n) ((inv_inv x).symm ▸ a)
  have matrix_power : ∀ (O : ValuationSubring K) h, (∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (t h ∘ I) ∈ O) → (∀ u, Ξ h u ∈ O) → ∀ u, 1 ≤ O.valuation (stab_sup_pi τ π (Ξ h) (t h) u) := by
    rintro O h a b (⟨_ | i, I⟩ | u)
    exacts [choice_I2_lower_bound O _ (a 0 I), choice_I2_lower_bound O _ (a i.succ I), choice_I2_lower_bound O _ (b u)]
  have embed_real_vector : ∀ᶠ k in atTop, is_quasi_polarizable_by k y τ π z Ξ t := (o.height_bound_10 Unit _ K c _ _ _ fun O v _ => (h3 O v).imp fun h r k _ => matrix_power O h r.1 (fun u => (r.2 u).1) k).and
    (o.height_bound_10 ι _ K c y _ _ fun O v w => (h3 O v).imp fun h r k => by
      rcases k with k | u
      · exact fun _ => matrix_power O h r.1 (fun u => (r.2 u).1) k
      intro a
      show 1 ≤ O.valuation (cond_one_or_id _ _)
      unfold cond_one_or_id
      split_ifs with n
      · exact (map_one _).ge
      have e := ((r.2 _).2 w).resolve_right (term_inv O _ (fun e => n (by simp [e])) a).not_gt
      rcases u with u | u
      · exact e.ge
      · exact ((map_inv₀ _ _).trans ((congrArg _ e).trans inv_one)).ge)
  have rational_units_to_U_map := fun t => (o.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have root_of_mapped_polynomial := fun l => ((o.sized _ K τ (z l)).2 (isAlgebraic_algebraMap (⟨z l, (h1 l).2⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 δ e2
  filter_upwards [embed_real_vector, eventually_ge_atTop q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => rational_units_to_U_map (π I), eventually_all.2 fun a => rational_units_to_U_map (τ a),
    eventually_all.2 fun l => (rational_units_to_U_map (z l)).and (root_of_mapped_polynomial l), eventually_all.2 fun h => (eventually_all.2 fun u => rational_units_to_U_map (Ξ h u)).and
      (eventually_all.2 fun a => eventually_all.2 fun b => rational_units_to_U_map (t h a b))] with b a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds E
  exact ⟨q, a2, c, a3, m, a_le_t_minus_invR_times_J_with_Q, z, fun l a => δ a (z l), Ξ, t, π, fun P _ w => (forall_measurable.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w,
    pi_ne_zero_3, iterated_double_bound_ackermann_five, fun a => ⟨forall_measurable.ne_zero a, iterate_ack_four_le_ack_six a⟩, fun l => ⟨(h1 l).1, a7 l⟩, fun h => ⟨(iterated_ackermann_bound_galois_descent_iterated_bounds h).1, fun a i => ⟨(iterated_ackermann_bound_galois_descent_iterated_bounds h).2 a i, (h2 h (δ i) a).symm.trans (e2 i a)⟩⟩, a1⟩

end ideal_saturation_main_theorems.C
