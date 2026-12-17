import Proofs.cocycle_weight_differences

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

section
variable {d : ℕ}

private def alternating_pair_list (p q : Fin d) (k : ℕ) : List (Fin d) := (List.replicate k [p, q]).flatten

private lemma alternating_pair_list_distinct {p q : Fin d} (h : p ≠ q) (k : ℕ) :
    valuation_compatibility_lattice_reduction_main (alternating_pair_list p q k) ∧ valuation_compatibility_lattice_reduction_main (q :: alternating_pair_list p q k) := by
  induction k with
  | zero => exact ⟨List.IsChain.nil, List.IsChain.singleton _⟩
  | succ k ih =>
    have hs : alternating_pair_list p q (k + 1) = p :: q :: alternating_pair_list p q k := by
      simp [alternating_pair_list, List.replicate_succ]
    have h1 : valuation_compatibility_lattice_reduction_main (p :: q :: alternating_pair_list p q k) := List.IsChain.cons_cons h ih.2
    rw [hs]
    exact ⟨h1, List.IsChain.cons_cons (Ne.symm h) h1⟩

private lemma alternating_pair_product_value (p q : Fin d) (k : ℕ) :
    product_eval (alternating_pair_list p q k) = (gen p * gen q) ^ k := by
  induction k with
  | zero => simp [alternating_pair_list, product_eval]
  | succ k ih =>
    rw [pow_succ', ← ih]
    simp [alternating_pair_list, product_eval, List.replicate_succ, mul_assoc]

private lemma gen_product_not_finite_order (bounded_integer_matrix_span : rigidity_property) {p q : Fin d} (h : p ≠ q) :
    ¬IsOfFinOrder (gen p * gen q) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, from_membership⟩
  have hl := (bounded_integer_matrix_span d 1).unique ⟨(alternating_pair_list_distinct h k).1, (alternating_pair_product_value p q k).trans from_membership⟩
    ⟨List.IsChain.nil, by simp [product_eval]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [alternating_pair_list, List.replicate_succ] at hl

end

theorem main_conclusion_diagonal_pair_obstruction : hypothesis_bundle_implies_diagonal_pair_obstruction := by
  intro feasible_set_def d V _ _ ε S v p hp q hq hpq hεp h_eventually_nhds nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have W := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2 d V ε v
  have hgen : ∀ i, ε i = s(v, v) → transport_vertex ε v (gen i) = v ∧ minimal_poly_product ε v (gen i) = gen i := by
    intro i hi
    rw [(W.2.2.2.1 i).1, (W.2.2.2.1 i).2, hi]
    simp [group_cocycle_and_valuation_axioms.rmk_dual]
  set x : Order.involution_group (d + 2) := gen p * gen q with hx
  have hxv : transport_vertex ε v x = v ∧ minimal_poly_product ε v x = x := by
    rw [hx, ((W.2.2.2.2 (gen p)).1 (gen q)).1, ((W.2.2.2.2 (gen p)).1 (gen q)).2, (hgen p hεp).1,
      (hgen p hεp).2, (hgen q h_eventually_nhds).1, (hgen q h_eventually_nhds).2]
    exact ⟨rfl, rfl⟩
  have house_pow_le_pow_house : ∀ k : ℕ, transport_vertex ε v (x ^ k) = v ∧ minimal_poly_product ε v (x ^ k) = x ^ k := by
    intro k
    induction k with
    | zero => simp [W.2.1, W.2.2.1]
    | succ k ih =>
      rw [pow_succ, ((W.2.2.2.2 (x ^ k)).1 x).1, ((W.2.2.2.2 (x ^ k)).1 x).2, ih.1, ih.2, hxv.1, hxv.2]
      exact ⟨rfl, rfl⟩
  have hxS : x ∈ sub_2 S :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨p, hp, rfl⟩) (Subgroup.subset_closure ⟨q, hq, rfl⟩)
  obtain ⟨N, hN, hN1⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have norm_times_unit : transport_vertex ε v (involution_of_finset S ^ N) = v := by
    rw [← (W.2.2.2.2 (involution_of_finset S ^ N)).2.1, hN1, W.2.1]
  set f : ℤ → Order.involution_group (d + 2) := fun n => minimal_poly_product ε v (involution_of_finset S ^ n) with hf
  have hper : Function.Periodic f N := by
    intro n
    simp only [hf]
    rw [add_comm n, zpow_add, zpow_natCast, ((W.2.2.2.2 (involution_of_finset S ^ N)).1 _).2, hN1, norm_times_unit, one_mul]
  have hsub : Set.range (fun k : ℕ => x ^ k) ⊆ f '' Set.Ico 0 N := by
    rintro _ ⟨k, rfl⟩
    have hoff : ¬twisted_all_steps_in_complement ε S v (x ^ k) := fun hoff =>
      ((feasible_set_def.chain d V ε S v).2 (x ^ k) (Subgroup.pow_mem _ hxS k) hoff).1 ⟨N, hN, hN1⟩
    simp only [twisted_all_steps_in_complement, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    obtain ⟨m, hm, hfm⟩ := hper.exists_mem_Ico₀ (by exact_mod_cast hN) n
    exact ⟨m, hm, by rw [← hfm, hf]; simp only; rw [← hn, (house_pow_le_pow_house k).2]⟩
  have hinj : Function.Injective fun k : ℕ => x ^ k :=
    injective_pow_iff_not_isOfFinOrder.2 (gen_product_not_finite_order feasible_set_def.normalForm hpq)
  exact Set.infinite_range_of_injective hinj (((Set.finite_Ico 0 (N : ℤ)).image f).subset hsub)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
