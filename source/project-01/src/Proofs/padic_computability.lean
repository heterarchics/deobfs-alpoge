import Proofs.padic_norm_cover_existence
import Proofs.padic_norm_computability

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec number_field_discriminant_height_bounds number_field_discriminant_height_bounds.prime_ideal_containment_set

theorem padic_membership_iff {b : ℕ} {δ u : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic} {l : List galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic} (h : ∀ z ∈ l, z / u ∈ noncontracting_embedding b) :
    padic_norm_dominance_matrix_quadratic_forms_2 δ u {z | z ∈ l} ↔ δ = 0 ∨ (∃ z ∈ l, ¬ z = 0) ∧ (u = 0 ∨ ∀ p ∈ List.range (b + 1),
      ¬ ∃ (_ : Fact p.Prime) (ι : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), ‖ι δ‖ = 1 ∧ ∀ z ∈ l, ‖ι (z / u)‖ < 1) := by
  have key {p} [Fact p.Prime] (ι : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (u₀ : u ≠ 0) (z) :
      1 ≤ ‖ι (z / u)‖ ↔ ‖ι u‖ ≤ ‖ι z‖ := by
    rw [map_div₀, norm_div, one_le_div (norm_pos_iff.2 ((map_ne_zero ι).2 u₀))]
  obtain rfl | δ₀ := eq_or_ne δ 0
  · exact iff_of_true (fun p _ ι e => by simp at e) (.inl rfl)
  rw [or_iff_right δ₀]
  refine ⟨fun d => ⟨?_, or_iff_not_imp_left.2 fun u₀ p _ ⟨_, ι, e, k⟩ => ?_⟩, fun ⟨⟨z, hz, z₀⟩, d⟩ p _ ι e => ?_⟩
  · obtain ⟨c, hc⟩ := recursively_enumerable_predicates_2.finite_set_of_algebraic_elements [δ, δ⁻¹]
    obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (c + 1)
    have := Fact.mk pr
    have := AlgebraicClosure.isAlgebraic ℚ
    let ι : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p := (IsAlgClosed.lift : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] PadicAlgCl p)
    have h₁ := padic_norm_lower_bound_matrix_quadratic_forms ι (hc δ (by simp)) δ₀ hp
    have h₂ := padic_norm_lower_bound_matrix_quadratic_forms ι (hc δ⁻¹ (by simp)) (inv_ne_zero δ₀) hp
    rw [map_inv₀, norm_inv, one_le_inv₀ (zero_lt_one.trans_le h₁)] at h₂
    exact (d p ι (h₂.antisymm h₁)).imp fun z k => ⟨k.1, k.2.1⟩
  · obtain ⟨z, hz, -, le⟩ := d p ι e
    exact (k z hz).not_ge ((key ι u₀ z).2 le)
  obtain rfl | u₀ := eq_or_ne u 0
  · exact ⟨z, hz, z₀, by simp⟩
  obtain lt | le := lt_or_ge b p
  · exact ⟨z, hz, z₀, (key ι u₀ z).1 (padic_norm_lower_bound_matrix_quadratic_forms ι (h z hz) (div_ne_zero z₀ u₀) lt)⟩
  by_contra! o
  refine d.resolve_left u₀ p (List.mem_range.2 (by omega)) ⟨_, ι, e, fun w hw => ?_⟩
  obtain rfl | w₀ := eq_or_ne w 0
  · simp
  · exact not_le.1 (mt (key ι u₀ w).1 (o w hw w₀).not_ge)

theorem padic_existence_computable [Primcodable galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] :
    ComputablePred fun x : ℕ × galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × List galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic =>
      ∃ (_ : Fact x.1.Prime) (ι : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl x.1), ‖ι x.2.1‖ = 1 ∧ ∀ z ∈ x.2.2, ‖ι z‖ < 1 := by
  obtain ⟨S, s₁, s₂⟩ := galois_stable_sets_ring_automorphisms.computable_sublist_and_membership
  have r : Computable fun a : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × List galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic => a.1 :: a.1⁻¹ :: a.2 := by fun_prop
  have D := padic_minpoly_degree_norm_bound.comp
    (g := fun y : (galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × List galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ => ((S (y.1.1 :: y.1.1⁻¹ :: y.1.2)).2, 0))
    ((Computable.snd.comp (s₁.comp (r.comp .fst))).pair (.const 0)) (l := fun y => [y.2]) (by fun_prop)
  refine (computable_enumeration_algebraic_closure.computable_predicate_via_list prime_witness_computable_instance list_aut_equiv_computable_pred_main
    ((D.index (g := fun a => (a, 0)) (by fun_prop)).holds_for_neg.holds_for_and ((D.index (g := fun a => (a, 1)) (by fun_prop)).holds_for_neg.holds_for_and
      (arith_formula_definable.forall_nat_bounded (n := fun a => a.2.length)
        (D.index (g := fun y : (galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × List galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ => (y.1, y.2 + 2)) (by fun_prop)) (by fun_prop))))
    r).of_eq fun x => exists₂_congr fun _ ι => ?_
  have deg : ∀ z ∈ x.2.1 :: x.2.1⁻¹ :: x.2.2,
      (minpoly ℚ_[x.1] (ι z)).natDegree ≤ (S (x.2.1 :: x.2.1⁻¹ :: x.2.2)).2 :=
    fun z hz => minpoly_degree_bounded ι (((s₂ _).2 _).1 ((s₂ _).1 _ hz))
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, List.forall_mem_iff_getElem]
  rw [and_iff_right (deg _ (by simp)), and_iff_right (deg _ (by simp)), ← and_assoc]
  refine and_congr ?_ (forall₂_congr fun i hi => ?_)
  · rw [not_lt, not_lt, map_inv₀, norm_inv]
    refine ⟨fun k => le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le k.1)).1 k.2) k.1, fun k => ?_⟩
    simp [k]
  · rw [List.getD_eq_getElem _ _ hi]
    exact and_iff_right (deg _ (by simp))

theorem padic_set_membership_computable [Primcodable galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] :
    ComputablePred fun x : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × List galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic => padic_norm_dominance_matrix_quadratic_forms_2 x.1 x.2.1 {z | z ∈ x.2.2} := by
  obtain ⟨S, s₁, s₂⟩ := galois_stable_sets_ring_automorphisms.computable_sublist_and_membership
  have r : Computable fun x : galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic × List galois_stabilizer_spec.algebraic_closure_Q_galois_stabilizer_arithmetic => x.2.2.map (· / x.2.1) := by fun_prop
  refine ComputablePred.of_eq ?_ fun x => (padic_membership_iff (b := (S (x.2.2.map (· / x.2.1))).2) fun z hz =>
    ((s₂ _).2 _).1 ((s₂ _).1 _ (List.mem_map_of_mem hz))).symm
  refine computable_pred_or_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 .fst (.const 0)) (computable_pred_and_computable_function_closure_5 (computable_pred_exists_mem_list_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 .snd (.const 0)).not (by fun_prop))
    (computable_pred_or_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (by fun_prop) (.const 0))
      (computable_pred_forall_mem_list_computable_function_closure_5 (ComputablePred.not ?_) (computable_list_range_computable_function_closure_5 (add (Computable.snd.comp (s₁.comp r)) (.const 1))))))
  exact (computable_pred_comp_computable_function_closure_5 padic_existence_computable
    (Computable.snd.pair ((Computable.fst.comp .fst).pair (r.comp .fst)))).of_eq fun x => by
      simp only [List.forall_mem_map]

end matrix_quadratic_forms_2
