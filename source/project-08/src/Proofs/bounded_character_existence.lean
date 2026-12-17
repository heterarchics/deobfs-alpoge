module

public import Proofs.exponential_weight_pairing

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem power_additivity (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) (n m : ℕ) :
    structure_dominance_transitive_closure (wittPair_on_direct_sum (T.power_2 n) (T.power_2 m)) (Sum.elim y y) (T.power_2 (n + m)) y :=
  (tensor_product_val_eqn_b ..).trans <| structure_dominance_transitive_closure.pullback_finite (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (Val_valid_encoding_pair.ultrafilter_limit_map_single (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [good_tuple_structure_truncated_gauge_approximation.add_params, add_params, good_tuple_structure_truncated_gauge_approximation.power_2, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]

theorem power_one_x (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) : structure_dominance_transitive_closure T y (T.power_2 1) y :=
  structure_dominance_transitive_closure.pullback_finite (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (Val_valid_encoding_pair.ultrafilter_limit_map_single (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [good_tuple_structure_truncated_gauge_approximation.power_2]

theorem tensor_power_nonzero_in_good_family {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.power_2 n ≠ 0 :=
  tensor_pi_nonzero (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : valuation_class_entropy_decomposition_determinant_2 P₀} (h_min_spec : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include h_min_spec hG

theorem existence_bounded_character {J : Type} [Fintype J] (p₀ : P₀) {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → weighted_sum_independence_2 y φ → weighted_sum_partial_trace y φ ((T.power_2 n).weighted_sum_eval_weighted_sum_operations u θ) ≠ 0 →
      F.val (mk_valuation_data_entropy_decomposition_determinant (weighted_sum_partial_trace y φ ((T.power_2 n).weighted_sum_eval_weighted_sum_operations u θ)) (project_from_sum p₀ y)) ≤ n * s) :
    ∃ ψ : entropy_function_axioms (P₀ ⊕ J) B G, ψ.derivation_extension_property_derivation_valuation_extension F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → equivariant_module (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.power_2 n, y⟩, n * s)
  have b : weak_weight_structure F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, tensor_power_nonzero_in_good_family h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, power_additivity T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : structure_dominance_transitive_closure (T.power_2 0) y (trivial_map_with_valuation B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          structure_dominance_transitive_closure.pullback_finite (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [good_tuple_structure_truncated_gauge_approximation.power_2, trivial_map_with_valuation, good_tuple_structure_truncated_gauge_approximation.weighted_sum_const]
        obtain ⟨u, θ, φ, -, -, hle⟩ := valuation_bound_under_marginal_decomposition F p₀ (structure_dominance_transitive_closure.trans H e) hR
        rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, kernel_nonzero, hle⟩ := valuation_bound_under_marginal_decomposition F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ kernel_nonzero)
  obtain ⟨ψ, hψ, hb⟩ := existence_bounded_section p₀ h_min_spec hG b
  exact ⟨ψ, hψ, (valuation_monotone_under_relation ψ (power_one_x T y)).trans ((hb _ ⟨1, rfl⟩ (tensor_power_nonzero_in_good_family h0 1)).trans_eq (by simp [o]))⟩

omit h_min_spec hG in
theorem evaluation_inl_compose (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_sum_partial_trace (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [weighted_sum_partial_trace, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit h_min_spec hG in
theorem power_additivity_product {M' : Type} [Fintype M] [Fintype M'] (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (graded_module_and_diophantine_approximation : B → Finset M) (finset_bound : B → Finset M') :
    structure_dominance_transitive_closure (wittPair_on_direct_sum ((T.power_2 n).weighted_sum_constrain node graded_module_and_diophantine_approximation) ((T.power_2 m).weighted_sum_constrain node finset_bound)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.power_2 (n + m)).weighted_sum_constrain node fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b) (Sum.elim y pos) := by
  refine ((tree_equiv_of_subtree_equiv ..).relation_sum_map_right_compat.trans (tree_equiv_of_subtree_equiv ..).relation_sum_map_compat).trans (structure_dominance_transitive_closure.trans ?_ (tree_equiv_of_subtree_equiv_symm ..))
  refine structure_dominance_transitive_closure.trans ?_ ((power_additivity T y n m).relation_sum_map_right_compat.trans
    ((tensor_product_val_eqn_b ..).trans (equiv_product_of_trees node pos graded_module_and_diophantine_approximation finset_bound).2).relation_sum_map_compat)
  refine structure_dominance_transitive_closure.pullback_finite (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => piSum_of_families (piSum_of_families (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (piSum_of_families (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem existence_bounded_character_product [Nonempty V] {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, bounded_entropy_condition F (T.power_2 n) y node pos (n * s) r) :
    ∃ ψ : entropy_function_axioms P₀ B G, ψ.derivation_extension_property_derivation_valuation_extension F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (graded_module_and_diophantine_approximation : B → Finset M), equivariant_module (P₀ ⊕ Empty) B × ℝ := fun n M _ graded_module_and_diophantine_approximation =>
    (⟨_, _, _, _, (T.power_2 n).weighted_sum_constrain node graded_module_and_diophantine_approximation, y'⟩, n * s + ∑ b, r b * Real.log (graded_module_and_diophantine_approximation b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {graded_module_and_diophantine_approximation : B → Finset M}, (∀ b, (graded_module_and_diophantine_approximation b).Nonempty) →
      (T.power_2 n).weighted_sum_constrain node graded_module_and_diophantine_approximation ≠ 0 := fun n M _ graded_module_and_diophantine_approximation hM =>
    (tree_equiv_of_subtree_equiv_symm _ node graded_module_and_diophantine_approximation y').ne_zero_of_equiv (tensor_product_nonzero_tensors (tensor_power_nonzero_in_good_family h0 n) (node_constraint_indicator_nonzero node hM))
  have b : weak_weight_structure F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (graded_module_and_diophantine_approximation : B → Finset M),
      (∀ b, (graded_module_and_diophantine_approximation b).Nonempty) ∧ w = o n M graded_module_and_diophantine_approximation} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, graded_module_and_diophantine_approximation, hM, rfl⟩ _ ⟨m, M', _, finset_bound, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b,
        fun b => (hM b).product (hM' b), rfl⟩,
        power_additivity_product T _ node _ n m graded_module_and_diophantine_approximation finset_bound, le_of_eq ?_⟩
      have e : ∀ b, Real.log (graded_module_and_diophantine_approximation b ×ˢ finset_bound b).card = Real.log (graded_module_and_diophantine_approximation b).card + Real.log (finset_bound b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, graded_module_and_diophantine_approximation, hM, rfl⟩ R hR H
      have H' : structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B R.T) (Sum.inl ∘ R.y) ((T.power_2 n).weighted_sum_constrain node graded_module_and_diophantine_approximation) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, kernel_nonzero, hle⟩ := valuation_bound_under_marginal_decomposition F p₀ H' hR
      rw [evaluation_inl_compose] at kernel_nonzero hle
      exact hle.trans (h n M graded_module_and_diophantine_approximation u θ kernel_nonzero)
  obtain ⟨ψ, hψ, hb⟩ := existence_bounded_section p₀ h_min_spec hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {graded_module_and_diophantine_approximation : B → Finset M}, (∀ b, (graded_module_and_diophantine_approximation b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (graded_module_and_diophantine_approximation b).card := fun n M _ graded_module_and_diophantine_approximation hM => by
    rw [← pow, ← tensor_product_val_additive ψ (tensor_power_nonzero_in_good_family h0 n) (node_constraint_indicator_nonzero node hM)]
    exact (valuation_monotone_under_relation ψ (tree_equiv_of_subtree_equiv_symm ..)).trans (hb _ ⟨n, M, _, graded_module_and_diophantine_approximation, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.reindex_T Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (graded_module_and_diophantine_approximation := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := nonneg_s ψ (approximation_step_frobenius_approximation_convergence node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (graded_module_and_diophantine_approximation := bool_filter_at_node b) fun b' => ⟨false, by unfold bool_filter_at_node; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [bool_filter_at_node, hb]) (by simp)] at this
    rw [entropy_function_axioms.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (valuation_monotone_under_relation ψ (equiv_singleton_fiber_to_bool_tree node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [bool_filter_at_node]))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
