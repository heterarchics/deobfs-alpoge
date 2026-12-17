module

public import Proofs.weight_system_pairing_2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem tensor_product_additivity (T : approximation_data_field_sieve_construction B Z W V X) (y : V → P) (n m : ℕ) :
    structure_dominance_transitive_closure (product_of_structures (T.power_2 n) (T.power_2 m)) (Sum.elim y y) (T.power_2 (n + m)) y :=
  (tensor_eval_swap_rev _ _ y).trans <| structure_dominance_transitive_closure.map_down (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    (g := fun a v => Fin.append (a v).1 (a v).2) (fun v a a' H => by simp only [H v rfl])
    fun z w x => by
      simp [approximation_data_field_sieve_construction.of_product, entropy_decomposition_determinant.of_product, approximation_data_field_sieve_construction.power_2, Fin.prod_univ_add, Fin.appendEquiv]

theorem tensor_product_base_case (T : approximation_data_field_sieve_construction B Z W V X) (y : V → P) : structure_dominance_transitive_closure T y (T.power_2 1) y :=
  structure_dominance_transitive_closure.map_down (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w) (g := fun a v _ => a v)
    (fun v a a' H => by simp only [H v rfl]) fun z w x => by simp [approximation_data_field_sieve_construction.power_2]

theorem tensor_power_nonzero {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.power_2 n ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := nonzero_iff_exists_nonzero_value.1 h0
  exact nonzero_iff_exists_nonzero_value.2 ⟨fun b _ => z b, fun b _ => w b, fun v _ => x v,
    by simpa [approximation_data_field_sieve_construction.power_2] using pow_ne_zero n hx⟩

variable {P₀ : Type} {F : valuation_class_entropy_decomposition_determinant_3 P₀} (h_min_spec : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include h_min_spec hG

theorem existence_of_bounded_character {J : Type} [Fintype J] (p₀ : P₀) {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → weighted_sum_independence_2 y φ → weighted_sum_partial_trace y φ ((T.power_2 n).loc_product_form_transfer u θ) ≠ 0 →
      F.val (mk_problem_instance (weighted_sum_partial_trace y φ ((T.power_2 n).loc_product_form_transfer u θ)) (project_from_sum p₀ y)) ≤ n * s) :
    ∃ ψ : entropy_function_axioms (P₀ ⊕ J) B G, ψ.entropy_compatibility F id Sum.inl ∧ ψ.val T y ≤ s := by
  let 𝒲 : Set (equivariant_module (P₀ ⊕ J) B × ℝ) := Set.range fun n : ℕ =>
    (⟨_, _, _, _, T.power_2 n, y⟩, n * s)
  have hB : weak_weight_structure F 𝒲 := by
    refine ⟨⟨_, ⟨0, rfl⟩, tensor_power_nonzero h0 0, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨_, ⟨n + m, rfl⟩, tensor_product_additivity T y n m, le_of_eq (by push_cast; ring)⟩
    · rintro _ ⟨n, rfl⟩ R hR hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : structure_dominance_transitive_closure (T.power_2 0) y (trivial_map_with_valuation B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          structure_dominance_transitive_closure.map_down (Equiv.ofUnique _ _) (fun _ => ()) (g := fun _ e => e.elim)
            (fun v => v.elim) fun _ _ _ => by simp [approximation_data_field_sieve_construction.power_2, trivial_map_with_valuation, approximation_data_field_sieve_construction.weighted_sum_const]
        obtain ⟨u, θ, φ, -, -, hR'⟩ := valuation_bound_via_transform F p₀ (structure_dominance_transitive_closure.trans hle h1) hR
        exact hR'.trans ((F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u => u.elim).le.trans (by simp))
      · obtain ⟨u, θ, φ, hφ, kernel_nonzero_2, hR'⟩ := valuation_bound_via_transform F p₀ hle hR
        exact hR'.trans (h n u θ φ hn hφ kernel_nonzero_2)
  obtain ⟨ψ, hψ, hb⟩ := rep_ratfunc_extension p₀ h_min_spec hG hB
  exact ⟨ψ, hψ, (val_monotone_under_morphism ψ (tensor_product_base_case T y)).trans (by simpa using hb _ ⟨1, rfl⟩ (tensor_power_nonzero h0 1))⟩

omit h_min_spec hG in
theorem pairing_inl_simplification (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_sum_partial_trace (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [weighted_sum_partial_trace, Fintype.sum_eq_single x fun x' hx' => if_neg fun H => hx' (funext fun v => H v rfl),
    if_pos fun _ _ => rfl]
  simp

omit h_min_spec hG in
theorem product_decomposition_of_iterate {M' : Type} [Fintype M] [Fintype M'] (T : approximation_data_field_sieve_construction B Z W V X) (y : V → P)
    (node : A → B) (pos : A → P) (n m : ℕ) (graded_module_and_diophantine_approximation : B → Finset M) (finset_bound : B → Finset M') :
    structure_dominance_transitive_closure (product_of_structures ((T.power_2 n).weighted_sum_constrain node graded_module_and_diophantine_approximation) ((T.power_2 m).weighted_sum_constrain node finset_bound))
      (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.power_2 (n + m)).weighted_sum_constrain node fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b) (Sum.elim y pos) := by
  refine (((tree_extend_leq_original _ node graded_module_and_diophantine_approximation _).loc_sum_type_fintype_inclusion.trans
    (tree_extend_leq_original _ node finset_bound _).loc_sum_type_inclusion).trans
    (structure_dominance_transitive_closure.map_down (.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
      (g := fun x => fin_sum_concat (fin_sum_concat (fun v => x (.inl (.inl v))) fun v => x (.inr (.inl v)))
        (fin_sum_concat (fun a => x (.inl (.inr a))) fun a => x (.inr (.inr a)))) (fun p x x' H => ?_)
      fun z w x => ?_)).trans ((tensor_product_additivity T y n m).loc_sum_type_fintype_inclusion.trans
      ((((tensor_eval_swap_rev _ _ pos).trans (tree_assignment_product_equivalence node pos graded_module_and_diophantine_approximation finset_bound).2).loc_sum_type_inclusion).trans
        (tree_original_leq_extend _ node _ _)))
  · rcases p with (v | v) | (v | v)
    exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl,
      H (.inr (.inr v)) rfl]
  · simp only [product_of_structures, equiv_prod, inl_2, inr_2, Equiv.prodProdProdComm_apply]
    exact mul_mul_mul_comm ..

theorem existence_of_bounding_functional [Nonempty V] {T : approximation_data_field_sieve_construction B Z W V X} (h0 : T ≠ 0) (y : V → P₀)
    (node : A → B) (pos : A → P₀) (s : ℝ) (r : B → ℝ)
    (h : ∀ n : ℕ, bounded_entropy_condition F (T.power_2 n) y node pos (n * s) r) :
    ∃ ψ : entropy_function_axioms P₀ B G, ψ.entropy_compatibility F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  have kernel_nonzero_2 : ∀ n (M : Type) [Fintype M] (graded_module_and_diophantine_approximation : B → Finset M), (∀ b, (graded_module_and_diophantine_approximation b).Nonempty) →
      (T.power_2 n).weighted_sum_constrain node graded_module_and_diophantine_approximation ≠ 0 := fun n M _ graded_module_and_diophantine_approximation hM =>
    (tree_original_leq_extend _ _ _ (Sum.elim y pos)).equiv_nonzero_T
      (product_structure_nonzero (tensor_power_nonzero h0 n) (tree_assignment_nonzero_when_nonempty node hM))
  let 𝒲 : Set (equivariant_module (P₀ ⊕ Empty) B × ℝ) := {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M)
    (graded_module_and_diophantine_approximation : B → Finset M), (∀ b, (graded_module_and_diophantine_approximation b).Nonempty) ∧ w = (⟨_, _, _, _, (T.power_2 n).weighted_sum_constrain node graded_module_and_diophantine_approximation,
      Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)⟩, n * s + ∑ b, r b * Real.log (graded_module_and_diophantine_approximation b).card)}
  have hB : weak_weight_structure F 𝒲 := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩,
      kernel_nonzero_2 0 Unit _ fun _ => univ_nonempty, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, graded_module_and_diophantine_approximation, hM, rfl⟩ _ ⟨m, M', _, finset_bound, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => graded_module_and_diophantine_approximation b ×ˢ finset_bound b,
        fun b => (hM b).product (hM' b), rfl⟩, product_decomposition_of_iterate T _ node _ n m graded_module_and_diophantine_approximation finset_bound, le_of_eq ?_⟩
      have hl : ∀ b, Real.log (graded_module_and_diophantine_approximation b ×ˢ finset_bound b).card =
          Real.log (graded_module_and_diophantine_approximation b).card + Real.log (finset_bound b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (by exact_mod_cast (hM b).card_pos.ne')
          (by exact_mod_cast (hM' b).card_pos.ne')]
      simp only [hl, mul_add, sum_add_distrib]
      push_cast
      ring
    · rintro _ ⟨n, M, _, graded_module_and_diophantine_approximation, hM, rfl⟩ R hR hle
      rw [← Sum.comp_elim] at hle
      obtain ⟨u, θ, φ, -, hne', hR'⟩ := valuation_bound_via_transform F p₀ hle hR
      rw [pairing_inl_simplification] at hne' hR'
      exact hR'.trans (h n M graded_module_and_diophantine_approximation u θ hne')
  obtain ⟨ψ, hψ, hb⟩ := rep_ratfunc_extension p₀ h_min_spec hG hB
  have key : ∀ (n : ℕ) (M : Type) [Fintype M] (graded_module_and_diophantine_approximation : B → Finset M), (∀ b, (graded_module_and_diophantine_approximation b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (approximation_step_frobenius_approximation_convergence node graded_module_and_diophantine_approximation) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (graded_module_and_diophantine_approximation b).card := by
    intro n M _ graded_module_and_diophantine_approximation hM
    have := hb _ ⟨n, M, inferInstance, graded_module_and_diophantine_approximation, hM, rfl⟩ (kernel_nonzero_2 n M graded_module_and_diophantine_approximation hM)
    rwa [val_eq_under_mutual_morphism ψ (tree_extend_leq_original _ _ _ _) (tree_original_leq_extend _ _ _ _),
      tensor_val_additive ψ (tensor_power_nonzero h0 n) (tree_assignment_nonzero_when_nonempty node hM), pow ψ] at this
  refine ⟨ψ.preimage_2 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := key 1 Unit (fun _ => univ) fun _ => univ_nonempty
    simp at this
    exact (le_add_of_nonneg_right (s_nonneg ψ _ _)).trans this
  · have hs : ∑ b', r b' * Real.log (bool_filter_at_node b b').card = r b * Real.log 2 := by
      rw [Fintype.sum_eq_single b fun b' hb' => by simp [bool_filter_at_node, hb']]
      simp [bool_filter_at_node]
    have := key 0 Bool (bool_filter_at_node b) fun b' => by by_cases hb : b' = b <;> simp [bool_filter_at_node, hb]
    simp only [hs, Nat.cast_zero, zero_mul, zero_add] at this
    rw [entropy_function_axioms.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (val_monotone_under_morphism ψ (fiber_leq_singleton_indicator node _ b)).trans this

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
