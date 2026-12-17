module
public import Proofs.frobenius_twist_valuation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.witt_vector_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem bounded_height_framework.V.number_field_p_adic_transfer
  bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership

def witt_vector_system_def (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    main_hypothesis_structure_valuation_geometric_conditions_2 p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (computable_with_exp_bound K fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => n) K (l, q.2))
    (constraint_polynomial_system_number_field_p_adic_transfer (den q.2) (num q.2) e u a E mon q.1)

def left_inclusion_with_index {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → variable_index_type_number_field_p_adic_transfer α β μ × Fin d :=
  fun l => (.inl l, i)

theorem left_inclusion_injective {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (left_inclusion_with_index (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem numerator_relation_in_ideal (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K
             (rename (fun l => (l, q.2))
                 (map (frobenius_iterate_composed_with_constant_coeff K m) (constraint_polynomial_system_number_field_p_adic_transfer (den q.2) (num q.2) e u a E mon q.1))) ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k (witt_vector_system_def p K (m + 1) den num e u a E mon) := by
  have he : (witt_vector_system_def p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (frobenius_iterate_composed_with_constant_coeff K m) (constraint_polynomial_system_number_field_p_adic_transfer (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← frobenius_iterate_composed_constant_coeff_eval]
    exact eval2_commutes_with_frobenius_rename m (fun l => (l, q.2)) _
  rw [← he]
  exact coeff_power_membership_frobenius_twist_valuation_ideal_membership m _ k q hk

theorem denominator_relation_in_ideal (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
             map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
               map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K
                 (rename (fun l => left_inclusion_with_index (μ := μ) i (Sum.inl l)) (map (frobenius_iterate_composed_with_constant_coeff K m) (den i))) ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k (witt_vector_system_def p K (m + 1) den num e u a E mon) := by
  have h := numerator_relation_in_ideal den num e u a E mon m k hk (.inr (.inl false), i)
  simpa only [constraint_polynomial_system_number_field_p_adic_transfer, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, left_inclusion_with_index] using h

theorem power_relation_in_ideal (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
             map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
               map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k (witt_vector_system_def p K (m + 1) den num e u a E mon) := by
  have h := numerator_relation_in_ideal den num e u a E mon m k hk (.inr (.inl true), i)
  simpa only [constraint_polynomial_system_number_field_p_adic_transfer, map_sub, map_mul, map_pow, map_X, rename_X] using h

theorem monomial_relation_in_ideal (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
             (map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                 map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K
                   (rename (fun s => left_inclusion_with_index (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
               map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                 map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K
                          (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k (witt_vector_system_def p K (m + 1) den num e u a E mon) := by
  have h := numerator_relation_in_ideal den num e u a E mon m k hk (.inr (.inr (b, j)), i)
  simpa only [constraint_polynomial_system_number_field_p_adic_transfer, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, left_inclusion_with_index] using h

omit [CharP K p] in
theorem witt_map_of_rel_equals_system (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (pull p K n (left_inclusion_with_index (μ := μ) i)).toRingHom (rel p K n (den i) (num i) l) =
      witt_vector_system_def p K n den num e u a E mon (.inl l, i) := by
  simp only [rel, witt_vector_system_def, witt_eval_hom_witt_vector_polynomial_idioms, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    pull_commutes_with_eval2, pull_commutes_with_ghost_component, constraint_polynomial_system_number_field_p_adic_transfer, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X,
    Function.comp_def, left_inclusion_with_index]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem ideal_inequality_under_pull (n k : ℕ) (h_intro_var_23 : pullback_properties p K n) (i : Fin d) :
    (evaluation_submodule_bounded_height_framework p K n k (rel p K n (den i) (num i))).map (pull p K n (left_inclusion_with_index (μ := μ) i)).toLinearMap ≤
      evaluation_submodule_bounded_height_framework p K n k (witt_vector_system_def p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (h_intro_var_23 (left_inclusion_with_index i) (left_inclusion_injective i)).2.2.2.2 (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i))
    _ _ k (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l j _ => by
      rw [witt_map_of_rel_equals_system den num e u a E mon n i l]

omit [CharP K p] in
theorem pull_commutes_with_rename (n : ℕ) (h_intro_var_23 : pullback_properties p K n) (i : Fin d) {γ : Type} (g : γ → α ⊕ β)
    (P : MvPolynomial γ K) :
    pull p K n (left_inclusion_with_index (μ := μ) i) (map_stab p _ K (rename g P)) =
      map_stab p _ K (rename (fun x => left_inclusion_with_index (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(h_intro_var_23 (left_inclusion_with_index i) (left_inclusion_injective i)).2.2.2.1, rename_rename]
  rfl
end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem ev_coeff_zero_pow (m : ℕ) {ι : Type} (x : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (map_stab p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (map_stab p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, frobenius_power_identity_frobenius_twist_valuation_ideal_membership, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (ev_X_eq_coeff _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_zero_pow_map_commute (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (frobenius_iterate_composed_with_constant_coeff K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← frobenius_iterate_composed_constant_coeff_eval, h, eval₂_comp_left, eval_map]
  rfl

theorem homogeneous_decomposition_witt_vector_system_ideal {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_nat_degree_bound : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_nat_degree_bound h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.witt_vector_evaluation
