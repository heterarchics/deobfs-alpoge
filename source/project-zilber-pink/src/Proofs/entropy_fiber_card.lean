module
public import Proofs.finset_update_restriction
public import Proofs.finite_probability_entropy

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.adapted_process_renaming
open nonzero_eval_subtype

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem fiber_card_positive (f : A → α) (a : A) : 0 < holomorphic_function.probability_x fun u => f u = f a := by
  unfold holomorphic_function.probability_x
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem fiber_card_product_mul (p : A → Prop) (q : B → Prop) :
    holomorphic_function.probability_x (fun z : A × B => p z.1 ∧ q z.2) = holomorphic_function.probability_x p * holomorphic_function.probability_x q := by
  classical
  unfold holomorphic_function.probability_x
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← Finset.card_product]
  congr 3
  ext z
  simp

theorem entropy_product_additive [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    holomorphic_function.H (fun z : A × B => (f z.1, g z.2)) = holomorphic_function.H f + holomorphic_function.H g := by
  classical
  have h_a_b_prop : holomorphic_function.probability_x (fun _ : A => True) = 1 := by unfold holomorphic_function.probability_x; simp
  have h_nhd_mem : holomorphic_function.probability_x (fun _ : B => True) = 1 := by unfold holomorphic_function.probability_x; simp
  have h1 : ∀ a, holomorphic_function.probability_x (fun z : A × B => f z.1 = a) = holomorphic_function.probability_x (f · = a) := fun a => by
    simpa [h_nhd_mem] using fiber_card_product_mul (f · = a) fun _ : B => True
  have h2 : ∀ b, holomorphic_function.probability_x (fun z : A × B => g z.2 = b) = holomorphic_function.probability_x (g · = b) := fun b => by
    simpa [h_a_b_prop] using fiber_card_product_mul (fun _ : A => True) (g · = b)
  rw [holomorphic_function.entropy_pair_additivity_independent fun a b => by rw [fiber_card_product_mul (f · = a) (g · = b), h1, h2]]
  unfold holomorphic_function.H
  simp only [h1, h2]
  congr 2 <;> ext <;> simp

theorem entropy_deterministic_implication {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : holomorphic_function.H f ≤ holomorphic_function.H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ Finset.univ,
      -Real.log (holomorphic_function.probability_x fun v => g v = g u) ≤ -Real.log (holomorphic_function.probability_x fun v => f v = f u) :=
    fun u _ => neg_le_neg (Real.log_le_log (fiber_card_positive f u) (by
      unfold holomorphic_function.probability_x
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card fun v boolean_component_weight => ?_)) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at boolean_component_weight ⊢
      exact h v u boolean_component_weight))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [holomorphic_function.entropy_as_expected_log_probability, holomorphic_function.entropy_as_expected_log_probability, div_le_div_iff_of_pos_right hc] at e
  have hp := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) e) a (by simp)
  have hq := Real.log_injOn_pos (fiber_card_positive g a) (fiber_card_positive f a) (neg_inj.1 hp)
  unfold holomorphic_function.probability_x at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  have hs := Finset.eq_of_subset_of_card_le (fun v boolean_component_weight => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at boolean_component_weight ⊢
    exact h v a boolean_component_weight) hq.le
  rw [Finset.ext_iff] at hs
  simpa [eq_comm] using (hs a').2 (by simpa using hg.symm)

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {Y Y' : tree_node_tree_pullback_submodule N}

private theorem equiv_under_restriction {Z : tree_node_tree_pullback_submodule N} {J : Finset N} (one_point_weighted_sum_probabilistic_independence_bounds : Z.is_pull_family J) {x x' y y' : coordinate_function_space N}
    (hx : submodule_family_from_aux J x x') (hy : submodule_family_from_aux J y y') : Z x y ↔ Z x' y' :=
  ⟨fun q => Z.trans' (Z.symm' (one_point_weighted_sum_probabilistic_independence_bounds hx)) (Z.trans' q (one_point_weighted_sum_probabilistic_independence_bounds hy)),
    fun q => Z.trans' (one_point_weighted_sum_probabilistic_independence_bounds hx) (Z.trans' q (Z.symm' (one_point_weighted_sum_probabilistic_independence_bounds hy)))⟩

theorem fin_enum_roundtrip (I : Finset N) (ω : coordinate_function_space N) : submodule_family_from_aux I (extend_2 I fun n => ω n) ω :=
  funext fun n => by simp [extend_2]

theorem eq_quotient_mk (I : Finset N) (Y : tree_node_tree_pullback_submodule N) :
    matrix_eq_entrywise I Y =
      holomorphic_function.H fun a : (n : I) → Fin (class_with_size_at_least_two.size (n : N)) => Quotient.mk Y (extend_2 I a) := by
  classical
  rw [holomorphic_function.entropy_as_expected_log_probability, matrix_eq_entrywise, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.dens, holomorphic_function.probability_x]
  push_cast
  congr 5
  ext b
  simp [Quotient.eq, Setoid.comm' Y]

theorem antitone_in_Y (I : Finset N) (h : Y ≤ Y') : matrix_eq_entrywise I Y' ≤ matrix_eq_entrywise I Y := by
  rw [eq_quotient_mk, eq_quotient_mk]
  exact holomorphic_function.entropy_monotone_under_factor_finite_probability_entropy fun a b e => Quotient.eq.2 (h (Quotient.eq.1 e))

theorem top_eq_zero_adapted_process_renaming (I : Finset N) : matrix_eq_entrywise I (⊤ : tree_node_tree_pullback_submodule N) = 0 := by
  simp [matrix_eq_entrywise]

theorem antisymm_adapted_process_renaming (hY : Y.is_pull_family I) (h : Y ≤ Y') (e : matrix_eq_entrywise I Y ≤ matrix_eq_entrywise I Y') : Y = Y' := by
  rw [eq_quotient_mk, eq_quotient_mk] at e
  refine Setoid.ext fun x y => ⟨fun q => h q, fun q => ?_⟩
  have hx := hY (fin_enum_roundtrip I x)
  have hy := hY (fin_enum_roundtrip I y)
  have k := entropy_deterministic_implication (fun a b q => Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy)))))
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 k) hy)

theorem weight_additive_disjoint (hd : Disjoint I I') (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I') :
    matrix_eq_entrywise (I ∪ I') (Y ⊓ Y') = matrix_eq_entrywise I Y + matrix_eq_entrywise I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (class_with_size_at_least_two.size n)) hd
  rw [eq_quotient_mk, eq_quotient_mk, eq_quotient_mk, ← entropy_product_additive,
    ← holomorphic_function.entropy_invariant_under_equiv_finite_probability_entropy_3 e fun c => Quotient.mk (Y ⊓ Y') (extend_2 (I ∪ I') c)]
  refine holomorphic_function.entropy_eq_under_bijection fun z z' => ?_
  have l : ∀ z, submodule_family_from_aux I (extend_2 I z.1) (extend_2 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, extend_2, Equiv.piFinsetUnion_left]
  have r : ∀ z, submodule_family_from_aux I' (extend_2 I' z.2) (extend_2 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, extend_2, Equiv.piFinsetUnion_right]
  simp only [Function.comp_apply, Prod.mk.injEq, Quotient.eq]
  exact and_congr (equiv_under_restriction hY (l z) (l z')) (equiv_under_restriction hY' (r z) (r z'))

theorem subset_indep (h : I ⊆ I') (hY : Y.is_pull_family I) : matrix_eq_entrywise I' Y = matrix_eq_entrywise I Y := by
  have := weight_additive_disjoint Finset.disjoint_sdiff hY (le_top : submodule_family_from_aux (I' \ I) ≤ ⊤)
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, top_eq_zero_adapted_process_renaming, add_zero] at this

end entropy_decomposition_determinant.adapted_process_renaming
