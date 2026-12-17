module

public import Proofs.finset_update_agreement
public import Proofs.finite_probability_entropy

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.adapted_process_renaming
open theta_non_degenerate

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem card_pos_of_mem {p : A → Prop} {a : A} (h : p a) : 0 < holomorphic_function.probability_x p := by
  unfold holomorphic_function.probability_x
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem card_fiber_pos (f : A → α) (a : A) : 0 < holomorphic_function.probability_x fun u => f u = f a := card_pos_of_mem (a := a) rfl

private theorem card_prod_eq_mul (p : A → Prop) (q : B → Prop) :
    holomorphic_function.probability_x (fun z : A × B => p z.1 ∧ q z.2) = holomorphic_function.probability_x p * holomorphic_function.probability_x q := by
  classical
  unfold holomorphic_function.probability_x
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem entropy_of_pair_map_additive [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    holomorphic_function.H (fun z : A × B => (f z.1, g z.2)) = holomorphic_function.H f + holomorphic_function.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have existence_special_eigenvector : ∀ z : A × B, -Real.log (holomorphic_function.probability_x fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (holomorphic_function.probability_x fun a => f a = f z.1) + -Real.log (holomorphic_function.probability_x fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [card_prod_eq_mul (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (card_fiber_pos f _).ne' (card_fiber_pos g _).ne', neg_add]
  rw [holomorphic_function.entropy_as_expected_log_probability, holomorphic_function.entropy_as_expected_log_probability f, holomorphic_function.entropy_as_expected_log_probability g]
  simp only [existence_special_eigenvector, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem entropy_inequality_implies_fiber_inclusion {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : holomorphic_function.H f ≤ holomorphic_function.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (holomorphic_function.probability_x fun u => f u = f b) ≤ holomorphic_function.probability_x fun u => g u = g b := fun b => by
    unfold holomorphic_function.probability_x
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (holomorphic_function.probability_x fun u => g u = g b) ≤ -Real.log (holomorphic_function.probability_x fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (card_fiber_pos f b) (hpr b))
  rw [holomorphic_function.entropy_as_expected_log_probability, holomorphic_function.entropy_as_expected_log_probability, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (card_fiber_pos g a') (card_fiber_pos f a') (neg_injective heq)
  unfold holomorphic_function.probability_x at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have h_set_eq_singleton := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [h_set_eq_singleton]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {Y Y' : tree_node_tree_pullback_submodule N}

theorem fin_enum_roundtrip (I : Finset N) (ω : coordinate_function_space N) : submodule_family_from_aux I (embedding_difference_extension I fun n => ω n) ω :=
  agrees_on_finset_iff.2 fun n hn => by simp [embedding_difference_extension, hn]

theorem eq_quotient_sum (I : Finset N) (Y : tree_node_tree_pullback_submodule N) :
    zero_adjoined_range I Y = holomorphic_function.H fun a : (n : I) → Fin (class_with_size_at_least_two.size (n : N)) => Quotient.mk Y (embedding_difference_extension I a) := by
  rw [zero_adjoined_range, holomorphic_function.entropy_as_expected_log_probability, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, holomorphic_function.probability_x]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem entropy_antitone_in_partition (I : Finset N) (h : Y ≤ Y') : zero_adjoined_range I Y' ≤ zero_adjoined_range I Y := by
  rw [eq_quotient_sum, eq_quotient_sum]
  exact holomorphic_function.entropy_le_of_deterministic_map fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem entropy_of_top_partition_zero (I : Finset N) : zero_adjoined_range I (⊤ : tree_node_tree_pullback_submodule N) = 0 := by
  rw [zero_adjoined_range]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem entropy_strict_antitone (hY : Y.is_pull_family I) (h : Y ≤ Y') (e : zero_adjoined_range I Y ≤ zero_adjoined_range I Y') : Y = Y' := by
  rw [eq_quotient_sum, eq_quotient_sum] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (fin_enum_roundtrip I a)
  have hb := hY (fin_enum_roundtrip I b)
  have key := entropy_inequality_implies_fiber_inclusion (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem entropy_additive_disjoint (hd : Disjoint I I') (hY : Y.is_pull_family I) (hY' : Y'.is_pull_family I') :
    zero_adjoined_range (I ∪ I') (Y ⊓ Y') = zero_adjoined_range I Y + zero_adjoined_range I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (class_with_size_at_least_two.size n)) hd
  have left : ∀ z, Y (embedding_difference_extension (I ∪ I') (e z)) (embedding_difference_extension I z.1) := fun z => hY (agrees_on_finset_iff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [embedding_difference_extension, embedding_difference_extension, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (embedding_difference_extension (I ∪ I') (e z)) (embedding_difference_extension I' z.2) := fun z => hY' (agrees_on_finset_iff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [embedding_difference_extension, embedding_difference_extension, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [eq_quotient_sum, eq_quotient_sum, eq_quotient_sum, ← entropy_of_pair_map_additive, ← holomorphic_function.entropy_invariant_under_equiv_finite_probability_entropy_2 e]
  refine holomorphic_function.entropy_eq_of_bijection_on_fibers fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem subset_indep (h : I ⊆ I') (hY : Y.is_pull_family I) : zero_adjoined_range I' Y = zero_adjoined_range I Y := by
  have := entropy_additive_disjoint (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, entropy_of_top_partition_zero, add_zero] at this

end entropy_decomposition_determinant.adapted_process_renaming
