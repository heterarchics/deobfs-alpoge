module
public import Proofs.sparse_poly_complexity
public import Proofs.monic_coeff_predicate

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section Sets
variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {α β : Type*} {Z W : Set α}

private theorem encard_union_le_sum_encard_linear_recurrence_and_polynomial_bounds (s : Finset β) (U : β → Set α) :
    (⋃ l ∈ s, U l).encard ≤ ∑ l ∈ s, (U l).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

include hG

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.encard_monotone_iterate_bound {j : ℕ} (morphism_evaluation_at_points : Z.encard ≤ (G^[i] b : ℕ)) (hij : i ≤ j) :
    Z.encard ≤ (G^[j] b : ℕ) :=
  morphism_evaluation_at_points.trans (by exact_mod_cast hG.lift_iterate_monotone hij le_rfl)

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.encard_union_iterate_bound (morphism_evaluation_at_points : Z.encard ≤ (G^[i] b : ℕ)) (hW : W.encard ≤ (G^[i] b : ℕ)) :
    (Z ∪ W).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (Z ∪ W).encard ≤ Z.encard + W.encard := Set.encard_union_le Z W
    _ ≤ ((G^[i] b + G^[i] b : ℕ) : ℕ∞) := by push_cast; exact add_le_add morphism_evaluation_at_points hW
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl le_rfl

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.encard_insert_iterate_bound (a : α) (morphism_evaluation_at_points : Z.encard ≤ (G^[i] b : ℕ)) :
    (insert a Z).encard ≤ (G^[i + 1] b : ℕ) := by
  calc (insert a Z).encard ≤ Z.encard + 1 := Set.encard_insert_le Z a
    _ ≤ ((G^[i] b + 1 : ℕ) : ℕ∞) := by push_cast; exact add_le_add morphism_evaluation_at_points le_rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.iterate_succ_strict_growth le_rfl

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.encard_singleton_iterate_bound (a : α) : ({a} : Set α).encard ≤ (G^[i + 1] b : ℕ) := by
  rw [Set.encard_singleton]
  exact_mod_cast hG.lam_ge_1

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.encard_image_finite_bound [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α)
    (T : Set β) :
    (u '' T).encard ≤ (G^[i] b : ℕ) := by
  calc (u '' T).encard ≤ T.encard := Set.encard_image_le u T
    _ ≤ ENat.card β := Set.encard_le_card
    _ = (Nat.card β : ℕ∞) := ENat.card_eq_coe_natCard β
    _ ≤ (G^[i] b : ℕ) := by exact_mod_cast hG.up hβ le_rfl

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.encard_range_fin_le [Finite β] (hβ : Nat.card β ≤ G^[i] b) (u : β → α) :
    (Set.range u).encard ≤ (G^[i] b : ℕ) := by
  rw [← Set.image_univ]
  exact hG.encard_image_finite_bound hβ u Set.univ

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.encard_iUnion_finite_bound [Finite β] (hβ : Nat.card β ≤ G^[i] b) {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l, U l).encard ≤ (G^[i + 1] b : ℕ) := by
  have := Fintype.ofFinite β
  have hsub : (⋃ l, U l) ⊆ ⋃ l ∈ (Finset.univ : Finset β), U l := by simp
  calc (⋃ l, U l).encard ≤ ∑ l ∈ (Finset.univ : Finset β), (U l).encard :=
        (Set.encard_le_encard hsub).trans (encard_union_le_sum_encard_linear_recurrence_and_polynomial_bounds _ U)
    _ ≤ (Finset.univ : Finset β).card • ((G^[i] b : ℕ) : ℕ∞) :=
        Finset.sum_le_card_nsmul _ _ _ fun l _ => hU l
    _ = ((Nat.card β * G^[i] b : ℕ) : ℕ∞) := by
        rw [Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (G^[i + 1] b : ℕ) := by exact_mod_cast hG.dual_scalar_mul_le hβ le_rfl

theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.encard_union_le_sum [Finite β] (hβ : Nat.card β ≤ G^[i] b) (T : Set β)
    {U : β → Set α}
    (hU : ∀ l, (U l).encard ≤ (G^[i] b : ℕ)) : (⋃ l ∈ T, U l).encard ≤ (G^[i + 1] b : ℕ) :=
  (Set.encard_le_encard (Set.iUnion₂_subset fun l _ => Set.subset_iUnion U l)).trans (hG.encard_iUnion_finite_bound hβ hU)

end Sets

variable {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

theorem subadditive_monotone_functional.encard_poly_univariate_bound {q : R[X]} (hq : ν.poly_height_instance.size q ≤ G^[i] b) :
    (coeff_range q).encard ≤ (G^[i + 2] b : ℕ) := by
  have hd : q.natDegree + 1 ≤ G^[i + 1] b := hG.iterate_succ_strict_growth (ν.natDegree_bounded_by_family hG hq)
  have hsub : coeff_range q ⊆ insert 0 (Set.range fun j : Fin (q.natDegree + 1) => q.coeff j) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ≤ q.natDegree
    · exact Set.mem_insert_of_mem _ ⟨⟨k, by omega⟩, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hk)))
  exact (Set.encard_le_encard hsub).trans
    (hG.encard_insert_iterate_bound 0 (hG.encard_range_fin_le (hG.fin_card_le_iterated_growth hd) _))

theorem subadditive_monotone_functional.encard_poly_bivariate_bound {q : R[X][Y]} (hq : ν.half_module.size q ≤ G^[i] b) :
    (bivariate_coeff_range q).encard ≤ (G^[i + 5] b : ℕ) := by
  have hd : q.natDegree + 2 ≤ G^[i + 3] b := by
    have h₁ := hG.iterate_succ_strict_growth (hG.iterate_succ_strict_growth (ν.poly_height_instance.natDegree_bounded_by_family hG hq))
    exact hG.up (by omega) (by omega)
  have hsub : bivariate_coeff_range q ⊆ ⋃ j : Fin (q.natDegree + 2), coeff_range (q.coeff j) := by
    rintro _ ⟨⟨k, j⟩, rfl⟩
    by_cases hj : j ≤ q.natDegree
    · exact Set.mem_iUnion.2 ⟨⟨j, by omega⟩, k, rfl⟩
    · refine Set.mem_iUnion.2 ⟨⟨q.natDegree + 1, by omega⟩, 0, ?_⟩
      simp only [coeff_eq_zero_of_natDegree_lt (not_le.1 hj),
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree), coeff_zero]
  have hU : ∀ j : Fin (q.natDegree + 2), (coeff_range (q.coeff (j : ℕ))).encard ≤ (G^[i + 3] b : ℕ) :=
    fun j => ν.encard_poly_univariate_bound hG (ν.poly_height_instance.coeff_bound_via_house hG hq j)
  exact (Set.encard_le_encard hsub).trans
    (hG.encard_monotone_iterate_bound (hG.encard_iUnion_finite_bound (hG.fin_card_le_iterated_growth hd) hU) (by omega))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
