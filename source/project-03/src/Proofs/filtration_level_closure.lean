module
public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

private theorem level_contains_integer (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) (n : ℕ) (z : ℤ) :
    (z : A) ∈ F.level n := by
  have hz : (z : A) = (z : k) • (1 : A) := by simp [Algebra.smul_def]
  rw [hz]
  exact F.mono (Nat.zero_le n) (Submodule.smul_mem _ _ F.one_mem)

private theorem level_mul_mem (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) (m : ℕ) (a : A)
    (ha : a ∈ F.level m) : ∀ j : ℕ, a ^ j ∈ F.level (j * m)
  | 0 => by simpa using F.one_mem
  | j + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact F.mul_mem (level_mul_mem F m a ha j) ha

private theorem product_in_level_sum (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) {α : Type} (s : Finset α)
    (f : α → A) (e : α → ℕ) (h : ∀ i ∈ s, f i ∈ F.level (e i)) :
    ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul_mem (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem opaque_instance : filtration_level_closure_properties_polynomial_filtration_monotone_multiplicative_group_2 := fun _ _ _ _ _ F =>
  ⟨level_contains_integer F, fun m j a ha => level_mul_mem F m a ha j,
    fun _ s f e h => product_in_level_sum F s f e h⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
