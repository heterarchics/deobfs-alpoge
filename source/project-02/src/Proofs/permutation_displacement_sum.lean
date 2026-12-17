import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

open Equiv Finset

private def permutation_displacement_sum {d : ℕ} (σ : Perm (Fin d)) : ℕ := ∑ i : Fin d, (i : ℕ) * (σ i : ℕ)

private theorem permutation_displacement_sum_bound {d : ℕ} (σ : Perm (Fin d)) : permutation_displacement_sum σ ≤ d * d * d := by
  unfold permutation_displacement_sum
  calc ∑ i : Fin d, (i : ℕ) * (σ i : ℕ) ≤ ∑ _i : Fin d, d * d :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul i.isLt.le (σ i).isLt.le
    _ = d * d * d := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private theorem swap_adjacent_inversion_increases_displacement {d : ℕ} (σ : Perm (Fin d)) (a b : Fin d)
    (hab : (b : ℕ) = a + 1) (hdesc : σ b < σ a) : permutation_displacement_sum σ < permutation_displacement_sum (σ * swap a b) := by
  have kernel_nonzero : a ≠ b := fun h => by simp [h] at hab
  have w_sum_eq : (∑ i : Fin d, ((i : ℕ) : ℤ) * ((σ (swap a b i) : ℕ) : ℤ)) =
      ∑ i, ((swap a b i : ℕ) : ℤ) * ((σ i : ℕ) : ℤ) := by
    rw [← Equiv.sum_comp (swap a b)]
    simp [swap_apply_self]
  have hdiff : (∑ i : Fin d, ((swap a b i : ℕ) : ℤ) * ((σ i : ℕ) : ℤ)) -
      ∑ i : Fin d, ((i : ℕ) : ℤ) * ((σ i : ℕ) : ℤ) = ((σ a : ℕ) : ℤ) - ((σ b : ℕ) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_add a b kernel_nonzero]
    · simp only [swap_apply_left, swap_apply_right, hab]
      push_cast
      ring
    · intro x hx
      simp [swap_apply_of_ne_of_ne hx.1 hx.2]
  have hlt : ((σ b : ℕ) : ℤ) < ((σ a : ℕ) : ℤ) := by exact_mod_cast hdesc
  have key : ((permutation_displacement_sum σ : ℕ) : ℤ) < ((permutation_displacement_sum (σ * swap a b) : ℕ) : ℤ) := by
    unfold permutation_displacement_sum
    push_cast
    simp only [Function.comp_apply]
    rw [w_sum_eq]
    linarith
  exact_mod_cast key

private theorem no_adjacent_inversion_implies_identity {d : ℕ} (σ : Perm (Fin d))
    (h : ∀ a b : Fin d, (b : ℕ) = a + 1 → ¬ σ b < σ a) : σ = 1 := by
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have hmono : StrictMono σ := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have hle : σ i.castSucc ≤ σ i.succ := not_lt.mp (h _ _ (by simp))
      refine lt_of_le_of_ne hle fun heq => ?_
      exact (Fin.castSucc_lt_succ (i := i)).ne (σ.injective heq)
    ext i
    have := Fin.coe_orderIso_apply (hmono.orderIsoOfSurjective σ σ.surjective) i
    simpa using this

theorem permutation_induction_result : induction_on_permutations := by
  intro d P h1 reduce_polynomial_identity_to_S
  suffices hk : ∀ k : ℕ, ∀ π : Perm (Fin d), d * d * d - permutation_displacement_sum π⁻¹ ≤ k → P π from
    fun π => hk _ π le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro π hπ
    by_cases hdesc : ∃ a b : Fin d, (b : ℕ) = a + 1 ∧ π⁻¹ b < π⁻¹ a
    · obtain ⟨a, b, hab, hlt⟩ := hdesc
      set π₀ := swap a b * π with hπ₀
      have hinv : π₀⁻¹ = π⁻¹ * swap a b := by rw [hπ₀, mul_inv_rev, swap_inv]
      have h_inv_weight_sq := swap_adjacent_inversion_increases_displacement π⁻¹ a b hab hlt
      rw [← hinv] at h_inv_weight_sq
      have hbound := permutation_displacement_sum_bound π₀⁻¹
      have hasc : π₀⁻¹ a < π₀⁻¹ b := by
        rw [hinv, Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right]
        exact hlt
      have hP : P π₀ := ih (d * d * d - permutation_displacement_sum π₀⁻¹) (by omega) π₀ le_rfl
      have := reduce_polynomial_identity_to_S π₀ a b hab hasc hP
      rwa [hπ₀, swap_mul_self_mul] at this
    · have fiber_product_construction : π⁻¹ = 1 :=
        no_adjacent_inversion_implies_identity π⁻¹ fun a b hab hlt => hdesc ⟨a, b, hab, hlt⟩
      have : π = 1 := inv_eq_one.mp fiber_product_construction
      rw [this]
      exact h1

end bounded_height_framework.height_bound_conjectures_2.Order
