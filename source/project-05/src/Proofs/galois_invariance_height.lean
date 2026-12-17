module
public import Proofs.bounded_poly_mobius_data

@[expose] public section

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

theorem perm_order_divides_factorial {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h := pow_card_eq_one (G := Equiv.Perm (Fin d)) (x := π)
  rwa [Fintype.card_perm, Fintype.card_fin] at h

theorem commute_galois_with_map {L : Type} [Field L] [NumberField L] (γ : L ≃ₐ[ℚ] L) (c : Fin 3) (z : L) :
    γ (mobius_transforms c z) = mobius_transforms c (γ z) := by
  fin_cases c <;> simp [mobius_transforms, map_sub, map_one, map_inv₀]

theorem galois_invariant_sum_algebraic_height_bounds_5 {L : Type} [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (c : Fin 3) (i₀ : Fin d) (k : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : galois_action_condition_algebraic_height_bounds_5 ζ x γ π) :
    ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * mobius_transforms c (x ((π ^ j) i₀))) =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * k) * mobius_transforms c (x ((π ^ j) i₀)) := by
  set f : ℕ → L := fun j => ζ ^ (j * k) * mobius_transforms c (x ((π ^ j) i₀)) with hf
  have hp : ∀ j : ℕ, (π ^ (j + 1)) i₀ = π ((π ^ j) i₀) := fun j => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have h_gamma_witness : ∀ j, ζ ^ k * γ (f j) = f (j + 1) := by
    intro j
    simp only [hf, map_mul, map_pow, hγ.1, commute_galois_with_map, hγ.2, hp]
    ring
  have hfN : f d.factorial = f 0 := by
    simp only [hf, perm_order_divides_factorial, pow_mul, hζ.pow_eq_one, one_pow, zero_mul, pow_zero,
      Equiv.Perm.one_apply]
  have h1 := Finset.sum_range_succ' f d.factorial
  have h2 := Finset.sum_range_succ f d.factorial
  calc ζ ^ k * γ (∑ j ∈ Finset.range d.factorial, f j)
      = ∑ j ∈ Finset.range d.factorial, ζ ^ k * γ (f j) := by rw [map_sum, Finset.mul_sum]
    _ = ∑ j ∈ Finset.range d.factorial, f (j + 1) := Finset.sum_congr rfl fun j _ => h_gamma_witness j
    _ = ∑ j ∈ Finset.range d.factorial, f j := by linear_combination -h1 + h2 + hfN

theorem galois_invariance_of_value_main : galois_invariance_of_value := by
  intro L _ _ d ζ x γ b hζ h_witness_4 hγ
  have hsum := galois_invariant_sum_algebraic_height_bounds_5 ζ x γ b.perm b.coord b.start (b.normalize_coupling : ℕ) hζ hγ
  have hb : b.pair_def ζ x = (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.normalize_coupling : ℕ)) * mobius_transforms b.coord (x ((b.perm ^ j) b.start))) +
      (if b.shift then 1 else 0) := rfl
  cases hs : b.shift
  · simp only [branch_data.val, hb, hs, Bool.false_eq_true, if_false, add_zero, map_pow]
    conv_rhs => rw [← hsum, mul_pow, ← pow_mul, mul_comm (b.normalize_coupling : ℕ), pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  · have hk : (b.normalize_coupling : ℕ) = 0 := h_witness_4 hs
    rw [hk, pow_zero, one_mul] at hsum
    simp only [branch_data.val, hb, hs, if_true, map_pow, map_add, map_one, hk, hsum]
end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
