module
public import Proofs.fourier_sphere_moment_bounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence

namespace pair_sum_counting

open bounded_height_framework.divisor_bound_lattice_geometry Finset

private def pair_sum_count (n : ℕ) (v : Fin 4 → ℤ) : ℕ :=
  ((sphere_integer_points 4 n ×ˢ sphere_integer_points 4 n).filter fun q => q.1 + q.2 = v).card

private def reachable_sums (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (sphere_integer_points 4 n ×ˢ sphere_integer_points 4 n).image fun q => q.1 + q.2

private theorem sum_of_squares_identity_pair_sum_counting (n : ℕ) :
    ∑ v ∈ reachable_sums n, pair_sum_count n v ^ 2 =
      ∑ p ∈ sphere_integer_points 4 n ×ˢ sphere_integer_points 4 n, pair_sum_count n (p.1 + p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (t := reachable_sums n) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, smul_eq_mul, sq]
  rfl

private theorem equals_sum_sq (n : ℕ) :
    additive_energy 4 n (fun _ => 1) = ((∑ v ∈ reachable_sums n, pair_sum_count n v ^ 2 : ℕ) : ℝ) := by
  rw [sum_of_squares_identity_pair_sum_counting]
  simp only [additive_energy, quadruple_sum_with_relation, norm_one, mul_one, pair_sum_count, card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ =>
    sum_congr rfl fun x₄ _ => ?_
  by_cases h : x₁ + x₂ = x₃ + x₄ <;> simp [h, eq_comm]

private theorem card_squared_identity (n : ℕ) :
    (sphere_integer_points 4 n).card ^ 2 = ∑ v ∈ reachable_sums n, pair_sum_count n v := by
  rw [sq, ← card_product]
  exact card_eq_sum_card_image _ _

private theorem component_bounded_by_sqrt {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ sphere_integer_points 4 n) (i : Fin 4) :
    (x i).natAbs ≤ Nat.sqrt n := by
  have h : x i * x i ≤ (n : ℤ) := by
    rw [← (mem_filter.1 hx).2, squared_norm, dotProduct]
    exact single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  have h' : (((x i).natAbs * (x i).natAbs : ℕ) : ℤ) ≤ n := by
    push_cast
    rw [abs_mul_abs_self]
    exact h
  exact Nat.le_sqrt.2 (by exact_mod_cast h')

private theorem reachable_sums_cardinality_bound (n : ℕ) : (reachable_sums n).card ≤ (4 * Nat.sqrt n + 1) ^ 4 := by
  have hsub : reachable_sums n ⊆ Fintype.piFinset fun _ : Fin 4 =>
      Icc (-(2 * (Nat.sqrt n : ℤ))) (2 * Nat.sqrt n) := by
    intro v boolean_component_weight
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 boolean_component_weight
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    dsimp only at hx hy
    rw [Fintype.mem_piFinset]
    intro i
    have h₁ := component_bounded_by_sqrt hx i
    have h₂ := component_bounded_by_sqrt hy i
    simp only [Pi.add_apply, mem_Icc]
    omega
  calc (reachable_sums n).card ≤ _ := card_le_card hsub
    _ = (4 * Nat.sqrt n + 1) ^ 4 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega

private theorem two_pow_q_le_C (n : ℕ) (hn : 1 ≤ n) : (4 * Nat.sqrt n + 1) ^ 4 ≤ 625 * n ^ 2 := by
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h3 : (4 * Nat.sqrt n + 1) ^ 2 ≤ 25 * n := by nlinarith
  calc (4 * Nat.sqrt n + 1) ^ 4 = ((4 * Nat.sqrt n + 1) ^ 2) ^ 2 := by ring
    _ ≤ (25 * n) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 625 * n ^ 2 := by ring

end pair_sum_counting

open pair_sum_counting Finset in
theorem quartic_cardinality_bound_main : pair_sum_counting := by
  intro n hn
  have hcs : ((sphere_integer_points 4 n).card ^ 2) ^ 2 ≤ (reachable_sums n).card * ∑ v ∈ reachable_sums n, pair_sum_count n v ^ 2 := by
    rw [card_squared_identity]
    exact sq_sum_le_card_mul_sum_sq
  have logHeight_nat_bound : (sphere_integer_points 4 n).card ^ 4 ≤ 625 * n ^ 2 * ∑ v ∈ reachable_sums n, pair_sum_count n v ^ 2 := by
    calc (sphere_integer_points 4 n).card ^ 4 = ((sphere_integer_points 4 n).card ^ 2) ^ 2 := by ring
      _ ≤ _ := hcs
      _ ≤ 625 * n ^ 2 * ∑ v ∈ reachable_sums n, pair_sum_count n v ^ 2 :=
        Nat.mul_le_mul_right _ ((reachable_sums_cardinality_bound n).trans (two_pow_q_le_C n hn))
  rw [equals_sum_sq]
  exact_mod_cast logHeight_nat_bound

end bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
