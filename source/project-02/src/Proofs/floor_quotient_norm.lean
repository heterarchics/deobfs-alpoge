module
public import Proofs.power_basis_height_bound

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField Module

private theorem floor_eq_implies_close_quotient_norm_decomposition {N x y : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊N * x⌋₊ = ⌊N * y⌋₊) : |x - y| < 1 / N := by
  have hx₁ := Nat.floor_le (mul_nonneg hN.le hx)
  have hx₂ := Nat.lt_floor_add_one (N * x)
  have hy₁ := Nat.floor_le (mul_nonneg hN.le hy)
  have hy₂ := Nat.lt_floor_add_one (N * y)
  rw [h] at hx₁ hx₂
  rw [abs_sub_lt_iff, lt_div_iff₀ hN, lt_div_iff₀ hN]
  constructor <;> linarith

theorem height_bound_implies_pow_bound_main : height_bound_implies_pow_bound := by
  intro main_result_ref K _ _ θ H hθ hH t
  set d := finrank ℚ K
  set κ := 1 + ∑ i ∈ Finset.range d, H ^ i with hκ
  set N := ⌈8 * κ⌉₊
  have h_mem_ideal : 0 ≤ H := (house_nonneg _).trans hH
  have hsum : 0 ≤ ∑ i ∈ Finset.range d, H ^ i := Finset.sum_nonneg fun i _ ↦ pow_nonneg h_mem_ideal i
  have h_kappa_3 : 8 * κ ≤ N := Nat.le_ceil _
  have hN : (0 : ℝ) < N := by linarith
  obtain ⟨r, hr⟩ := main_result_ref K θ hθ (fun w ↦ w.embedding (t w)) fun w hw ↦ by
    rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im]
  let box : Fin (N ^ d + 1) → Fin d → Fin N := fun j i ↦
    ⟨⌊N * Int.fract ((j : ℕ) * r i)⌋₊, (Nat.floor_lt (mul_nonneg hN.le (Int.fract_nonneg _))).2
      (mul_lt_of_lt_one_right hN (Int.fract_lt_one _))⟩
  obtain ⟨a, b, hab, height_product_bound_height_invariance_and_dependence⟩ : ∃ a b : Fin (N ^ d + 1), a < b ∧ box a = box b := by
    obtain ⟨a, b, kernel_nonzero, h⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
    rcases lt_or_gt_of_ne kernel_nonzero with h' | h'
    · exact ⟨a, b, h', h⟩
    · exact ⟨b, a, h', h.symm⟩
  set n : Fin d → ℤ := fun i ↦ ⌊((b : ℕ) : ℝ) * r i⌋ - ⌊((a : ℕ) : ℝ) * r i⌋
  have h_approx_bound_7 : ∀ i, |(((b : ℕ) - a : ℕ) : ℝ) * r i - n i| < 1 / N := by
    intro i
    have key : (((b : ℕ) - a : ℕ) : ℝ) * r i - n i =
        Int.fract (((b : ℕ) : ℝ) * r i) - Int.fract (((a : ℕ) : ℝ) * r i) := by
      simp only [n, Int.fract, Nat.cast_sub (le_of_lt hab), Int.cast_sub]
      ring
    rw [key]
    exact floor_eq_implies_close_quotient_norm_decomposition hN (Int.fract_nonneg _) (Int.fract_nonneg _)
      (congrArg Fin.val (congrFun height_product_bound_height_invariance_and_dependence i)).symm
  refine ⟨(b : ℕ) - a, Nat.sub_pos_of_lt hab, (Nat.sub_le _ _).trans (Nat.le_of_lt_succ b.2),
    ∑ i, (n i : 𝓞 K) * θ ^ (i : ℕ), fun w ↦ ?_⟩
  have h_next_component : w.embedding ((((b : ℕ) - a : ℕ) : K) * t w - ((∑ i, (n i : 𝓞 K) * θ ^ (i : ℕ) :
      𝓞 K) : K)) = ∑ i, (((((b : ℕ) - a : ℕ) : ℝ) * r i - n i : ℝ) : ℂ) *
        w.embedding (θ : K) ^ (i : ℕ) := by
    have := hr w
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_natCast, this,
      Finset.mul_sum, map_sum, map_pow, map_intCast]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have epsilon_bound_2 : ‖w.embedding (θ : K)‖ ≤ H := (norm_embedding_le_house _ _).trans hH
  calc w ((((b : ℕ) - a : ℕ) : K) * t w - ((∑ i, (n i : 𝓞 K) * θ ^ (i : ℕ) : 𝓞 K) : K))
      = ‖∑ i, (((((b : ℕ) - a : ℕ) : ℝ) * r i - n i : ℝ) : ℂ) * w.embedding (θ : K) ^ (i : ℕ)‖ := by
        rw [← h_next_component, InfinitePlace.norm_embedding_eq]
    _ ≤ ∑ i : Fin d, 1 / (N : ℝ) * H ^ (i : ℕ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (h_approx_bound_7 i).le (pow_le_pow_left₀ (norm_nonneg _) epsilon_bound_2 _) (by positivity)
          (by positivity)
    _ = (∑ i ∈ Finset.range d, H ^ i) / N := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ H ^ i)]
        ring
    _ ≤ 1 / 4 := by
        rw [div_le_iff₀ hN]
        linarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
