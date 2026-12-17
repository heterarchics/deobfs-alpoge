module
public import Proofs.lattice_approximation_basis
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

@[expose] public section

namespace bounded_height_framework.height_bound_implications.padic_integrality

open bounded_height_framework.height_bound_implications.Core

theorem approximation_implies_basis_instance : approximation_implies_basis := by
  intro hD ι _ _ Λ U B hU hB intro_hypothesis_5 hN
  set M := Fintype.card ι
  set r : ℝ := √((M : ℝ) / B)
  have key := fun b : ι => hD ι Λ U B hU hB intro_hypothesis_5 hN (fun i => if i = b then (M : ℝ) * r else 0)
  choose v h_det_bound_4 cons_le_sum_pairs using key
  have boolean_component_weight : ∀ b i, |(v b i : ℝ) - U * (if i = b then (M : ℝ) * r else 0)| ≤ U * (r / 2) := cons_le_sum_pairs
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hoff : ∀ b i, i ≠ b → |(v b i : ℝ)| ≤ U * (r / 2) := by
    intro b i hib
    simpa only [hib, ite_false, mul_zero, sub_zero] using boolean_component_weight b i
  have hdiag : ∀ b, U * (M * r) - |(v b b : ℝ)| ≤ U * (r / 2) := by
    intro b
    have hd : |(v b b : ℝ) - U * (M * r)| ≤ U * (r / 2) := by simpa only [eq_self_iff_true, ite_true] using boolean_component_weight b b
    have h2 := abs_sub_abs_le_abs_sub (U * (M * r) : ℝ) (v b b)
    rw [abs_sub_comm] at h2
    rw [abs_of_nonneg (by positivity)] at h2
    linarith
  refine ⟨v, h_det_bound_4, ?_, ?_⟩
  · have hA : ((Matrix.of v).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      apply det_ne_zero_of_sum_row_lt_diag
      intro k
      simp only [Matrix.map_apply, Matrix.of_apply, Real.norm_eq_abs]
      have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨k⟩
      have hMr : (0 : ℝ) < r := Real.sqrt_pos.mpr (by positivity)
      have hsum : ∑ j ∈ Finset.univ.erase k, |(v k j : ℝ)|
          ≤ ((Finset.univ.erase k).card : ℝ) * (U * (r / 2)) := by
        rw [← nsmul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro j hj
        exact hoff k j (Finset.ne_of_mem_erase hj)
      have hcard : ((Finset.univ.erase k).card : ℝ) + 1 = M := by
        exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ k)
      have h_antidiag_card_bound : ((Finset.univ.erase k).card : ℝ) = M - 1 := by linarith
      rw [h_antidiag_card_bound] at hsum
      have m_pos_x : (0 : ℝ) < M := by exact_mod_cast hM
      have h_pos_product_2 : 0 < (U : ℝ) * M * r := by positivity
      have := hdiag k
      nlinarith
    intro h0
    apply hA
    rw [← Int.cast_det, h0, Int.cast_zero]
  · intro b i
    have u_r_nonneg : 0 ≤ (U : ℝ) * r := by positivity
    by_cases hib : i = b
    · subst hib
      have hd : |(v i i : ℝ) - U * (M * r)| ≤ U * (r / 2) := by simpa only [eq_self_iff_true, ite_true] using boolean_component_weight i i
      have h2 := abs_sub_abs_le_abs_sub (v i i : ℝ) (U * (M * r))
      rw [abs_of_nonneg (show (0 : ℝ) ≤ U * (M * r) by positivity)] at h2
      nlinarith
    · have := hoff b i hib
      have h_pos_product_2 : 0 ≤ (U : ℝ) * M * r := by positivity
      nlinarith

end bounded_height_framework.height_bound_implications.padic_integrality
