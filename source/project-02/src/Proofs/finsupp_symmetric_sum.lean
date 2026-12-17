import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace finsupp_single_shift_symmetry

theorem finsupp_sub_add_single_cancel {σ : Type} (α : σ →₀ ℕ) (i : σ) (h : α i ≠ 0) :
    α - Finsupp.single i 1 + Finsupp.single i 1 = α := by
  ext k
  by_cases hk : k = i
  · subst hk; simp; omega
  · simp [Ne.symm hk]

theorem sum_add_pi_single {σ : Type} [Fintype σ] (β : σ →₀ ℕ) (j : σ) :
    ∑ k, (β + Finsupp.single j 1 : σ →₀ ℕ) k = ∑ k, β k + 1 := by
  simp [Finset.sum_add_distrib]

theorem finsum_move_eq {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (i j : σ) (h : α i ≠ 0) :
    ∑ k, (α - Finsupp.single i 1 + Finsupp.single j 1 : σ →₀ ℕ) k = ∑ k, α k := by
  rw [sum_add_pi_single]
  conv_rhs => rw [← finsupp_sub_add_single_cancel α i h]
  rw [sum_add_pi_single]

theorem shift {σ : Type} [Fintype σ] (m : ℕ) (I : Finset (σ →₀ ℕ))
    (hI : ∀ α, α ∈ I ↔ ∑ i, α i = m) (i j : σ) (hij : i ≠ j) (g : ℝ → ℝ → ℝ) :
    ∑ α ∈ I, (α i : ℝ) * ((α j : ℝ) + 1) * g ((α i : ℝ) - 1) ((α j : ℝ) + 1) =
      ∑ α ∈ I, (α j : ℝ) * ((α i : ℝ) + 1) * g (α i) (α j) := by
  refine Finset.sum_bij_ne_zero
    (fun α _ _ => α - Finsupp.single i 1 + Finsupp.single j 1) ?_ ?_ ?_ ?_
  · intro α h₁ h₂
    have hi : α i ≠ 0 := by
      intro h0; apply h₂; simp [h0]
    rw [hI] at h₁ ⊢; rw [finsum_move_eq α i j hi]; exact h₁
  · intro a₁ h₁₁ h₁₂ a₂ h₂₁ h₂₂ he
    have h1 : a₁ i ≠ 0 := by intro h0; apply h₁₂; simp [h0]
    have h2 : a₂ i ≠ 0 := by intro h0; apply h₂₂; simp [h0]
    have coroot_commutes_with_other_e := add_right_cancel he
    rw [← finsupp_sub_add_single_cancel a₁ i h1, ← finsupp_sub_add_single_cancel a₂ i h2, coroot_commutes_with_other_e]
  · intro β hβ kernel_nonzero
    have hj : β j ≠ 0 := by intro h0; apply kernel_nonzero; simp [h0]
    refine ⟨β - Finsupp.single j 1 + Finsupp.single i 1, ?_, ?_, ?_⟩
    · rw [hI] at hβ ⊢; rw [finsum_move_eq β j i hj]; exact hβ
    · have e1 : (β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) i = β i + 1 := by
        simp [hij]
      have e2 : (β - Finsupp.single j 1 + Finsupp.single i 1 : σ →₀ ℕ) j = β j - 1 := by
        simp [Ne.symm hij]
      rw [e1, e2]
      have : ((β j - 1 : ℕ) : ℝ) = (β j : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj)]; simp
      rw [this]; push_cast
      rw [add_sub_cancel_right, sub_add_cancel]
      intro h0; apply kernel_nonzero; rw [← h0]; ring
    · rw [add_tsub_cancel_right, finsupp_sub_add_single_cancel β j hj]
  · intro α h₁ h₂
    have hi : α i ≠ 0 := by intro h0; apply h₂; simp [h0]
    have e1 : (α - Finsupp.single i 1 + Finsupp.single j 1 : σ →₀ ℕ) i = α i - 1 := by
      simp [hij]
    have e2 : (α - Finsupp.single i 1 + Finsupp.single j 1 : σ →₀ ℕ) j = α j + 1 := by
      simp [hij]
    rw [e1, e2]
    have : ((α i - 1 : ℕ) : ℝ) = (α i : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi)]; simp
    rw [this]; push_cast
    rw [sub_add_cancel]; ring

end finsupp_single_shift_symmetry

theorem finsupp_single_shift_symmetry : multiset_symmetric_sum_identity_alias := by
  intro σ _ m I hI b ρ hρ
  set N : ℝ := (I.card : ℝ) with hN
  set S : σ → ℝ := fun k => ∑ α ∈ I, (α k : ℝ) with hS
  set T : σ → σ → ℝ := fun k l => ∑ α ∈ I, (α k : ℝ) * α l with hT
  have hsum : ∀ α ∈ I, ∑ k, (α k : ℝ) = m := by
    intro α hα; rw [hI] at hα; exact_mod_cast hα
  have hS1 : ∀ i j, S i = S j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have h := finsupp_single_shift_symmetry.shift m I hI i j hij (fun _ _ => 1)
    simp only [mul_one] at h
    have : ∑ α ∈ I, ((α i : ℝ) - α j) = 0 := by
      have h' : ∑ α ∈ I, ((α i : ℝ) * ((α j : ℝ) + 1) - (α j : ℝ) * ((α i : ℝ) + 1)) = 0 := by
        rw [Finset.sum_sub_distrib, h, sub_self]
      rw [← h']; apply Finset.sum_congr rfl; intro α _; ring
    rw [Finset.sum_sub_distrib, sub_eq_zero] at this
    exact this
  have hA1 : ∀ i j, T i i = T j j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    have h := finsupp_single_shift_symmetry.shift m I hI i j hij (fun x y => x + y)
    have : ∑ α ∈ I, ((α i : ℝ) * α i - (α j : ℝ) * α j) = 0 := by
      have h' : ∑ α ∈ I, ((α i : ℝ) * ((α j : ℝ) + 1) * (((α i : ℝ) - 1) + ((α j : ℝ) + 1))
          - (α j : ℝ) * ((α i : ℝ) + 1) * ((α i : ℝ) + α j)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]; exact h
      rw [← h']; apply Finset.sum_congr rfl; intro α _; ring
    rw [Finset.sum_sub_distrib, sub_eq_zero] at this
    exact this
  have hB1 : ∀ i j, i ≠ j → T i i + T j j - 4 * T i j - 2 * S i = 0 := by
    intro i j hij
    have h := finsupp_single_shift_symmetry.shift m I hI i j hij (fun x y => x - y)
    have h' : ∑ α ∈ I, ((α i : ℝ) * ((α j : ℝ) + 1) * (((α i : ℝ) - 1) - ((α j : ℝ) + 1))
        - (α j : ℝ) * ((α i : ℝ) + 1) * ((α i : ℝ) - α j)) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]; exact h
    have e : ∀ α ∈ I, ((α i : ℝ) * ((α j : ℝ) + 1) * (((α i : ℝ) - 1) - ((α j : ℝ) + 1))
        - (α j : ℝ) * ((α i : ℝ) + 1) * ((α i : ℝ) - α j)) =
        (α i : ℝ) * α i + (α j : ℝ) * α j - 4 * ((α i : ℝ) * α j) - 2 * (α i : ℝ) := by
      intro α _; ring
    rw [Finset.sum_congr rfl e] at h'
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h'
    simpa [hS, hT] using h'
  have height_bound_bilinear : ∀ k, ∑ l, T k l = m * S k := by
    intro k
    simp only [hT, hS]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α hα
    rw [← Finset.mul_sum, hsum α hα]; ring
  have h_sum_bound_11 : ∀ k, ρ * S k = m * N := by
    intro k
    have h1 : ∑ l, S l = m * N := by
      simp only [hS]; rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl hsum]; simp [hN, mul_comm]
    rw [← h1, hρ]
    simp [Finset.sum_congr rfl (fun l _ => hS1 l k)]
  have key : ∀ i j, ρ * (ρ + 1) * T i j =
      N * (m * (m + ρ) * (if i = j then 1 else 0) + m * (m - 1)) := by
    intro i j
    have hoff : ∀ l, l ≠ i → T i l = (T i i - S i) / 2 := by
      intro l hl
      have := hB1 i l (Ne.symm hl)
      rw [hA1 l i] at this; linarith
    have hr := height_bound_bilinear i
    have hr' : ∑ l, T i l = ρ * ((T i i - S i) / 2) + (T i i + S i) / 2 := by
      have : ∀ l, T i l = (T i i - S i) / 2 + (if l = i then (T i i + S i) / 2 else 0) := by
        intro l
        by_cases hl : l = i
        · subst hl; simp; ring
        · simp [hl, hoff l hl]
      rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib]
      simp [hρ]
    have hA : ρ * (ρ + 1) * T i i = N * (m * (m + ρ) + m * (m - 1)) := by
      have h1 : ρ * (T i i - S i) + T i i + S i = 2 * m * S i := by linarith
      linear_combination ρ * h1 + (2 * m + ρ - 1) * h_sum_bound_11 i
    by_cases hij : i = j
    · subst hij; simp; linear_combination hA
    · simp only [hij, ↓reduceIte]
      rw [hoff j (Ne.symm hij)]
      linear_combination hA / 2 - (ρ + 1) / 2 * h_sum_bound_11 i
  have lhs : ρ * (ρ + 1) * ∑ α ∈ I, ∑ i, ∑ j, (α i : ℝ) * α j * b i j =
      ∑ i, ∑ j, b i j * (ρ * (ρ + 1) * T i j) := by
    simp only [hT, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro α _
    ring
  rw [lhs]
  simp only [key]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

end bounded_height_framework.scheme_height_bounds.integral_element_structure
