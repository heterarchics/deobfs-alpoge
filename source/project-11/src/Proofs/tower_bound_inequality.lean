import Proofs.separation_variable_elimination

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.linear_implication_chain
open bounded_height_framework bounded_height_framework.V _root_.diophantine_approximation_height_bounds

theorem plus_two_bounded_by_l {g d : ℕ} (hd : d ≤ g) :
    d + (d + (2 * g + 1) ^ d * (d ^ d + 1) ^ (d * d + 1 + 1)) ≤ 2 ^ (g + 3) ^ 4 := by
  have hg : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have h₁ : (2 * g + 1) ^ d ≤ 2 ^ ((g + 1) * g) := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left (show 2 * g + 1 ≤ 2 ^ (g + 1) by rw [pow_succ]; omega) d).trans ?_
    exact Nat.pow_le_pow_right (by positivity) hd
  have h₂ : d ^ d + 1 ≤ 2 ^ (g * g + 1) := by
    have h : d ^ d ≤ 2 ^ (g * g) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (show d ≤ 2 ^ g by omega) d).trans
          (Nat.pow_le_pow_right (by positivity) hd)
    have h' : 1 ≤ 2 ^ (g * g) := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have h₃ : (d ^ d + 1) ^ (d * d + 1 + 1) ≤ 2 ^ ((g * g + 1) * (g * g + 2)) := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left h₂ _).trans (Nat.pow_le_pow_right (by positivity) ?_)
    have := Nat.mul_le_mul hd hd
    omega
  have h₄ : (2 * g + 1) ^ d * (d ^ d + 1) ^ (d * d + 1 + 1) ≤
      2 ^ ((g + 1) * g + (g * g + 1) * (g * g + 2)) := by
    exact (Nat.mul_le_mul h₁ h₃).trans_eq (pow_add 2 _ _).symm
  generalize hE : (g + 1) * g + (g * g + 1) * (g * g + 2) = E at h₄
  have h₅ : g + 1 ≤ E := by nlinarith
  have h₆ : E + 1 ≤ (g + 3) ^ 4 := by nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  have h₇ : 2 ^ (g + 1) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos h₅
  have h₈ : 2 ^ (E + 1) ≤ 2 ^ (g + 3) ^ 4 := Nat.pow_le_pow_right two_pos h₆
  rw [pow_succ] at h₇ h₈
  omega

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.linear_implication_chain

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V MvPolynomial _root_.diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding linear_implication_chain
open Fintype (card)

theorem tower_bound_exported : linear_implication_chain := by
  intro f_is_additive speed g d hd
  have mono : ∀ {a b : ℕ} {P : MvPolynomial (Fin d) ℤ}, a ≤ b → main_estimates_and_descent a P → main_estimates_and_descent b P :=
      fun {a b P} =>
    (f_is_additive (Fin d) (Fin d) a b P P).1
  let lam : (Fin d → Fin (2 * g + 1)) → Fin d → ℤ := fun f a => ((f a : ℕ) : ℤ) - g
  let x : (Fin d → Fin (2 * g + 1)) → MvPolynomial (Fin d) ℤ := fun f => ∑ a, C (lam f a) * X a
  have hX : ∀ a : Fin d, main_estimates_and_descent 1 (X a : MvPolynomial (Fin d) ℤ) :=
      (f_is_additive (Fin d) (Fin d) 0 0 0 0).2.2.1
  have hx : ∀ f, main_estimates_and_descent ((g + 1 + 2) ^ 2) (x f) := by
    intro f
    have hg : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
    have term : ∀ a ∈ (Finset.univ : Finset (Fin d)), main_estimates_and_descent (g + 1) (C (lam f a) * X a) := by
      intro a _
      have hC := (f_is_additive (Fin d) (Fin d) g 0 0 0).2.2.2.1 (lam f a)
          (by have := (f a).isLt; simp only [lam]; omega)
      exact (f_is_additive (Fin d) (Fin d) g 1 (C (lam f a)) (X a)).2.2.2.2.2.2.1 hC (hX a)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := f_is_additive (Fin d) (Fin d) (g + 1) 0 0 0
    have := (hsum Finset.univ (fun a => C (lam f a) * X a) term).1
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact mono (by nlinarith) this
  choose ξ tail_in_ball h_diff_at using fun f => speed (g + 1) d (x f) (by omega) (hx f)
  have e : g + 1 + 2 = g + 3 := by omega
  rw [e] at tail_in_ball h_diff_at
  refine ⟨Fin d ⊕ ((Fin d → Fin (2 * g + 1)) × (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1))),
    inferInstance, Sum.elim X fun p => ξ p.1 p.2, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
        Fintype.card_fin]
    exact plus_two_bounded_by_l hd
  · rintro (a | p)
    · have h1 : 1 ≤ sub_fin_succ 2 ((g + 3) ^ 4) := Nat.one_le_two_pow
      exact mono h1 (hX a)
    · exact tail_in_ball p.1 p.2
  · refine ⟨fun a => ⟨Sum.inl a, rfl⟩, fun l hl => ?_⟩
    let f : Fin d → Fin (2 * g + 1) := fun a => ⟨(l a + g).toNat, by have := hl a; omega⟩
    have hf : lam f = l := funext fun a => by have := hl a; simp only [lam, f]; omega
    have hd' := h_diff_at f
    simp only [x, hf] at hd'
    intro F _ w θ Λ z β r chain_from_atTop_convergence hz hΛ hξ hr
    exact hd' F w θ Λ z β r chain_from_atTop_convergence hz hΛ (fun i => hξ (Sum.inr (f, i))) hr

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
