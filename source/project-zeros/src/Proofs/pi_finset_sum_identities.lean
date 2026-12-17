module

public import Mathlib

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds.pi_finset_sum_identities

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem pi_finset_product_sum_factorization (t : ι → Finset α) (p g : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∏ k, g k (c k) =
      ∏ k, ∑ o ∈ t k, p k o * g k o := by
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib.symm

theorem pi_finset_product_sums_to_one (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) :
    ∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k) = 1 := by
  have h := pi_finset_product_sum_factorization t p (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, hp1] at h
  exact h

theorem pi_finset_marginal_single_coord (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1)
    (i : ι) (f : α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * f (c i) = ∑ o ∈ t i, p i o * f o := by
  have h := pi_finset_product_sum_factorization t p (fun k o => if k = i then f o else 1)
  have e1 : ∀ c : ι → α, (∏ k, (if k = i then f (c k) else 1)) = f (c i) := fun c => by
    simp [Finset.prod_ite_eq']
  simp only [e1] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk, hp1]
  · simp

theorem pi_finset_independent_two_coords (t : ι → Finset α) (p : ι → α → ℝ)
    (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) {i l : ι} (zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l) (f h : α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (f (c i) * h (c l)) =
      (∑ o ∈ t i, p i o * f o) * ∑ o ∈ t l, p l o * h o := by
  have H := pi_finset_product_sum_factorization t p
    (fun k o => (if k = i then f o else 1) * (if k = l then h o else 1))
  have e1 : ∀ c : ι → α, (∏ k, ((if k = i then f (c k) else 1) * (if k = l then h (c k) else 1))) =
      f (c i) * h (c l) := fun c => by
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  simp only [e1] at H
  rw [H, Fintype.prod_eq_mul i l zero_set_degree_bound_degree_bounds_and_linear_dependence]
  · simp [zero_set_degree_bound_degree_bounds_and_linear_dependence, zero_set_degree_bound_degree_bounds_and_linear_dependence.symm]
  · intro k hk
    simp [hk.1, hk.2, hp1]

theorem pi_finset_sum_linearity (t : ι → Finset α) (p : ι → α → ℝ) (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1)
    (a : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, a i (c i) = ∑ i, ∑ o ∈ t i, p i o * a i o := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => pi_finset_marginal_single_coord t p hp1 i (a i)

theorem pi_finset_product_of_sums_expansion (t : ι → Finset α) (p : ι → α → ℝ)
    (hp1 : ∀ k, ∑ o ∈ t k, p k o = 1) (a b : ι → α → ℝ) :
    ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l)) =
      (∑ i, ∑ o ∈ t i, p i o * a i o) * (∑ l, ∑ o ∈ t l, p l o * b l o) -
        ∑ i, (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t i, p i o * b i o) +
        ∑ i, ∑ o ∈ t i, p i o * (a i o * b i o) := by
  have exp_nilpotent_intertiner : ∀ c : ι → α, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l)) =
      ∑ i, ∑ l, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) := fun c => by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  have key : ∀ i l, ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) =
      (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t l, p l o * b l o) +
        (if i = l then ∑ o ∈ t i, p i o * (a i o * b i o) -
          (∑ o ∈ t i, p i o * a i o) * (∑ o ∈ t i, p i o * b i o) else 0) := by
    intro i l
    by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : i = l
    · subst zero_set_degree_bound_degree_bounds_and_linear_dependence
      rw [if_pos rfl, pi_finset_marginal_single_coord t p hp1 i (fun o => a i o * b i o)]
      ring
    · rw [if_neg zero_set_degree_bound_degree_bounds_and_linear_dependence, add_zero, pi_finset_independent_two_coords t p hp1 zero_set_degree_bound_degree_bounds_and_linear_dependence (a i) (b l)]
  calc ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ((∑ i, a i (c i)) * ∑ l, b l (c l))
      = ∑ i, ∑ l, ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (a i (c i) * b l (c l)) := by
        rw [Finset.sum_congr rfl fun c _ => exp_nilpotent_intertiner c, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_sub_distrib, Finset.sum_mul_sum]
        ring

theorem finset_sum_swap_multiplication {γ β : Type*} (s : Finset γ) (A : Finset β) (P : γ → ℝ)
    (f : β → γ → ℝ) : ∑ c ∈ s, P c * ∑ x ∈ A, f x c = ∑ x ∈ A, ∑ c ∈ s, P c * f x c := by
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem finset_sum_factor_constant {γ : Type*} (s : Finset γ) (P : γ → ℝ) (L : ℝ) (f : γ → ℝ) :
    ∑ c ∈ s, P c * (L * f c) = L * ∑ c ∈ s, P c * f c := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end spectral_character_approximation.bump_function_integral_bounds.pi_finset_sum_identities
