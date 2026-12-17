module
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private theorem bidegree_component_coeff (d e : ℕ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (n : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) :
    (double_weighted_homogeneous_component d e P).coeff n =
      if left_degree n = d ∧ right_degree n = e then P.coeff n else 0 := by
  classical
  unfold double_weighted_homogeneous_component
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : P.coeff n = 0
  · simp [h]
  · simp [Finset.mem_filter, mem_support_iff, h]

private theorem bidegree_component_additive (d e : ℕ)
    (P Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    double_weighted_homogeneous_component d e (P + Q) = double_weighted_homogeneous_component d e P + double_weighted_homogeneous_component d e Q := by
  ext n
  by_cases hc : left_degree n = d ∧ right_degree n = e <;>
    simp [bidegree_component_coeff, hc]

private theorem bidegree_component_monomial (d e : ℕ)
    (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (a : ℂ) :
    double_weighted_homogeneous_component d e (monomial m a) =
      if left_degree m = d ∧ right_degree m = e then monomial m a else 0 := by
  ext n
  rw [bidegree_component_coeff, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn
    by_cases hc : left_degree m = d ∧ right_degree m = e <;> simp [hc]
  · by_cases hc : left_degree m = d ∧ right_degree m = e <;> simp [hc, coeff_monomial, hmn]

private theorem bidegree_component_equiv_monomial (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (a : ℂ) :
    permuted_aeval_hom σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * m.prod fun x k => Sum.elim ε ε x ^ k) := by
  have key : ∀ x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M,
      Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
        (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
          MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) := by
    rintro (c | c) <;> rfl
  rw [permuted_aeval_hom, aeval_monomial, monomial_eq, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp only [key, mul_pow, Finsupp.prod_mul, algebraMap_eq, C_mul, map_finsuppProd, map_pow]
  ring

private theorem first_bidegree_invariant_under_equiv (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) :
    left_degree (m.mapDomain (Sum.map σ σ)) = left_degree m := by
  unfold left_degree
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inl c)

private theorem second_bidegree_invariant_under_equiv (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) :
    right_degree (m.mapDomain (Sum.map σ σ)) = right_degree m := by
  unfold right_degree
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply_of_injective
    (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩) m (Sum.inr c)

theorem main_result_97 (g M : ℕ) : coefficient_extraction_commutes_with_galois g M := by
  intro φ σ ε P d e
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [map_monomial, bidegree_component_equiv_monomial, bidegree_component_monomial, bidegree_component_monomial,
      first_bidegree_invariant_under_equiv, second_bidegree_invariant_under_equiv]
    split_ifs
    · rw [map_monomial, bidegree_component_equiv_monomial]
    · simp
  | add p q hp hq =>
    simp only [map_add, bidegree_component_additive, hp, hq]

end bounded_height_framework_2.gaussian_theta_transformations
