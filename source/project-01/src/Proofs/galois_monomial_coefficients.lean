module

public import Proofs.theta_series_construction

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private lemma sum_elim_X_coefficient_identity (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) :
    Sum.elim (fun c => C (ε c) * X (Sum.inl (σ c)))
        (fun c => C (ε c) * X (Sum.inr (σ c))) x =
      (C (Sum.elim ε ε x) * X (Sum.map σ σ x) :
        MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) := by
  cases x <;> rfl

private lemma bidegree_component_equiv_monomial (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (a : ℂ) :
    permuted_aeval_hom σ ε (monomial m a) =
      monomial (m.mapDomain (Sum.map σ σ)) (a * ∏ x ∈ m.support, Sum.elim ε ε x ^ m x) := by
  rw [permuted_aeval_hom, aeval_monomial]
  simp only [sum_elim_X_coefficient_identity, mul_pow, ← C_pow]
  rw [Finsupp.prod, Finset.prod_mul_distrib, ← map_prod, monomial_eq,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod, C_mul, algebraMap_eq]
  ring

private lemma coeff_sum_monomial_mapDomain_injective {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : α →₀ ℕ}
    (hm : m ∈ S) : (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff (m.mapDomain f) = c m := by
  rw [coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, ite_eq_left_iff]
    exact fun h => absurd rfl h
  · intro n _ hn
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (Finsupp.mapDomain_injective hf h) hn
  · exact fun h => absurd hm h

private lemma monomial_sum_coeff_zero_outside_image {α β : Type*} [DecidableEq β] {f : α → β}
    (S : Finset (α →₀ ℕ)) (c : (α →₀ ℕ) → ℂ) {m : β →₀ ℕ}
    (hm : m ∉ S.image (Finsupp.mapDomain f)) :
    (∑ n ∈ S, monomial (n.mapDomain f) (c n)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd (Finset.mem_image.2 ⟨n, hn, h⟩) hm

public theorem galois_equivariance_implies_polynomial_action_gaussian_theta_transformations_3 : galois_equivariance_implies_polynomial_action_gaussian_theta_transformations_2 := by
  intro g M hM hfin h_const_apply φ k hk hφ σ hσ P A v
  classical
  have hf : Function.Injective (Sum.map σ σ) :=
    Sum.map_injective.2 ⟨σ.injective, σ.injective⟩
  have hQ : permuted_aeval_hom σ (twisting_factor M k) (P.map (φ : ℂ →+* ℂ)) =
      ∑ m ∈ P.support, monomial (m.mapDomain (Sum.map σ σ))
        (φ (P.coeff m) *
          ∏ x ∈ m.support, Sum.elim (twisting_factor M k) (twisting_factor M k) x ^ m x) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, map_monomial, bidegree_component_equiv_monomial]
    rfl
  unfold mv_poly_theta_eval
  rw [hQ, map_sum]
  rw [Finset.sum_subset (s₂ := P.support.image (Finsupp.mapDomain (Sum.map σ σ)))]
  · rw [Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_sum_monomial_mapDomain_injective hf _ _ hm, map_mul,
      h_const_apply hfin φ k hk hφ σ hσ m A v, mul_assoc]
  · intro m hm
    by_contra h
    exact (mem_support_iff.1 hm) (monomial_sum_coeff_zero_outside_image _ _ h)
  · intro m _ hm
    rw [notMem_support_iff.1 hm, zero_mul]

end bounded_height_framework_2.gaussian_theta_transformations
