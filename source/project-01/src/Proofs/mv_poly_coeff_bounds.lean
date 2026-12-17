module
public import Proofs.vanishing_lift_ideals

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem nat_abs_coeff_sum_le_add {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  have e : ∀ r : MvPolynomial σ ℤ, r.support ⊆ p.support ∪ q.support →
      ∑ a ∈ r.support, (r.coeff a).natAbs = ∑ a ∈ p.support ∪ q.support, (r.coeff a).natAbs := by
    intro r hr
    refine Finset.sum_subset hr fun a _ ha => ?_
    rw [notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [e _ support_add, e p Finset.subset_union_left, e q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)

private theorem mv_poly_finset_sum_coeff_bound {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ s, f i).support, ((∑ i ∈ s, f i).coeff a).natAbs ≤
      ∑ i ∈ s, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_coeff_sum_le_add _ _).trans (Nat.add_le_add_left ih _)

private theorem monomial_representation_of_sigma {η : Type} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) :
    (monomial_product_gaussian_theta_transformations σ : MvPolynomial (derivation_rank_kernel_structure g M ⊕ η) ℤ) =
      monomial (∑ s, Finsupp.single (Sum.inl (σ s)) 1) 1 := by
  rw [monomial_sum_one]
  rfl

private theorem card_eq_four_pow_g : card (derivation_rank_kernel_structure g 2) = 4 ^ g := by
  simp only [derivation_rank_kernel_structure, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
  norm_num

private theorem bounded_coefficient_divisibility {η : Type} {b : ℕ} (n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ)
    (hn : ∀ σ, (n σ).natAbs ≤ b) :
    bounded_height_number_field_conditions (4 ^ g + card (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) * b) (polynomial_from_integer_function (η := η) n) := by
  classical
  unfold polynomial_from_integer_function
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, monomial_product_gaussian_theta_transformations]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, Finset.card_univ, card_eq_four_pow_g, smul_eq_mul, mul_one]
    omega
  · refine (mv_poly_finset_sum_coeff_bound _ _).trans ?_
    have h1 : ∀ σ, ∑ a ∈ (C (n σ) * monomial_product_gaussian_theta_transformations (η := η) σ).support,
        ((C (n σ) * monomial_product_gaussian_theta_transformations (η := η) σ).coeff a).natAbs ≤ b := by
      intro σ
      rw [monomial_representation_of_sigma, C_mul_monomial, mul_one]
      exact (Finset.sum_le_sum_of_subset support_monomial_subset).trans (by simpa using hn σ)
    refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
theorem weighted_homogeneous_polynomial_decomposition (P : structure_weighted_generators g M) {B : ℕ} (n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ)
    (hn₂ : ∀ σ, n₂ σ ≠ 0 → parity_preserving_map σ) (h₂ : weighted_sum_element_gaussian_theta_transformations M n₂ ≠ 0) (hB : ∀ σ, (n₂ σ).natAbs ≤ B)
    (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) (h_convolution : parity_preserving_map σ₀)
    (h₀ : (product_over_parity_maps M σ₀).1 ≠ 0) :
    ∃ (r : ℕ) (ch : Fin r → MvPolynomial P.witt_eval2_map_commute ℤ), r ≤ card (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) + 1 ∧
      (∀ k, bounded_height_number_field_conditions (4 ^ g + card (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) * (B + 1)) (ch k)) ∧
      (∀ k, (ch k).IsWeightedHomogeneous P.action_2 (4 ^ g)) ∧
      (∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ, (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n)) ∧
      (∀ k, aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) ≠ 0) ∧
      (∀ σ, parity_preserving_map σ → (product_over_parity_maps M σ).1 ≠ 0 → ∃ k,
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1) ∧
      ∃ k₁ k₂, aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₁) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 ∧
        aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k₂) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) := by
  classical
  let option_derivation : Option {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M //
      parity_preserving_map σ ∧ (product_over_parity_maps M σ).1 ≠ 0} → (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ :=
    fun o => o.elim n₂ fun σ τ => if τ = σ.1 then 1 else 0
  have h_parity_preserving_2 : ∀ o σ, option_derivation o σ ≠ 0 → parity_preserving_map σ := by
    rintro (_ | ⟨σ', hσ', _⟩) σ h
    · exact hn₂ σ h
    · by_cases hs : σ = σ'
      · exact hs ▸ hσ'
      · simp [option_derivation, hs] at h
  have hnB : ∀ o σ, (option_derivation o σ).natAbs ≤ B + 1 := by
    rintro (_ | σ') σ
    · exact (hB σ).trans (Nat.le_succ B)
    · dsimp only [option_derivation, Option.elim]
      split_ifs <;> simp
  have hte : ∀ σ', weighted_sum_element_gaussian_theta_transformations M (option_derivation (some σ')) = (product_over_parity_maps M σ'.1).1 := by
    intro σ'
    simp [option_derivation, weighted_sum_element_gaussian_theta_transformations]
  have hnz : ∀ o, weighted_sum_element_gaussian_theta_transformations M (option_derivation o) ≠ 0 := by
    rintro (_ | σ')
    · exact h₂
    · rw [hte]
      exact σ'.2.2
  let e := Fintype.equivFin (Option {σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M //
    parity_preserving_map σ ∧ (product_over_parity_maps M σ).1 ≠ 0})
  refine ⟨_, fun k => polynomial_from_integer_function (option_derivation (e.symm k)), ?_, fun k => bounded_coefficient_divisibility _ (hnB _),
    fun k => P.polynomial_weighted_homogeneous _,
    fun k => ⟨_, h_parity_preserving_2 _, P.aeval_polynomial_sum _⟩, fun k => ?_, fun σ hσ h_sigma_exists_2 => ⟨e (some ⟨σ, hσ, h_sigma_exists_2⟩), ?_⟩,
    e (some ⟨σ₀, h_convolution, h₀⟩), e none, ?_, ?_⟩
  · rw [Fintype.card_option]
    exact Nat.add_le_add_right (Fintype.card_subtype_le _) 1
  · rw [P.aeval_polynomial_sum]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))).2 (hnz _)
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_polynomial_sum, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_polynomial_sum, hte]
  · simp only [Equiv.symm_apply_apply]
    rw [P.aeval_polynomial_sum]
    rfl

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
