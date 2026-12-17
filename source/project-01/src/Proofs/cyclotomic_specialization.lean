module
public import Proofs.fraction_ring_theta_transformations

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

structure ConeData.cyclotomic_specialization_structure {g M : ℕ} (T : ConeData g M) : Prop where
  h_cyclotomic_eq : T.Φ = Polynomial.cyclotomic (8 * M ^ 2) ℤ
  prod_pow_units_mem_subgroup : ∀ σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M, parity_preserving_map σ → product_over_parity_maps M σ ≠ 0 →
    ∃ k, T.ρ (T.ch k) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ).1
  ideal_membership_cond : ∀ f : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, T.ch T.k₂ * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁} →
    ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁}

end bounded_height_framework_2.gaussian_theta_transformations
