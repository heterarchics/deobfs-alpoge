module
public import Mathlib
public import Proofs.integral_closure_properties

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

open MvPolynomial

def linear_independence_submodule : Prop :=
  ∀ (k V : Type) [Field k] [Infinite k] [AddCommGroup V] [Module k V] (U : Submodule k V)
    (T : Finset ℤ) (x : ℤ → V), (∀ c : k, c ≠ 0 → ∑ i ∈ T, (c ^ i) • x i ∈ U) → ∀ i ∈ T, x i ∈ U

def weighted_homogeneous_integral_decomposition : Prop :=
  ∀ (σ : Type) [Fintype σ] (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ)) [𝔭.IsPrime],
    (∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭) →
    ∀ x : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭),
      IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) x →
      ∃ (h : MvPolynomial σ ℚ) (d : ℕ), h.IsWeightedHomogeneous w d ∧ h ∉ 𝔭 ∧
        ∃ (T : Finset ℕ) (s : ℕ → MvPolynomial σ ℚ), (∀ m, (s m).IsWeightedHomogeneous w m) ∧
          x = ∑ m ∈ T, algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
              (Ideal.Quotient.mk 𝔭 (s m)) /
            algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h) ∧
          ∀ m ∈ T, IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
            (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (s m)) /
              algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h))

def integrally_closed_extension : Prop :=
  ∀ (σ : Type) [Fintype σ] (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ)), 𝔭.IsPrime →
    (∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭) →
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (J : Ideal (MvPolynomial (σ ⊕ η) ℚ)),
      J.IsPrime ∧ J.comap (rename Sum.inl) = 𝔭 ∧
      (∀ P ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim w wt) m P ∈ J) ∧
      (∀ y, ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, Q ∉ 𝔭 ∧
        X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ J) ∧
      IsIntegrallyClosed (MvPolynomial (σ ⊕ η) ℚ ⧸ J)

def main_implication_chain_a_integral_closure_weighted_homogeneous : Prop :=
  integral_closure_full_properties_integral_closure_weighted_homogeneous_3 → linear_independence_submodule → weighted_homogeneous_integral_decomposition

def main_implication_chain_b_integral_closure_weighted_homogeneous : Prop :=
  integral_closure_full_properties_integral_closure_weighted_homogeneous_3 → weighted_homogeneous_integral_decomposition → integrally_closed_extension

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
