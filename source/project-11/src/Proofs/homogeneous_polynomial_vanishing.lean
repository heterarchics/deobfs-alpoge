import Proofs.wronskian_height_approximation
import Proofs.height_one_valuation_isometry

noncomputable section

namespace multivariate_polynomial_homogeneous

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module number_field_height_closure
open _root_.diophantine_approximation_height_bounds (ht)

def mv_polynomial_eval_hom_multivariate_polynomial_homogeneous {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def polynomial_eval_via_hom {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) Θ

def ideal_vanishes_at_point_multivariate_polynomial_homogeneous {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) :
    Prop :=
  ∀ g ∈ I, aeval c g = 0

def small_height_root_exists {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧
    eval t H = 0

def logarithmic_height_sum_multivariate_polynomial_homogeneous {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) : ℝ :=
  -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) +
    ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure auxiliary_polynomial_data_multivariate_polynomial_homogeneous (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace auxiliary_polynomial_data_multivariate_polynomial_homogeneous

variable {γ σ ν ζ φ : Type} (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ)

def separable_root_condition_separable_witt_p_adic_height (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D ≠ 0 → polynomial_eval_via_hom c x Θ 𝒜.W = 0 →
    polynomial_eval_via_hom c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def witte_vector_evaluation_identity (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ)
    (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : witt_vector_family p (σ ⊕ ν) S)
    (Θ β : WittVector p S) (Z : witt_vector_family p ζ S),
    let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D).coeff 0 ≠ 0 → polynomial_eval_via_hom c' x Θ 𝒜.W = 0 →
    (∀ i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * Z i = polynomial_eval_via_hom c' x Θ (𝒜.z f i)) →
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x 𝒜.D * β = polynomial_eval_via_hom c' x Θ (𝒜.β f) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ =
      β.coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ Z R

def p_adic_factorization_property (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
    ∃ (m : ℕ) (Q A : Fin m → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n)
      (R : Fin m → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) (h : MvPolynomial σ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ 𝒜.witte_vector_evaluation_identity p n c f (Q i) (R i f)

def archimedean_height_bound_separable_witt_p_adic_height (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
      (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D ≠ 0 →
      polynomial_eval_via_hom c t ϑ 𝒜.W = 0 → (∀ f, polynomial_eval_via_hom c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (polynomial_eval_via_hom c t ϑ (𝒜.z (b w) i) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (polynomial_eval_via_hom c t ϑ (𝒜.z (a v) i) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) ≤ 1) →
      δ * J ≤ logarithmic_height_sum_multivariate_polynomial_homogeneous (fun f => polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) a b →
      small_height_root_exists e (r * J) fun l => t (.inl l)

end auxiliary_polynomial_data_multivariate_polynomial_homogeneous

def main_parametric_statement_multivariate_polynomial_homogeneous (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ),
    q 𝒜.W.natDegree → 0 < n → 𝒜.separable_root_condition_separable_witt_p_adic_height I → 𝒜.p_adic_factorization_property I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.archimedean_height_bound_separable_witt_p_adic_height I d e δ C

def root_system_properties_multivariate_polynomial_homogeneous {γ Φ B : Type} {s : ℕ} (𝓜 : recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
    IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl) → polynomial_eval_via_hom c T Θ 𝓜.W = 0 →
    (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl * v f = polynomial_eval_via_hom c T Θ (𝓜.el f)) →
    IsUnit (polynomial_eval_via_hom c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (𝓜.option_elim_map_recursive_system_solution v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (𝓜.option_elim_map_recursive_system_solution v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (𝓜.option_elim_map_recursive_system_solution v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.lattice_elem_from_scalars β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.lattice_elem_from_scalars (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def existence_of_special_elements_multivariate_polynomial_homogeneous {γ Φ B : Type} {s : ℕ} (𝓜 : recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c → IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl) → polynomial_eval_via_hom c T Θ 𝓜.W = 0 →
    (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl * v f = polynomial_eval_via_hom c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c T 𝓜.dl = 1 ∧
      v e * polynomial_eval_via_hom c T Θ (Polynomial.derivative 𝓜.W) = 1

def density_set_vanishing_polynomial (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : recursive_system_structure γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)), 0 < s → root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c →
          (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) →
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl ≠ 0 → polynomial_eval_via_hom c t ϑ 𝓜.W = 0 →
          (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl * v f = polynomial_eval_via_hom c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              bounded_height_framework.V.weighted_log_height (fun β => (v (𝓜.lattice_elem_from_scalars β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            small_height_root_exists e (r * J) t

def implies_property_two : Prop := ∀ 𝒟, density_set_vanishing_polynomial 𝒟 → liouville_type_approximation 𝒟

end multivariate_polynomial_homogeneous
