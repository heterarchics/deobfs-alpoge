import Proofs.nullstellensatz_height_lift

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open bounded_height_framework MvPolynomial NumberField _root_.diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition
  multivariate_polynomial_homogeneous.recursive_system_structure
open Fintype (card)

def algebraic_independence_extension_property : Prop := height_bound_framework_3.recursive_height_bound_chain.extension_property_height_reduction_system →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) (fun i => height_bound_framework_3.recursive_height_bound_chain.subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : bounded_height_framework.V.ring_hom_extension_data K F),
        height_bound_framework_3.is_inversely_closed z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e)
          (fun i => height_bound_framework_3.recursive_height_bound_chain.subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def polynomial_nonvanishing_bound_algebraic_independence_height_bounds_2 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), main_estimates_and_descent g q → height_bound_framework_3.recursive_height_bound_chain.subst c q ≠
      0 →
    aeval t (height_bound_framework_3.recursive_height_bound_chain.subst c q) = 0 → small_height_root_exists g ((g + 1) * (1 + ∑ k, ht (c
        k))) t

def schanuel_type_transfer_property (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → main_estimates_and_descent g θ →
      bounded_univariate_poly_of_mv g W →
  bounded_univariate_poly_of_mv g B → (∀ l, bounded_univariate_poly_of_mv g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, main_estimates_and_descent g (num f) ∧ main_estimates_and_descent g (den f) ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x (den f) ≠ 0) →
  polynomial_eval_via_hom (algebraMap F K ∘ c) (x ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x θ) W = 0 →
  multivariate_polynomial_homogeneous.recursive_system_structure.polynomial_coefficient_vanishing_integral_over_ideal (algebraMap F K ∘ c) (x ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x θ) W
      →
  polynomial_eval_via_hom (algebraMap F K ∘ c) (x ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, polynomial_eval_via_hom (algebraMap F K ∘ c) (x ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x θ) B
      * x l =
    polynomial_eval_via_hom (algebraMap F K ∘ c) (x ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x θ) (A l))
        →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym
        : Ψ → Φ),
      is_basis_x (G^[4] g) 𝓜 (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c) ∧ 𝓜.W = W ∧
      hensel_lifting_filtration.is_solution_def 𝓜 (algebraMap F K ∘ c) (x ∘ e) (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K
          ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        ideal_vanishes_at_point_multivariate_polynomial_homogeneous (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c) c'' → hensel_lifting_filtration.is_solution_def 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' (v' ∘ co) (den f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' (v' ∘ co) (num
                f)) ∧
          ∀ h, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) x h = 0 → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' (v' ∘ co) h = 0

def schanuel_consequence_from_transfer : Prop := multivariate_polynomial_homogeneous.recursive_system_structure.algebraic_independence_preservation_integral_over_ideal → multivariate_polynomial_homogeneous.recursive_system_structure.valuation_transfer_property_integral_over_ideal → ∀ a
    G, dominates_tower a G →
    resultant_height_bounds_3 G → schanuel_type_transfer_property G

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
