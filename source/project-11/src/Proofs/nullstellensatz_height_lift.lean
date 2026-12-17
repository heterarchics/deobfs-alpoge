import Proofs.witt_vector_monomial_evaluation_2
import Proofs.hilbert_nullstellensatz_heights
import Proofs.height_reduction_system

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial NumberField _root_.diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def growth_function_dominance : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, main_estimates_and_descent g (A m l)) →
    (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) → ∃ y : ι → MvPolynomial π ℤ,
      (∀ l, main_estimates_and_descent (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧ ∀ m, ∑ l,
          aeval p (A m l) * aeval p (y l) = 0

def polynomial_annihilator_existence : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, main_estimates_and_descent g (ρ i)) → main_estimates_and_descent g h → jacobian_nondegeneracy_algebraic_independence_bounding T
      (fun i => height_bound_framework_3.recursive_height_bound_chain.subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, main_estimates_and_descent (G g) P ∧ height_bound_framework_3.recursive_height_bound_chain.subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (height_bound_framework_3.recursive_height_bound_chain.subst p h)) fun t => x t)
          (height_bound_framework_3.recursive_height_bound_chain.subst p P) = 0

def divisor_coefficient_height_bound : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  (P W : MvPolynomial ι F) (h : ℝ), card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g →
    (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) → ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def height_bounded_extension {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def growth_function_lower_bounds : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, main_estimates_and_descent g (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e)
      (fun i => height_bound_framework_3.recursive_height_bound_chain.subst c (ρ i)) x →
    AlgebraicIndependent F (x ∘ e) → ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ')
        (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      height_bounded_extension c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ main_estimates_and_descent (G g) θ ∧ bounded_univariate_poly_of_mv (G g) W ∧
          bounded_univariate_poly_of_mv (G g) B ∧
      (∀ l, bounded_univariate_poly_of_mv (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c'' x θ
      polynomial_eval_via_hom c'' (x ∘ e) ϑ W = 0 ∧ multivariate_polynomial_homogeneous.recursive_system_structure.polynomial_coefficient_vanishing_integral_over_ideal c'' (x ∘ e) ϑ W ∧
          polynomial_eval_via_hom c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, polynomial_eval_via_hom c'' (x ∘ e) ϑ B * x l = polynomial_eval_via_hom c'' (x ∘ e) ϑ (A l)

def resultant_height_bounds_3 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → bounded_univariate_poly_of_mv g W → bounded_univariate_poly_of_mv g b →
      polynomial_eval_via_hom c t ϑ W = 0 →
  multivariate_polynomial_homogeneous.recursive_system_structure.polynomial_coefficient_vanishing_integral_over_ideal c t ϑ W → polynomial_eval_via_hom c t ϑ b ≠ 0 →
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), main_estimates_and_descent (G g) q ∧
        bounded_univariate_poly_of_mv (G g) b' ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t q ≠ 0 ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t q =
            polynomial_eval_via_hom c t ϑ b' * polynomial_eval_via_hom c t ϑ b

def rational_function_separation_witt_vector_approximation_2 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) →
  jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) (fun i => height_bound_framework_3.recursive_height_bound_chain.subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, main_estimates_and_descent g (num f) ∧ main_estimates_and_descent g (den f) ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (num f) ≠ 0 ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x
      (den f) ≠ 0) →
    small_height_root_exists (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : number_field_height_closure.recursive_system_structure γ' s Φ Unit) (c' : γ'
        → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), height_bounded_extension c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      is_basis_x (G g) 𝓜 (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c') ∧ hensel_lifting_filtration.is_solution_def 𝓜 c' (x ∘ e) ϑ v
          ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        ideal_vanishes_at_point_multivariate_polynomial_homogeneous (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c') c'' → hensel_lifting_filtration.is_solution_def 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c'' ∘ j) (v' ∘ co) (den f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c'' ∘ j) (v' ∘
                co) (num f)) ∧
          ∀ h, main_estimates_and_descent g h → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x h = 0 → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c'' ∘ j) (v' ∘ co) h = 0

def base_case_implication_number_field_approximation_and_witt_vectors : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → growth_function_dominance G → polynomial_annihilator_existence a G'
def divisor_height_prop_from_growth : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds.log_height_bounds_2 G →
    bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G →
    divisor_coefficient_height_bound a G'
def intermediate_field_evaluation : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G →
    polynomial_annihilator_existence a G →
    divisor_coefficient_height_bound a G → growth_function_lower_bounds a G'
def main_implication_statement_witt_vector_approximation_2 : Prop := height_bound_framework_3.recursive_height_bound_chain.extension_property_height_reduction_system → multivariate_polynomial_homogeneous.recursive_system_structure.algebraic_independence_preservation_integral_over_ideal →
    multivariate_polynomial_homogeneous.recursive_system_structure.valuation_transfer_property_integral_over_ideal → ∀ a G G',
  field_lifting_and_implicit_function a G G' → bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G → polynomial_annihilator_existence a G → growth_function_lower_bounds a G →
      resultant_height_bounds_3 G →
      rational_function_separation_witt_vector_approximation_2 a G'

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
