module
public import Proofs.witt_vector_monomial_eval
public import Proofs.height_bound_descent
public import Proofs.parametrized_height_bounds_2
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def growth_function_dominance : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ) (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, main_estimates_and_descent g (A m l)) → (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, main_estimates_and_descent (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0

def jacobian_determinant_valuation_bounds : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K] [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) (x : ι → K),
  card ι ≤ 2 * a → (∀ i, main_estimates_and_descent g (ρ i)) → main_estimates_and_descent g h → jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, main_estimates_and_descent (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0

def coefficient_height_bound_number_field_approximation_and_witt_vectors : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def bounded_extension_condition_number_field_approximation_and_witt_vectors {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F) (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def growth_function_lower_bounds : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a → card γ ≤ g →
  (∀ i, main_estimates_and_descent g (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) (fun i => subst c (ρ i)) x → AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      bounded_extension_condition_number_field_approximation_and_witt_vectors c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ main_estimates_and_descent (G g) θ ∧ bounded_univariate_poly_of_mv (G g) W ∧ bounded_univariate_poly_of_mv (G g) B ∧
      (∀ l, bounded_univariate_poly_of_mv (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := ring_hom_from_pq c'' x θ
      poly_eval_via_split_hom c'' (x ∘ e) ϑ W = 0 ∧ separable_polynomial_condition c'' (x ∘ e) ϑ W ∧ poly_eval_via_split_hom c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, poly_eval_via_split_hom c'' (x ∘ e) ϑ B * x l = poly_eval_via_split_hom c'' (x ∘ e) ϑ (A l)

def resultant_height_bounds_3 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → bounded_univariate_poly_of_mv g W → bounded_univariate_poly_of_mv g b → poly_eval_via_split_hom c t ϑ W = 0 →
  separable_polynomial_condition c t ϑ W → poly_eval_via_split_hom c t ϑ b ≠ 0 → ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    main_estimates_and_descent (G g) q ∧ bounded_univariate_poly_of_mv (G g) b' ∧ ring_hom_from_pq c t q ≠ 0 ∧ ring_hom_from_pq c t q = poly_eval_via_split_hom c t ϑ b' * poly_eval_via_split_hom c t ϑ b

def symmetry_extension_statement : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) →
  jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, main_estimates_and_descent g (num f) ∧ main_estimates_and_descent g (den f) ∧ ring_hom_from_pq c x (num f) ≠ 0 ∧ ring_hom_from_pq c x (den f) ≠ 0) →
    height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ' s Φ Unit) (c' : γ' → F) (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), bounded_extension_condition_number_field_approximation_and_witt_vectors c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      is_basis_x (G g) 𝓜 (bounded_coeff_set c') ∧ is_common_zero_point 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (bounded_coeff_set c') c'' →
        is_common_zero_point 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (ring_hom_from_pq (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * ring_hom_from_pq (c'' ∘ j) (v' ∘ co) (den f) = ring_hom_from_pq (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, main_estimates_and_descent g h → ring_hom_from_pq c x h = 0 → ring_hom_from_pq (c'' ∘ j) (v' ∘ co) h = 0

def base_case_implication_number_field_approximation_and_witt_vectors : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → growth_function_dominance G → jacobian_determinant_valuation_bounds a G'
def alternative_base_case_implication_number_field_approximation_and_witt_vectors_2 : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → parametrized_height_bounds.log_height_bounds_2 G → height_bound_from_witness G → coefficient_height_bound_number_field_approximation_and_witt_vectors a G'
def intermediate_field_evaluation : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → height_bound_from_witness G → jacobian_determinant_valuation_bounds a G → coefficient_height_bound_number_field_approximation_and_witt_vectors a G → growth_function_lower_bounds a G'
def inductive_step_for_symmetry : Prop := extension_field_existence → ideal_preservation_property → valuation_transfer_property_polynomial_eliminability → ∀ a G G', field_lifting_and_implicit_function a G G' → height_bound_from_witness G →
  jacobian_determinant_valuation_bounds a G → growth_function_lower_bounds a G → resultant_height_bounds_3 G → symmetry_extension_statement a G'

end bounded_height_framework.V.four_distinct_indices
