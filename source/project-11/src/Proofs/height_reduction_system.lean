import Proofs.height_bound_framework

section

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_framework_3.recursive_height_bound_chain
open bounded_height_framework bounded_height_framework.V _root_.diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def extension_property_height_reduction_system : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : bounded_height_framework.V.ring_hom_extension_data K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : bounded_height_framework.V.ring_hom_extension_data K' F),
      is_inversely_closed z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def derivative_elimination_step : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), jacobian_nondegeneracy_algebraic_independence_bounding T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) →
    aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤
      μ.totalDegree ∧ jacobian_nondegeneracy_algebraic_independence_bounding (T.erase j)
          (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def weighted_homogeneous_support_condition (X : reduction_problem_data) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : height_bound_main.algebraic_system (Fin X.s ⊕
    τ))
    (c : S.γ → ℚ) : Prop :=
  S.system_solution_condition c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def height_reduction_main : Prop := ∀ (X : reduction_problem_data) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : height_bound_main.algebraic_system (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.size_parameter_class g → card τ ≤ g → S.system_height_bounded g → weighted_homogeneous_support_condition X ω S c →
    ∃ (X' : reduction_problem_data) (ε : reduction_problem_data.structure_embedding X X'), ε.parametrization_surjectivity ω ∧ X'.size_parameter_class (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.height_bound_at_J h J → (∀ t, ht (ω t) ≤ h * J) → X'.height_bound_at_J h J) ∧
      ∀ e r, X'.approximation_or_bound e r → bounded_algebraic_dependence e (S.combined_coefficient_map_height_bound_main_2 c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        small_height_root_exists e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def height_bound_alternative : Prop := ∀ (X : reduction_problem_data) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : height_bound_main.algebraic_system (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.system_height_bounded g → weighted_homogeneous_support_condition X ω S c →
    (bounded_algebraic_dependence g (S.combined_coefficient_map_height_bound_main_2 c (Sum.elim (X.z.val ∘ X.T) ω)) → X.approximation_or_bound g (G g * (1 + ∑ k, ht (c
        k))) ∨
      ∃ (S' : height_bound_main.algebraic_system (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.system_height_bounded (G g) ∧
          weighted_homogeneous_support_condition X ω S' c' ∧
        (∀ k', ∃ k, c' k' = c k) ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (small_height_root_exists g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.approximation_or_bound g r ∨
      ∃ (S' : height_bound_main.algebraic_system (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.system_height_bounded (G g) ∧
          weighted_homogeneous_support_condition X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def scaled_height_bound_height_reduction_system : Prop := ∀ (X : reduction_problem_data) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : height_bound_main.algebraic_system (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.size_parameter_class g → X.height_bound_at_J g J → card τ ≤ g
      →
      (∀ t, ht (ω t) ≤ g * J) → S.system_height_bounded g →
  weighted_homogeneous_support_condition X ω S c → g ≤ g' → X.height_bound_algebraic_independence (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.approximation_or_bound (G' g) (J / (g' + 1)) ∨ X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g (G' g) J ∨
      ∃ (S' : height_bound_main.algebraic_system (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.system_height_bounded (G' g) ∧
          weighted_homogeneous_support_condition X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def _root_.bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.bounded_linear_system_solution : Prop :=
  ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, main_estimates_and_descent g (A m l)) →
    (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧
      ∀ m, ∑ l, aeval p (A m l) * a l = 0

def _root_.bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.polynomial_system_height_bound : Prop :=
  ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F),
    card ι ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst p (ρ i)) x →
    ∀ l, small_height_root_exists (G g) (G g * (1 + ∑ k, ht (p k)))
      fun o : Option T => o.elim (x l) fun t => x t

def _root_.bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.independent_set_height_bound : Prop :=
  ∀ (X : reduction_problem_data) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J →
    AlgebraicIndependent X.κ t → (∀ k, bounded_dependence_with_constant g X.y (t k)) →
    small_height_root_exists g r (X.z.val ∘ t) →
    small_height_root_exists (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def exists_good_structure : Prop := ∃ X : reduction_problem_data, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.existence_condition_embedding_conditions_and_enumeration G g J

def implies_height_reduction_height_reduction_system : Prop := existence_of_dual_derivations_multivariate_polynomial_homogeneous → extension_property_height_reduction_system → height_bound_main.Field.specialization_transfer
    → ∀ G G', Lift G G' →
  size_parameter_class.entropy_admissibility G → height_reduction_main G'
def implies_height_alternative : Prop := derivative_elimination_step → ∀ G G', Lift G G' → bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G →
    height_bound_alternative G'
def combined_height_bound_property : Prop := ∀ G G', level_relation 1 G G' → height_reduction_main G → height_bound_alternative G → scaled_height_bound_height_reduction_system G G'
def implies_scaled_bound : Prop := ∀ G H G', level_relation 1 H G' → scaled_height_bound_height_reduction_system G H → bounded_height_framework.V.height_bound_framework_2.rational_point_height_bound G G'
def single_point_extension : Prop := ∀ G G', Lift G G' → bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G →
  bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.bounded_linear_system_solution G'
def implies_polynomial_bound : Prop := ∀ G G', Lift G G' → bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.bounded_linear_system_solution G →
  bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.polynomial_system_height_bound G'
def implies_independent_bound : Prop := bounded_height_framework.V.derivation_logarithmic_matrix.transcendence_basis_derivatives_exist → seminorm_approximation_pairings.finite_places_bijection.derivation_extension_property_finite_places_bijection →
  ∀ G G', Lift G G' → size_parameter_class.entropy_admissibility G → stalk_function_field_specialization G → bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.polynomial_system_height_bound G →
    bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain.independent_set_height_bound G'

end multivariate_polynomial_homogeneous.height_bound_framework_3.recursive_height_bound_chain
