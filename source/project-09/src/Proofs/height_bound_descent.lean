module
public import Proofs.valuation_height_framework

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def extension_field_existence : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι] (z : valuation_data_diophantine_approximation_framework_2 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : valuation_data_diophantine_approximation_framework_2 K' F), has_denominator_outside_prime z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧ (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def partial_derivative_substitution : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), jacobian_nondegeneracy_algebraic_independence_bounding T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) → aeval (fun t : T => x t) μ = 0 →
    ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤ μ.totalDegree ∧
      jacobian_nondegeneracy_algebraic_independence_bounding (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def rational_pair_above_threshold (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c : S.γ → ℚ) : Prop :=
  S.extended_graph_type c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def height_bound_inductive_step_height_bound_descent_and_lift : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.bounded_complexity_framework g → card τ ≤ g → S.bounded_complexity_framework g → rational_pair_above_threshold X ω S c →
    ∃ (X' : filtration_data_structure_submodule_filtration_floor_decomposition) (ε : filtration_data_structure_submodule_filtration_floor_decomposition.structure_embedding X X'), ε.structure_embedding_faithful ω ∧ X'.bounded_complexity_framework (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.height_bound_embedding_conditions_and_enumeration h J → (∀ t, ht (ω t) ≤ h * J) → X'.height_bound_embedding_conditions_and_enumeration h J) ∧
      ∀ e r, X'.local_approximation e r → has_small_degree_annihilator e (S.combined_evaluation_algebraic_independence_bounding c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        height_bound_exists_diophantine_approximation_framework_2 e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def height_bound_descent : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.bounded_complexity_framework g → rational_pair_above_threshold X ω S c →
    (has_small_degree_annihilator g (S.combined_evaluation_algebraic_independence_bounding c (Sum.elim (X.z.val ∘ X.T) ω)) → X.local_approximation g (G g * (1 + ∑ k, ht (c k))) ∨
      ∃ (S' : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.bounded_complexity_framework (G g) ∧ rational_pair_above_threshold X ω S' c' ∧ (∀ k', ∃ k, c' k' = c k) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (height_bound_exists_diophantine_approximation_framework_2 g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.local_approximation g r ∨
      ∃ (S' : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.bounded_complexity_framework (G g) ∧ rational_pair_above_threshold X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def height_bound_iteration_height_bound_descent_and_lift : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.bounded_complexity_framework g → X.height_bound_embedding_conditions_and_enumeration g J → card τ ≤ g → (∀ t, ht (ω t) ≤ g * J) → S.bounded_complexity_framework g →
  rational_pair_above_threshold X ω S c → g ≤ g' → X.height_bound_algebraic_independence (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.local_approximation (G' g) (J / (g' + 1)) ∨ X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g (G' g) J ∨
      ∃ (S' : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.bounded_complexity_framework (G' g) ∧ rational_pair_above_threshold X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def number_field_linear_dependence_bound : Prop := ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, main_estimates_and_descent g (A m l)) →
  (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0

def algebraic_dependence_height_bound_height_bound_descent_and_lift : Prop := ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), card ι ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) →
  jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => subst p (ρ i)) x →
    ∀ l, height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (1 + ∑ k, ht (p k))) fun o : Option T => o.elim (x l) fun t => x t

def valuation_height_transfer : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J →
  AlgebraicIndependent X.κ t → (∀ k, bounded_dependence_with_constant g X.y (t k)) → height_bound_exists_diophantine_approximation_framework_2 g r (X.z.val ∘ t) →
    height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def exists_good_structure : Prop := ∃ X : filtration_data_structure_submodule_filtration_floor_decomposition, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.existence_condition_embedding_conditions_and_enumeration G g J

def lift_preserves_height_bound_height_bound_descent_and_lift : Prop := dual_exists → extension_field_existence → Field.jacobian_determinant_nonvanishing → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G →
  height_bound_inductive_step_height_bound_descent_and_lift G'
def derivative_implies_descent_height_bound_descent_and_lift_2 : Prop := partial_derivative_substitution → ∀ G G', Lift G G' → height_bound_from_witness G → height_bound_descent G'
def combined_height_bound_property : Prop := ∀ G G', level_relation 1 G G' → height_bound_inductive_step_height_bound_descent_and_lift G → height_bound_descent G → height_bound_iteration_height_bound_descent_and_lift G G'
def iteration_implies_main_result : Prop := ∀ G H G', level_relation 1 H G' → height_bound_iteration_height_bound_descent_and_lift G H → rational_point_bound_property G G'
def single_point_extension : Prop := ∀ G G', Lift G G' → height_bound_from_witness G → number_field_linear_dependence_bound G'
def polynomial_coefficient_bounds_2 : Prop := ∀ G G', Lift G G' → number_field_linear_dependence_bound G → algebraic_dependence_height_bound_height_bound_descent_and_lift G'
def lift_preserves_triple_property : Prop := derivation_logarithmic_matrix.existence_dual_derivations → adelic_transcendence_setup.finite_places_bijection.derivation_span_by_transcendence_basis → ∀ G G', Lift G G' →
  bounded_complexity_framework.entropy_admissibility G → ultrafilter_limit_field_axioms G → algebraic_dependence_height_bound_height_bound_descent_and_lift G → valuation_height_transfer G'

end bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
