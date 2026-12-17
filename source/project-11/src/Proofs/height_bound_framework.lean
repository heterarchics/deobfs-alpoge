import Proofs.height_bound_multivariable_simplex
import Proofs.adic_abs_product_formula
import Proofs.alg_indep_bounding_framework
import Proofs.field_extension_specialization
import Proofs.auxiliary_height_bound

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_framework_3
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.height_bound_framework_2 _root_.diophantine_approximation_height_bounds NumberField MvPolynomial Module Matrix bounded_height_framework.V.algebraic_independence_bounding
  seminorm_approximation_pairings
open seminorm_approximation_pairings.modular_forms_eisenstein_galois (choose_witness)
open Fintype (card)

def is_inversely_closed {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.ring_hom_extension_data K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def is_contained_in_set (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K)
    (z : bounded_height_framework.V.ring_hom_extension_data K F) : Prop :=
  ∀ f, bounded_dependence_with_constant e y f → f ∈ z.A

structure reduction_problem_data : Type 1 extends differential_algebra_data where
  γ : Type
  ι : Type
  [fintype_gamma : Fintype γ]
  [h_fintype_8 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : bounded_height_framework.V.ring_hom_extension_data K ℚ
  isLocal : is_inversely_closed z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] reduction_problem_data.fintype_gamma reduction_problem_data.h_fintype_8

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def top_val (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace reduction_problem_data
variable (X : reduction_problem_data)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def size_parameter_class (g : ℕ) : Prop :=
  height_bound_main.Field.field_extension_data_structure g X.todifferential_algebra_data X.y X.c X.w

def height_bound_at_J (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i,
    ht (X.z.val (X.T i)) ≤ g * J

def height_bound_algebraic_independence (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def approximation_or_bound (e : ℕ) (r : ℝ) : Prop := bounded_algebraic_dependence e (X.z.val ∘ X.y) ∨ small_height_root_exists e r (X.z.val
    ∘ X.T)

def existence_condition_embedding_conditions_and_enumeration (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.size_parameter_class g ∧ X.height_bound_at_J g J ∧ ∃ g' ≥ g, X.height_bound_algebraic_independence (G g') J ∧ ¬ X.approximation_or_bound (G g) (J / (g' + 1))

def valuation_compatibility_state_machine_expansion (g e : ℕ) (J : ℝ) : Prop := X.size_parameter_class g ∧ X.height_bound_at_J g J ∧ X.height_bound_algebraic_independence e J ∧ is_contained_in_set e X.y X.z

def fiber_data_structure (g : ℕ) (Φ : Finset X.K) : Prop :=
  bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 +
      (X.T i)⁻¹ ∈ Φ

def derivation_vanishing_condition_embedding_conditions_and_enumeration (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, bounded_dependence_with_constant g X.y (v a (X.T i))

def lie_closed_condition (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.derivation_vanishing_condition_embedding_conditions_and_enumeration g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def valid_row_add_condition (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ :=
    fun a => X.z.val (v a f / f)

open Classical in
def weighted_row_sum (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  seminorm_approximation_pairings.sup_det_of_matrix_selection (seminorm_approximation_pairings.modular_forms_eisenstein_galois.choose_witness w)
      fun f : Φ => if X.valid_row_add_condition E w f then X.row v f else 0

def atom_2 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.weighted_row_sum E Φ v w)

def defect_at_b (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.atom_2 E Φ X.D - X.atom_2 E Φ v

def matrix_invertibility_bound_diophantine_height_conditions (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.valid_row_add_condition E w f → ∀ a, seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def nontrivial_linear_combination (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k) ∧ seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w (c k) ≤ bound (-Λ) w) ∧ determinant_ratio v
        f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def algebraic_independent_annihilated (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧
    (∀ k, bounded_dependence_with_constant g X.y (t k)) ∧ ∀ a k, v a (t k) = 0

structure structure_embedding (X X' : reduction_problem_data) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, bounded_dependence_with_constant g X.y x → bounded_dependence_with_constant g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def structure_embedding.parametrization_surjectivity {X X' : reduction_problem_data} (ε : structure_embedding X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K,
    (∀ x ∈ X'.κ, u x = 0) → (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def exists_bounded_extension_embedding_conditions_and_enumeration (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : reduction_problem_data) (ε : structure_embedding X X') (g₁ : ℕ), ε.parametrization_surjectivity ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.existence_condition_embedding_conditions_and_enumeration G g₁ J
end reduction_problem_data

variable (G G' : ℕ → ℕ)

def height_bound_transfer_height_bound_framework_2 : Prop := ∀ (G G' : ℕ → ℕ) (X : reduction_problem_data) (g g₁ k : ℕ) (J : ℝ), good_function_structure_probabilistic_independence_bounds G → g ≤ g₁ → g₁ ≤
  G^[k] g → (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.existence_condition_embedding_conditions_and_enumeration G' g J → X.existence_condition_embedding_conditions_and_enumeration G g₁ J

def stalk_function_field_specialization : Prop := ∀ (X : reduction_problem_data) (g : ℕ) (J : ℝ), (X.existence_condition_embedding_conditions_and_enumeration G g J → X.valuation_compatibility_state_machine_expansion g g J) ∧
  (X.valuation_compatibility_state_machine_expansion g (G g) J → ∀ f, bounded_dependence_with_constant g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g *
      J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def _root_.bounded_height_framework.V.height_bound_framework_2.rational_point_height_bound : Prop :=
  ∀ (X : reduction_problem_data) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.existence_condition_embedding_conditions_and_enumeration G' g J → X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g (G' g) J

def dichotomy_good_bound : Prop := ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ → X.derivation_vanishing_condition_embedding_conditions_and_enumeration g v →
    X.nontrivial_linear_combination E Φ v Λ ∨ X.matrix_invertibility_bound_diophantine_height_conditions E Φ v (Λ + G g)

def height_bound_monotone_subset : Prop := ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ → X.fiber_data_structure g Φ' →
    Φ ⊆ Φ' → X.derivation_vanishing_condition_embedding_conditions_and_enumeration g v → X.defect_at_b E Φ v ≤ X.defect_at_b E Φ' v + G g

def height_descent_step : Prop := ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.existence_condition_embedding_conditions_and_enumeration G' g J → X.fiber_data_structure g Φ → X.lie_closed_condition g v →
    -(g * J) ≤ Λ → X.nontrivial_linear_combination E Φ v Λ →
      ∃ (X' : reduction_problem_data) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), r' < r ∧
        g ≤ g₁ ∧ X'.existence_condition_embedding_conditions_and_enumeration G g₁ J ∧ X'.fiber_data_structure g₁ Φ' ∧ X'.lie_closed_condition g₁ v' ∧
            X.defect_at_b E Φ v + min Λ (r * Λ) ≤ X'.defect_at_b E Φ' v' + J / (g + 1)

def vanishing_height_criterion : Prop := ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ →
    X.lie_closed_condition g v → (∀ Φ', X.fiber_data_structure (G g) Φ' → Φ ⊆ Φ' →
        X.matrix_invertibility_bound_diophantine_height_conditions E Φ' v (-(J / (g + 1)))) → X.algebraic_independent_annihilated (G g) v

def main_assembly_and_implication_chain : Prop := ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.existence_condition_embedding_conditions_and_enumeration G g J → X.fiber_data_structure g Φ → X.derivation_vanishing_condition_embedding_conditions_and_enumeration g v →
    X.algebraic_independent_annihilated g v → X.defect_at_b E Φ v ≤ top_val E + J / (g + 1)

def height_bound_by_rank (n : ℕ) : Prop := ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.existence_condition_embedding_conditions_and_enumeration G g J → X.fiber_data_structure g Φ →
    X.lie_closed_condition g v → X.defect_at_b E Φ v ≤ top_val E + J / (g + 1)

def _root_.bounded_height_framework.V.height_bound_framework_2.height_property_for_predicate (q : ℕ → Prop) : Prop :=
  ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), q X.s →
    X.existence_condition_embedding_conditions_and_enumeration G g J → X.fiber_data_structure g Φ → X.matrix_invertibility_bound_diophantine_height_conditions E Φ X.D (top_val E + J / (g + 1))

def valuation_conductor_and_jacobian : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) →
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
      (b : FinitePlace F → σ → σ ⊕ ν), bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v → G g ≤ ∑ l, ht (x l) →
          (∀ w, bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v (a w) ≠ 0) → (∀ w, bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant
              x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        bounded_height_framework.V.weighted_log_height (bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v)
            (fun I s => x (I s)) a b → bounded_algebraic_dependence (G g) (x ∘ .inl)

def lift_chain (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def iterate_lift_bounded (G : ℕ → ℕ) (b : ℕ) : ℕ := diag_is_fast_growing^[4 * b + 8] G b

def lift_preserves_property_height_bound_framework_2 : Prop := ∀ G G', Lift G G' → size_parameter_class.entropy_admissibility G → bounded_height_framework.V.algebraic_independence_bounding.single_element_height_bound_height_bound_main_2 G →
    stalk_function_field_specialization G'
def inductive_step_height_bound_height_bound_framework_2 : Prop := height_bound_transfer_height_bound_framework_2 → ∀ n G G₁ H G', lift_chain G G₁ H G' → stalk_function_field_specialization G → dichotomy_good_bound G →
  height_bound_monotone_subset G → vanishing_height_criterion G → main_assembly_and_implication_chain G → height_descent_step G H → height_bound_by_rank G n →
      height_bound_by_rank G' (n + 1)
def bounded_rank_height_property : Prop := height_bound_transfer_height_bound_framework_2 → seminorm_approximation_pairings.finite_places_bijection.derivation_extension_property_finite_places_bijection → ∀ n G G₁ H G',
  lift_chain G G₁ H G' → stalk_function_field_specialization G → dichotomy_good_bound G → height_descent_step G H → height_bound_by_rank G n →
    bounded_height_framework.V.height_bound_framework_2.height_property_for_predicate G' (· ≤ n)
def iterated_height_property : Prop := height_bound_transfer_height_bound_framework_2 → ∀ G, good_function_structure_probabilistic_independence_bounds G → good_function_structure_probabilistic_independence_bounds (iterate_lift_bounded G) ∧ (∀ b, G b ≤ iterate_lift_bounded G b) ∧
  ((∀ n, bounded_height_framework.V.height_bound_framework_2.height_property_for_predicate (diag_is_fast_growing^[4 * n + 4] G) (· ≤ n)) → lift_chain_structure (iterate_lift_bounded G) fun G' =>
      bounded_height_framework.V.height_bound_framework_2.height_property_for_predicate G' fun _ => True)
def implies_height_bound_framework_3_4 : Prop := ∀ e C, height_bound_pair_height_bound_framework_3 e C → affine_slope_growth_bound_diophantine_approximation_height_bounds

end multivariate_polynomial_homogeneous.height_bound_framework_3
