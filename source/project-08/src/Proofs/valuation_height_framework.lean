module
public import Proofs.multivariable_height_bound
public import Proofs.field_extension_transfer
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2
open diophantine_approximation_height_bounds NumberField MvPolynomial Module Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (choose_witness)
open Fintype (card)

def is_closed_under_inverse {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) : Prop := ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def exponent_bound_membership (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : valuation_data_diophantine_approximation_framework_2 K F) : Prop :=
  ∀ f, bounded_dependence_with_constant e y f → f ∈ z.A

structure filtration_data_structure_submodule_filtration_floor_decomposition : Type 1 extends transcendence_data_diophantine_approximation_framework_2 where
  γ : Type
  ι : Type
  [fintype_gamma : Fintype γ]
  [h_fintype_9 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : valuation_data_diophantine_approximation_framework_2 K ℚ
  isLocal : is_closed_under_inverse z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] filtration_data_structure_submodule_filtration_floor_decomposition.fintype_gamma filtration_data_structure_submodule_filtration_floor_decomposition.h_fintype_9

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def top_val (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace filtration_data_structure_submodule_filtration_floor_decomposition
variable (X : filtration_data_structure_submodule_filtration_floor_decomposition)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def size_bound_class (g : ℕ) : Prop := basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w

def height_bound_embedding_conditions_and_enumeration (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i, ht (X.z.val (X.T i)) ≤ g * J

def height_bound_algebraic_independence (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def local_approximation (e : ℕ) (r : ℝ) : Prop := has_small_degree_annihilator e (X.z.val ∘ X.y) ∨ height_bound_exists_diophantine_approximation_framework_2 e r (X.z.val ∘ X.T)

def existence_condition_embedding_conditions_and_enumeration (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.size_bound_class g ∧ X.height_bound_embedding_conditions_and_enumeration g J ∧ ∃ g' ≥ g, X.height_bound_algebraic_independence (G g') J ∧ ¬ X.local_approximation (G g) (J / (g' + 1))

def valuation_compatibility_state_machine_expansion (g e : ℕ) (J : ℝ) : Prop := X.size_bound_class g ∧ X.height_bound_embedding_conditions_and_enumeration g J ∧ X.height_bound_algebraic_independence e J ∧ exponent_bound_membership e X.y X.z

def fiber_data_structure (g : ℕ) (Φ : Finset X.K) : Prop :=
  bounded_family_operations g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def vertical_independent (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, bounded_dependence_with_constant g X.y (v a (X.T i))

def lie_closed (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.vertical_independent g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def valid_row_add_condition (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → weighted_norm_adelic_transcendence_setup w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

open Classical in
def max_det_norm (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  max_det_abs (choose_witness w) fun f : Φ => if X.valid_row_add_condition E w f then X.row v f else 0

def atom_2 (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.max_det_norm E Φ v w)

def defect_at_b (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.atom_2 E Φ X.D - X.atom_2 E Φ v

def invertible_bounded (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.valid_row_add_condition E w f → ∀ a, weighted_norm_adelic_transcendence_setup w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def derivations_dependent_mod_bound (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k) ∧ weighted_norm_adelic_transcendence_setup w (c k) ≤ bound (-Λ) w) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def completable_to_basis (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ (∀ k, bounded_dependence_with_constant g X.y (t k)) ∧
    ∀ a k, v a (t k) = 0

structure ramification_data_heights_valuations_kahler (X X' : filtration_data_structure_submodule_filtration_floor_decomposition) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, bounded_dependence_with_constant g X.y x → bounded_dependence_with_constant g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def ramification_data_heights_valuations_kahler.structure_embedding_faithful {X X' : filtration_data_structure_submodule_filtration_floor_decomposition} (ε : ramification_data_heights_valuations_kahler X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K, (∀ x ∈ X'.κ, u x = 0) →
    (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def exists_bounded_extension_embedding_conditions_and_enumeration (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : filtration_data_structure_submodule_filtration_floor_decomposition) (ε : ramification_data_heights_valuations_kahler X X') (g₁ : ℕ), ε.structure_embedding_faithful ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.existence_condition_embedding_conditions_and_enumeration G g₁ J
end filtration_data_structure_submodule_filtration_floor_decomposition

variable (G G' : ℕ → ℕ)

def bound_transfer_lemma : Prop := ∀ (G G' : ℕ → ℕ) (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g g₁ k : ℕ) (J : ℝ), good_function_structure_probabilistic_independence_bounds G → g ≤ g₁ → g₁ ≤ G^[k] g →
  (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.existence_condition_embedding_conditions_and_enumeration G' g J → X.existence_condition_embedding_conditions_and_enumeration G g₁ J

def ultrafilter_limit_field_axioms : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (J : ℝ), (X.existence_condition_embedding_conditions_and_enumeration G g J → X.valuation_compatibility_state_machine_expansion g g J) ∧
  (X.valuation_compatibility_state_machine_expansion g (G g) J → ∀ f, bounded_dependence_with_constant g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g * J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def rational_point_bound_property : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.existence_condition_embedding_conditions_and_enumeration G' g J → X.exists_bounded_extension_embedding_conditions_and_enumeration G ω g (G' g) J

def main_alternative : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ → X.vertical_independent g v →
    X.derivations_dependent_mod_bound E Φ v Λ ∨ X.invertible_bounded E Φ v (Λ + G g)

def log_sum_monotonicity : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ → X.fiber_data_structure g Φ' → Φ ⊆ Φ' →
    X.vertical_independent g v → X.defect_at_b E Φ v ≤ X.defect_at_b E Φ' v + G g

def descent_property_height_bound_framework_3 : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.existence_condition_embedding_conditions_and_enumeration G' g J → X.fiber_data_structure g Φ → X.lie_closed g v → -(g * J) ≤ Λ →
    X.derivations_dependent_mod_bound E Φ v Λ → ∃ (X' : filtration_data_structure_submodule_filtration_floor_decomposition) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ g ≤ g₁ ∧ X'.existence_condition_embedding_conditions_and_enumeration G g₁ J ∧ X'.fiber_data_structure g₁ Φ' ∧ X'.lie_closed g₁ v' ∧
        X.defect_at_b E Φ v + min Λ (r * Λ) ≤ X'.defect_at_b E Φ' v' + J / (g + 1)

def vanishing_implication_height_bound_framework_3 : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ → X.lie_closed g v →
    (∀ Φ', X.fiber_data_structure (G g) Φ' → Φ ⊆ Φ' → X.invertible_bounded E Φ' v (-(J / (g + 1)))) → X.completable_to_basis (G g) v

def main_assembly_and_implication_chain : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.existence_condition_embedding_conditions_and_enumeration G g J → X.fiber_data_structure g Φ → X.vertical_independent g v → X.completable_to_basis g v →
    X.defect_at_b E Φ v ≤ top_val E + J / (g + 1)

def bounded_derivations_inequality (n : ℕ) : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.existence_condition_embedding_conditions_and_enumeration G g J → X.fiber_data_structure g Φ → X.lie_closed g v →
    X.defect_at_b E Φ v ≤ top_val E + J / (g + 1)

def bounded_degree_inequality (q : ℕ → Prop) : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  q X.s → X.existence_condition_embedding_conditions_and_enumeration G g J → X.fiber_data_structure g Φ → X.invertible_bounded E Φ X.D (top_val E + J / (g + 1))

def valuation_conductor_and_jacobian : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      trivial_square_zero_spec ρ x v → G g ≤ ∑ l, ht (x l) → (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b → has_small_degree_annihilator (G g) (x ∘ .inl)

def lift_chain (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def iterate_lift_bounded (G : ℕ → ℕ) (b : ℕ) : ℕ := iterated_99_composition^[4 * b + 8] G b

def composed_iterate_bound (B combined_degree_bound_bounded_height_framework : ℕ → ℕ) : ℕ → ℕ := iterated_99_composition^[9] (iterate_lift_bounded (iterated_99_composition^[8] (tower_bound_function_algebraic_independence_bounding B combined_degree_bound_bounded_height_framework)))

def lift_preserves_property_height_bound_framework_3 : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → height_bound_from_witness G → ultrafilter_limit_field_axioms G'
def inductive_step_bound_height_bound_framework_3 : Prop := bound_transfer_lemma → ∀ n G G₁ H G', lift_chain G G₁ H G' → ultrafilter_limit_field_axioms G → main_alternative G → log_sum_monotonicity G →
  vanishing_implication_height_bound_framework_3 G → main_assembly_and_implication_chain G → descent_property_height_bound_framework_3 G H → bounded_derivations_inequality G n → bounded_derivations_inequality G' (n + 1)
def degree_bound_step : Prop := bound_transfer_lemma → finite_places_bijection.derivation_span_by_transcendence_basis → ∀ n G G₁ H G', lift_chain G G₁ H G' → ultrafilter_limit_field_axioms G →
  main_alternative G → descent_property_height_bound_framework_3 G H → bounded_derivations_inequality G n → bounded_degree_inequality G' (· ≤ n)
def auxiliary_homotopy_bounds : Prop := bound_transfer_lemma → ∀ G, good_function_structure_probabilistic_independence_bounds G → good_function_structure_probabilistic_independence_bounds (iterate_lift_bounded G) ∧ (∀ b, G b ≤ iterate_lift_bounded G b) ∧
  ((∀ n, bounded_degree_inequality (iterated_99_composition^[4 * n + 4] G) (· ≤ n)) → lift_chain_structure (iterate_lift_bounded G) fun G' => bounded_degree_inequality G' fun _ => True)
def computability_of_composed_iterate : Prop := ∀ B combined_degree_bound_bounded_height_framework : ℕ → ℕ, Computable B → Computable combined_degree_bound_bounded_height_framework → Computable (composed_iterate_bound B combined_degree_bound_bounded_height_framework)
def implies_height_bound_framework_3_4 : Prop := ∀ e C, height_bound_pair_height_bound_framework_3 e C → affine_slope_growth_bound_diophantine_approximation_height_bounds

end bounded_height_framework.V.height_bound_framework_2
