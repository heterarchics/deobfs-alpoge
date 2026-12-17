import Proofs.cone_system_fiber_properties
import Proofs.cone_valuation_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

structure dense_subspace_structure {n : ℕ} (X : transcendence_cone_data n) : Type 1 where
  Ω : Type
  [field : Field Ω]
  [charZero : CharZero Ω]
  [algebra : Algebra X.K Ω]
  u : Ω
  D : Fin (n + 1) → Derivation ℚ Ω Ω
  free : Transcendental X.K u
  top : IntermediateField.adjoin X.K {u} = ⊤
  euler : D 0 u = u ∧ ∀ a, D 0 (algebraMap X.K Ω a) = 0
  extend : ∀ j : Fin n, D j.succ u = 0 ∧ ∀ a, D j.succ (algebraMap X.K Ω a) = algebraMap X.K Ω (X.D j a)

attribute [instance] dense_subspace_structure.field dense_subspace_structure.charZero dense_subspace_structure.algebra

def kahler_metric_condition (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω) (w : Ω) : Prop :=
  O.valuation w = 1 ∧ ∀ (P : Polynomial K) (i : ℕ),
    O.valuation (algebraMap K Ω (P.coeff i)) ≤ O.valuation (Polynomial.aeval w P)

def System.system_cone_solution (Q : System) {n : ℕ} (X : transcendence_cone_data n) (c : ℕ) (x : Fin Q.N → X.K) : Prop := Q.is_cone_point x ∧ Q.is_local_section_tuple x ∧
  (Q.triple_from_pair x).encard ≤ c ∧ (∃ p₀, 0 < Q.wt p₀ ∧ x p₀ = 1) ∧ ∀ l, ∃ p, Q.pow x p = X.τ l

def System.span_set (Q : System) {n : ℕ} {X : transcendence_cone_data n} (R : dense_subspace_structure X) (x : Fin Q.N → X.K) : Fin Q.N → R.Ω :=
  Q.loc_scale R.u (algebraMap X.K R.Ω ∘ x)

def cone_always_nonempty : Prop := ∀ (n : ℕ) (X : transcendence_cone_data n), Nonempty (dense_subspace_structure X)

def gauss_norm : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (w : Ω) (O : ValuationSubring K),
  Transcendental K w → ∃ O' : ValuationSubring Ω, O'.comap (algebraMap K Ω) = O ∧ kahler_metric_condition K O' w

def principal_valuation_subring : Prop := ∀ (n : ℕ) (X : transcendence_cone_data n) (O : ValuationSubring X.K), n_residue_valuation_subring n O →
  ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ ∀ x, O.valuation x < 1 → x / π ∈ O

def derivation_valuation_conditions_cone_fundamental_theory : Prop := ∀ (n : ℕ) (X : transcendence_cone_data n) (O : ValuationSubring X.K), n_residue_valuation_subring n O →
  (∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), multiplicity_limsup E u = 1 ∧ ∀ j x, E j x / x ∈ O) ∧
  ∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), multiplicity_limsup E u = 1 ∧ (∀ i, O.valuation (u i) = 1) ∧
    ∀ j, ∀ x ∈ O, E j x ∈ O

def valuation_comparison_under_embedding : Prop := ∀ (n : ℕ) (X Y : transcendence_cone_data n) (ι : Y.K →+* X.K) (R : dense_subspace_structure X) (a : X.K) (O : ValuationSubring R.Ω),
  ι ∘ Y.τ = X.τ → a ≠ 0 → kahler_metric_condition X.K O (R.u * algebraMap X.K R.Ω a) →
  n_residue_valuation_subring n (O.comap ((algebraMap X.K R.Ω).comp ι)) → ∃ u u' : Fin n → Y.K,
    (∀ i, O.valuation (algebraMap X.K R.Ω (ι (u' i))) = 1) ∧ ∀ ξ : Fin (n + 1) → R.Ω,
      (∀ i, ξ i ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (Set.range (algebraMap X.K R.Ω ∘ ι)))) →
      O.valuation (multiplicity_limsup R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (multiplicity_limsup Y.D u))) ∧
        ((∀ i, O.valuation (ξ i) = 1) →
          O.valuation (multiplicity_limsup R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (multiplicity_limsup Y.D u'))))

def integrality_cone_fundamental_theory : Prop := ∀ (n : ℕ) (X : transcendence_cone_data n) (R : dense_subspace_structure X) (O : ValuationSubring R.Ω) (ξ : Fin (n + 1) → R.Ω),
  (∀ a, algebraMap X.K R.Ω a ∈ O) → (O.valuation R.u = 1 → ∀ i, O.valuation (ξ i) = 1) → multiplicity_limsup R.D ξ ∈ O

def transcendental_coefficient_and_approximation : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (u : Ω), Transcendental K u →
  (∀ (K₀ : Subfield K) (P : Polynomial K), Polynomial.aeval u P ∈ Subfield.closure (insert u (algebraMap K Ω '' K₀)) →
    ∀ i, P.coeff i ∈ K₀) ∧
  (IntermediateField.adjoin K {u} = ⊤ → ∀ (f : Ω) (e : ℕ), (∀ O : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ O) →
    (u ∈ O → f ∈ O) ∧ (u ∉ O → f / u ^ e ∈ O)) → ∃ P : Polynomial K, P.natDegree ≤ e ∧ Polynomial.aeval u P = f)

def system_scaling_and_embedding : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
  (μ : L), Q.entropy_admissibility → Q.is_cone_point x → μ ≠ 0 → Q.is_cone_point (Q.loc_scale μ (ρ ∘ x)) ∧
    (∀ p, Q.pow (Q.loc_scale μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p)) ∧ (Q.is_local_section_tuple x → Q.is_local_section_tuple (Q.loc_scale μ (ρ ∘ x)) ∧
      Q.triple_from_pair (Q.loc_scale μ (ρ ∘ x)) = (fun z => (z.1, Q.loc_scale μ (ρ ∘ z.2))) '' Q.triple_from_pair x ∧
      ∀ (O : ValuationSubring L) (a : K), Q.equiv_structure x (O.comap ρ) a → Q.equiv_structure (Q.loc_scale μ (ρ ∘ x)) O (μ * ρ a))

def valuation_bound_for_system_elements : Prop := ∀ (Q : System) (n c j k : ℕ) (X : transcendence_cone_data n) (R : dense_subspace_structure X) (x : Fin Q.N → X.K), Q.entropy_admissibility → Q.differential_operator_structure →
  Q.system_cone_solution X c x → ∃ f ∈ gen (Q.span_set R x), f ≠ 0 ∧ ∀ O : ValuationSubring R.Ω, (∀ a : ℚ, (a : R.Ω) ∈ O) →
    ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.span_set R x)) ∧ (Q.good_function_structure_probabilistic_independence_bounds (Q.span_set R x) O → ∀ i, O.valuation (ξ i) = 1) ∧
      ∀ a, Q.equiv_structure (Q.span_set R x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (Q.pow (Q.span_set R x) p) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.step_three c) * (Q.pow (Q.span_set R x) p ^ k * f)) ≤
          B ^ (n + 3) * O.valuation (multiplicity_limsup R.D ξ) ^ (j * Q.step_three c + k * Q.E + 1)

def System.system_embedding_compatibility (Q : System) {n : ℕ} {X Y : transcendence_cone_data n} (ι : Y.K →+* X.K) (x : Fin Q.N → X.K) (a : X.K)
    (z : Fin Q.r × (Fin Q.N → X.K)) (l : Fin Q.q) (x' z' : Fin Q.N → Y.K) : Prop := ι ∘ Y.τ = X.τ ∧ a ≠ 0 ∧
  z ∈ Q.triple_from_pair x ∧ ι ∘ x' = Q.loc_scale a⁻¹ x ∧ ι ∘ z' = Q.loc_scale a⁻¹ z.2 ∧ aeval z' (Q.δ z.1 l) ≠ 0

def existence_of_bounded_nonzero_element : Prop := ∀ (Q : System) (n c j : ℕ) (X : transcendence_cone_data n) (x : Fin Q.N → X.K), Q.entropy_admissibility → Q.differential_operator_structure → Q.system_cone_solution X c x →
  ∃ (i : ℕ) (F : X.K), i ≤ (n + 3) * Q.W ∧ F ≠ 0 ∧ (∀ a ≠ (0 : X.K), F ∈ gen (Q.loc_scale a⁻¹ x)) ∧ ∀ p p',
    (∀ O, ∀ a ≠ (0 : X.K), n_residue_valuation_subring n O → Q.equiv_structure x O a → ∃ u, X.Le O ((j * Q.step_three c + (n + 5) * Q.E + 1) * Q.W)
      (Q.pow x p * Q.pow x p' * a ^ ((j * Q.step_three c + i) * Q.W) * F) u) ∧
    ∀ (Y : transcendence_cone_data n) (ι : Y.K →+* X.K) a z l x' z' b, Q.system_embedding_compatibility ι x a z l x' z' →
      ι b = Q.pow x p * Q.pow x p' * a ^ ((j * Q.step_three c + i) * Q.W) * F →
        Y.unit_valuation_bound_exists (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') ((j * Q.step_three c + (n + 5) * Q.E + 1) * Q.W) b

def implies_cone_nonempty : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → cone_always_nonempty
def implies_derivation_valuation : Prop := derivation_valuation_transfer_lift_preservation_main_theorems → derivation_logarithmic_matrix.existence_dual_derivations → principal_valuation_subring → derivation_valuation_conditions_cone_fundamental_theory
def implies_valuation_comparison : Prop := cone_universality_property → derivation_valuation_conditions_cone_fundamental_theory → valuation_comparison_under_embedding
def cone_implication_basic : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → system_scaling_and_embedding → valuation_bound_for_system_elements
def cone_implication_extended : Prop := cone_universality_property → cone_always_nonempty → gauss_norm → valuation_comparison_under_embedding → integrality_cone_fundamental_theory → transcendental_coefficient_and_approximation → system_scaling_and_embedding → valuation_bound_for_system_elements →
  existence_of_bounded_nonzero_element

end bounded_height_framework.height_bound_conjectures_2.Cone
