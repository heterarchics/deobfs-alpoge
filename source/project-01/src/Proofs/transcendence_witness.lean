import Proofs.derivation_filtration
import Proofs.measurable_closure_axioms
import Proofs.transcendence_bound_scheme

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField Set GT
open Filter hiding map
open derivation_approximation_framework (tangent_space_structure full_data_transcendence_bounded_freeness torus_embedding_data for_all_char_zero_fields for_all_tuples_derivations for_alg_closed_char_zero entropy_method_data)
open derivation_frame_existence.primcodable_structure (Val scaled_val_at_bound polynomial_data_structure independent_pair_structure local_solution_data_group_action_analytic_solution auxiliary_structure_for_height_bound to_matrix sigma_tendsto_at_top prime_ideal_containment_set)
open reduction_valuation_roth (witt_ideal)
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2)
open arithmetical_definability.construction_data_bounded_families_cusp_forms
section feasible_set_def
variable {k K L ι σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] {N r s C p c : ℕ}
def continuity_law_structure (E b m : ℕ) (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L) : Prop := 0 < p ∧ p ≤ b ∧ c ≤ b ∧ m ≤ b ∧ independent_pair_structure E τ ∧ f ≠ 0 ∧ (∀ a, τ a ≠ 0) ∧ ∃ v : Fin c → Fin p → Fin p → L,
  (∀ j, to_matrix (u j) (v j) ≠ 0 ∧ ∀ i, local_solution_data_group_action_analytic_solution b τ (u j i) fun a => v j a i) ∧ auxiliary_structure_for_height_bound b (fun _ : Unit => (0 : L)) (fun j => sigma_tendsto_at_top (to_matrix (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
variable (L) in
def orbit_height_bound (E : ℕ → ℕ) : Prop := ∀ b m p c (τ : Fin p → L) (u : Fin c → Fin p → L) f, ¬ continuity_law_structure (E b) b m τ u f
def fiber_structure (E b n : ℕ) (y : ι → L) : Prop := ∃ m p c, ∃ (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L), continuity_law_structure E b m τ u f ∧ scaled_val_at_bound n y f ∧ ∀ i, scaled_val_at_bound n y (τ i) ∧ ∀ j, scaled_val_at_bound n y (u j i)
def pre (e : ℕ → L) (n : ℕ) (i : Fin n) : L := e i
def scaled_y0 (N : ℕ) (κ : Fin C → L) (e : ℕ → L) (i : ℕ) (j : Fin N) : L := ∑ l, κ l * e ((i.pair j).pair l)
variable (k) in
def cross_term_type [Fintype σ] [DecidableEq σ] (u : σ → K) (m : ℕ) (f : K) : Prop := ∃ (η : Option σ → K) (q : Option σ → k) (χ A B : MvPolynomial (Option σ) k) (i : σ) (D : σ → Derivation k K K),
  adjoin k (range η) = ⊤ ∧ tangent_space_structure (η ∘ some) D ∧ Irreducible χ ∧ aeval η χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧
    aeval η B = η (some i) * aeval η A * f * wronskian_2x2 D u ^ m
def main_construction_polynomial_degree_height_tower [Fintype σ] (n : ℕ) (y : ι → ℂ) (P : MvPolynomial σ ℂ) : Prop := ∃ a : (Fin n → Option σ) → ℂ, (∀ w, polynomial_data_structure n y (a w)) ∧ P = mv_poly_from_option_function a
def polynomially_bounded_transcendence_valuation_bounds (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) : Prop := ∃ (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ) (χ A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ),
  (∀ l, polynomial_data_structure n y (a l)) ∧ (∀ o, polynomial_data_structure n y (q o) ∧ scaled_val_at_bound n (Sum.elim a η) (η' o)) ∧ (∀ o, scaled_val_at_bound n (Sum.elim a η') (η o)) ∧ main_construction_polynomial_degree_height_tower n y χ ∧ main_construction_polynomial_degree_height_tower n y A ∧ main_construction_polynomial_degree_height_tower n y B ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧
    eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧ (∀ j, ∃ v', local_solution_data_group_action_analytic_solution n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧
    eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def graded_data_structure (m : ℕ) (κ : Fin C → L) (ξ : Fin N → L) (η : Fin s ⊕ Fin r → L) (f : Option (Fin r) → L) : Prop := 0 < r ∧ 0 < m ∧ f none ≠ 0 ∧
  (∀ o, polynomial_data_structure C (Sum.elim κ (η ∘ .inr)) (η o) ∧ scaled_val_at_bound C (Sum.elim κ ξ) (η o)) ∧ ∀ o, scaled_val_at_bound C (Sum.elim κ η) (f o)
def conclusion_hypotheses (R : ℕ → ℕ → ℕ) (n m : ℕ) (κ : Fin C → ℂ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) (f : Option (Fin r) → ℂ) : Prop := let y := Sum.elim κ (pre e n)
  (∃ A ≠ 0, main_construction_polynomial_degree_height_tower n y A ∧ eval (fun i => f (some i) / f none) A = 0) ∨ (∃ o, polynomially_bounded_transcendence_valuation_bounds n y η m (f o)) ∨
  (∃ P, main_construction_polynomial_degree_height_tower n y P ∧ ((eval ξ P = 0 ∧ ∃ i ≤ n, eval (scaled_y0 N κ e i) P ≠ 0) ∨ eval ξ P ≠ 0 ∧ ∀ i < (N + 2) ^ (n + 1), eval (scaled_y0 N κ e i) P = 0)) ∨ ∃ b ≤ n, R n b ≠ 0 ∧ fiber_structure (R n b - 1) b n (pre e n)
def primrec_bound_function (E : ℕ → ℕ) (R : ℕ → ℕ → ℕ) : Prop := Primrec₂ R ∧ ∀ b, (∀ n, R n b = 0 ∨ R n b = E b + 1) ∧ ∀ᶠ n in atTop, R n b = E b + 1
variable (k) in
def root_coefficient_relations (C : ℕ) (w : ι → K) : Prop := ∀ s ≤ Fintype.card ι + 1, ∀ l : Fin s → K, (∀ i, l i ∈ Submodule.span k (range w)) → ¬ AlgebraicIndependent k l →
  ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ C ∧ aeval l A = 0
def transcendence_basis_witness (m : ℕ) (κ : Fin C → k) (ξ : Fin N → L) (j : K →ₐ[k] L) (η : Fin s ⊕ Fin r → K) (f : Option (Fin r) → K) : Prop := adjoin k (range η) = ⊤ ∧ IsTranscendenceBasis k (η ∘ .inr) ∧
  (AlgebraicIndependent k fun i => f (some i) / f none) ∧ graded_data_structure m (algebraMap k L ∘ κ) ξ (j ∘ η) (j ∘ f) ∧ ∀ o, ¬ cross_term_type k (η ∘ .inr) m (f o)
end feasible_set_def
def universal_quantifier_over_valuations (P : ∀ (L : Type) [Field L] [CharZero L], Prop) : Prop := ∀ (L : Type) [Field L] [CharZero L], P L

def computable_field_has_resolution : Prop := ∀ E, Computable E → ∃ R, primrec_bound_function E R
def valuation_extension_and_approximation : Prop := universal_quantifier_over_valuations fun L _ _ => ∀ (ι : Type) [Fintype ι] (y : ι → L) t, (∀ (μ : Type) [Fintype μ] (z : μ → L) (s : ι ↪ μ) b, ∀ b' ≥ b, z ∘ s = y → (Val b y t → Val b' z t) ∧ (scaled_val_at_bound b y t → scaled_val_at_bound b' z t) ∧
    (polynomial_data_structure b y t → polynomial_data_structure b' z t) ∧ ∀ v, local_solution_data_group_action_analytic_solution b y t v → ∃ v', v' ∘ s = v ∧ local_solution_data_group_action_analytic_solution b' z t v') ∧ ∀ e : ℕ → L, (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, scaled_val_at_bound n (pre e n) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, polynomial_data_structure n (Sum.elim y (pre e n)) t)
def subgroup_bound_via_pairing : Prop := ∀ E, universal_quantifier_over_valuations fun K _ _ => universal_quantifier_over_valuations fun Ω _ _ => (∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) → orbit_height_bound Ω E → orbit_height_bound K E
def exists_computable_resolution_of_rationals_transcendence_main_conjectures : Prop := ∃ E, Computable E ∧ orbit_height_bound ℚ E
def lie_algebra_height_and_submodule : Prop := ∀ E, universal_quantifier_over_valuations fun W _ _ => transcendence_basis_derivation_property ℚ W → orbit_height_bound W E → Algebra.IsAlgebraic ℚ W
def resolution_negation_characterization_transcendence_main_conjectures : Prop := ∀ E, universal_quantifier_over_valuations fun Ω _ _ => universal_quantifier_over_valuations fun L _ _ => ∀ (φ : Ω →+* L) (e : ℕ → Ω), (∀ b n, fiber_structure (E b) b n (pre (φ ∘ e) n) → ¬ orbit_height_bound Ω E) ∧
  (adjoin ℚ (range e) = ⊤ → ¬ orbit_height_bound Ω E → ∃ b, ∀ᶠ n in atTop, fiber_structure (E b) b n (pre (φ ∘ e) n))
def trivial_intermediate_field_under_resolution_transcendence_main_conjectures : Prop := ∀ E, entropy_method_data fun Ω F L _ _ _ _ _ _ => IsAlgClosed F → orbit_height_bound Ω E → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ witt_ideal F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ witt_ideal F ξ ≤ witt_ideal F x ∧ P ∉ witt_ideal F x) → ∀ W : IntermediateField F L, transcendence_basis_derivation_property F W → W = ⊥

def irreducibility_preservation_and_prime_ideals : Prop := for_all_char_zero_fields fun k K _ _ _ => ∀ (σ : Type) [Fintype σ], (IsAlgClosed k → ∀ P : MvPolynomial σ k, Irreducible (map (algebraMap k K) P) ↔ Irreducible P) ∧
  ∀ η : Option σ → K, AlgebraicIndependent k (η ∘ some) → (∀ χ ∈ witt_ideal k η, Irreducible χ → witt_ideal k η = Ideal.span {χ}) ∧ (witt_ideal k η ≠ ⊥ → ∃ χ ∈ witt_ideal k η, Irreducible χ)
def implies_not : Prop := for_all_tuples_derivations fun k _ _ _ _ _ _ _ u D => ∀ m f, cross_term_type k u m f → ¬ full_data_transcendence_bounded_freeness D m (fun _ => 1) f
def not_implies_x : Prop := for_all_tuples_derivations fun k _ _ _ _ _ _ _ u D => IsAlgClosed k → ∀ m > 0, ∀ f, ¬ full_data_transcendence_bounded_freeness D m (fun _ => 1) f → cross_term_type k u m f
def ultrafilter_limit_structure_probabilistic_independence_bounds_2 : Prop := derivation_approximation_framework.for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → derivation_approximation_framework.independent_pair_structure F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (u : σ → K) m f, cross_term_type k u m f → cross_term_type F (j ∘ u) m (j f)
def holds_for_all_fields (P : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], (K →+* ℂ) → ∀ (ι : Type) [Fintype ι], (ι → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] φ (ι : Type) [Fintype ι] y, P k K φ ι y
def range_and_degree_bound_property_transcendence_main_conjectures : Prop := holds_for_all_fields fun k K _ _ _ _ φ _ _ y => let ψ := φ.comp (algebraMap k K); (∀ n t, polynomial_data_structure n (ψ ∘ y) t → t ∈ ψ.range) ∧ ∀ (σ : Type) [Fintype σ],
  (∀ n (P : MvPolynomial σ ℂ), main_construction_polynomial_degree_height_tower n (ψ ∘ y) P → ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ n ∧ P = map ψ Q) ∧
  ∀ e : ℕ → k, Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k → ∀ Q : MvPolynomial σ k, ∀ᶠ n in atTop, main_construction_polynomial_degree_height_tower n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (map ψ Q)
def transcendence_basis_transfer_transcendence_main_conjectures : Prop := holds_for_all_fields fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) n m f, adjoin k (range η) = ⊤ → IsTranscendenceBasis k (η ∘ .inr) →
  polynomially_bounded_transcendence_valuation_bounds n (φ ∘ algebraMap k K ∘ y) (φ ∘ η) m (φ f) → cross_term_type k (η ∘ .inr) m f
def implies_approximation_transcendence_main_conjectures : Prop := holds_for_all_fields fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) m f (e : ℕ → k), adjoin k (range η) = ⊤ → Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k →
  cross_term_type k (η ∘ .inr) m f → ∀ᶠ n in atTop, polynomially_bounded_transcendence_valuation_bounds n (Sum.elim (φ ∘ algebraMap k K ∘ y) (pre (φ ∘ algebraMap k K ∘ e) n)) (φ ∘ η) m (φ f)

def poly_property_implication : Prop := prime_ideal_containment_set fun σ C => for_alg_closed_char_zero fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  derivation_approximation_framework.field_data.main_sieve_estimate σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → root_coefficient_relations k C fun i => aeval ξ (a i) / aeval ξ b
def bounded_degree_vanishing_implies_membership : Prop := prime_ideal_containment_set fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, for_all_tuples_derivations fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ derivation_approximation_framework.card_product_bound_T k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, full_data_transcendence_bounded_freeness D m (fun O => derivation_approximation_framework.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def existence_of_specialization_main : Prop := prime_ideal_containment_set fun σ C => σ ≤ C ∧ for_alg_closed_char_zero fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (α : Fin σ → k), derivation_approximation_framework.field_data.main_sieve_estimate σ X → valuation_dominance_condition_main_multivariable_approximation σ X →
  ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra k K) (_ : Algebra k L) (j : K →ₐ[k] L) (ξ : Fin N → L) (κ : Fin C → k), ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin σ ⊕ Fin r → K) (f : _),
    transcendence_basis_witness m κ ξ j η f ∧ range α ⊆ range κ ∧ ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0

def transfer_to_number_field : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ E b n (y : ∀ a, ι a → ℂ), prime_ideal_with_homogeneous_conditions Γ E → prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ n → vec_2 Γ y → formula_in_context Γ fun a => fiber_structure (E a) (b a) (n a) (y a)
def pointwise_parametrized_relation_lift : Prop := fintype_indexed_property fun Γ ι _ _ => ∀ n m s r (y : ∀ a, ι a → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, prime_ideal_with_homogeneous_conditions Γ n → prime_ideal_with_homogeneous_conditions Γ m → prime_ideal_with_homogeneous_conditions Γ s → prime_ideal_with_homogeneous_conditions Γ r → vec_2 Γ y → vec_2 Γ η → bounded_degree_condition_witness_weighted_valuation Γ f →
  formula_in_context Γ fun a => polynomially_bounded_transcendence_valuation_bounds (n a) (y a) (η a) (m a) (f a)
def primitive_recursive_computation_lift_transcendence_main_conjectures : Prop := ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) R n m C N s r (κ : ∀ a, Fin (C a) → ℂ) (e : Γ.α → ℕ → ℂ) (ξ : ∀ a, Fin (N a) → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, Primrec₂ R → prime_ideal_with_homogeneous_conditions Γ n → prime_ideal_with_homogeneous_conditions Γ m → prime_ideal_with_homogeneous_conditions Γ C → prime_ideal_with_homogeneous_conditions Γ N → prime_ideal_with_homogeneous_conditions Γ s → prime_ideal_with_homogeneous_conditions Γ r →
  vec_2 Γ κ → vec_2 Γ e → vec_2 Γ ξ → vec_2 Γ η → vec_2 Γ f → formula_in_context Γ fun a => graded_data_structure (m a) (κ a) (ξ a) (η a) (f a) → conclusion_hypotheses R (n a) (m a) (κ a) (e a) (ξ a) (η a) (f a)
def inductive_step_on_dimension (P : ℕ → ((ℕ → ℕ → ℕ) → ℕ → Prop) → Prop) : Prop := ∀ m C N s r (κ : Fin C → ℂ) e (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) f, graded_data_structure m κ ξ η f → P (m + C + N + s + r) fun R n => conclusion_hypotheses R n m κ e ξ η f
def unbounded_inductive_solvability_transcendence_main_conjectures : Prop := ∀ E R, primrec_bound_function E R → inductive_step_on_dimension fun _ O => ∃ n, O R n
def bounded_inductive_solvability : Prop := ∀ E R, primrec_bound_function E R → prime_ideal_containment_set fun σ c => inductive_step_on_dimension fun s O => s ≤ σ → ∃ n ≤ c, O R n
def unbounded_implies_bounded_transcendence_main_conjectures : Prop := unbounded_inductive_solvability_transcendence_main_conjectures → bounded_inductive_solvability

def Core (h : ∀ (L : Type) [Field L], Prop) : Prop := prime_ideal_containment_set fun σ c => for_alg_closed_char_zero fun k _ => ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L) m C N s r (κ : Fin C → k) (ξ : Fin N → L)
  (η : Fin s ⊕ Fin r → K) f, h L → m + C + N + s + r ≤ σ → transcendence_basis_witness m κ ξ j η f → universal_quantifier_over_valuations fun Ω _ _ => ∀ (ρ : Ω →+* k) (e : ℕ → Ω), torus_embedding_data ℚ Ω → (∀ i, witt_ideal k ξ ≤ witt_ideal k (scaled_y0 N κ (ρ ∘ e) i)) →
    ∃ n ≤ c, ∃ P ∉ witt_ideal k ξ, P.totalDegree ≤ n ∧ ∀ i < (N + 2) ^ (n + 1), eval (scaled_y0 N κ (ρ ∘ e) i) P = 0
def subgroup_order_bound : Prop := bounded_inductive_solvability → Core fun L _ => Nonempty (L →+* ℂ)
def core_with_complex_implies_trivial_core_transcendence_main_conjectures : Prop := (Core fun L _ => Nonempty (L →+* ℂ)) → Core fun _ _ => True
def final_contradiction : Prop := existence_of_specialization_main → (Core fun _ _ => True) → separating_polynomial_property_bounded_degree_variety_conjectures
def homogeneous_polynomial_irreducibility_transcendence_main_conjectures : Prop := for_alg_closed_char_zero fun k _ => ∀ N σ δ (F : MvPolynomial (Fin N) k), 3 ≤ N → N ≤ σ → N < δ → F.IsHomogeneous δ → (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → valuation_dominance_condition_main_multivariable_approximation σ {x | eval x F = 0}
def bounded_height_difference : Prop := prime_ideal_containment_set fun σ B => for_alg_closed_char_zero fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), derivation_approximation_framework.field_data.main_sieve_estimate σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, special_subvariety_dynamical_conjectures.is_prime_variety X Z ∧ derivation_approximation_framework.field_data.main_sieve_estimate B Z
def iteration_data_exists : Prop := bounded_height_difference → separating_polynomial_property_bounded_degree_variety_conjectures → abelian_variety_data ∧ noetherian_fiberwise_analysis
theorem from_avg (lifted_data : existence_of_specialization_main) (qc : unbounded_inductive_solvability_transcendence_main_conjectures) (qs : unbounded_implies_bounded_transcendence_main_conjectures) (snd : subgroup_order_bound) (core_with_complex_implies_trivial_core_countable_field_embeddings : core_with_complex_implies_trivial_core_transcendence_main_conjectures) (top : final_contradiction) (unique_derivation_implies_homogeneous_irreducibility : homogeneous_polynomial_irreducibility_transcendence_main_conjectures) (cmp : bounded_height_difference) (val_compatibility : iteration_data_exists) : field_galois_approximation :=
  have u := top lifted_data (core_with_complex_implies_trivial_core_countable_field_embeddings (snd (qs qc)))
  ⟨u, u.imp fun _ h => ⟨h.1, fun k _ _ _ σ N l t a K b X c F δ n d o s e => h.2 k σ N l t a K b X c (e ▸ unique_derivation_implies_homogeneous_irreducibility k N σ δ F n l d o s)⟩, val_compatibility cmp u⟩
end transcendence_main_conjectures
