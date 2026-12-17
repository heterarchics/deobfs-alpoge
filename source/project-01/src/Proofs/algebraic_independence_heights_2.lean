import Proofs.nonvanishing_existence
import Proofs.pairing_height_structure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)

def bounded_ideal_membership_property_algebraic_independence_heights_3 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι dual_algebraic_closure_Q)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω), Top S z → witt_ideal dual_algebraic_closure_Q z ∈ Ps) ∧ ∀ a : ι → dual_algebraic_closure_Q, is_pull_family S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a
def nonvanishing_witness_property : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω) (q : κ → MvPolynomial ι dual_algebraic_closure_Q), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ period_lift_condition (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ dual_algebraic_closure_Q, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def separating_polynomial_property_algebraic_independence_heights_3 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z → ∃ r : MvPolynomial ι dual_algebraic_closure_Q, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → dual_algebraic_closure_Q, is_pull_family S a → eval a r ≠ 0 → witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a
def division_witness_property : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι dual_algebraic_closure_Q), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z →
  (∀ i, polynomial_data_structure dual_algebraic_closure_Q (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ dual_algebraic_closure_Q, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, lattice_reindexing_linear_maps dual_algebraic_closure_Q (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      lattice_reindexing_linear_maps dual_algebraic_closure_Q (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def fiber_encard_bound_property : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 N, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ : Fin N → Ω), 2 ≤ T →
  filtered_ring_structure_witt_verschiebung_filtration S T → period_lift_condition ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, polynomial_data_structure dual_algebraic_closure_Q ξ (η l)}.encard ≤ (T ^ c : ℕ)
def bivariate_witness_property : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 N, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → ∃ q q' : poly_q N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → dual_algebraic_closure_Q, is_pull_family S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), period_lift_condition ξ ∧ period_lift_condition η ∧
      is_pull_family S (Sum.elim ξ η) ∧ witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b)
def main_statement_finite_dimensional : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 N, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField dual_algebraic_closure_Q Ω), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (H_det_one Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, polynomial_data_structure dual_algebraic_closure_Q ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (H_det_one Φ η))) → (∃ l, ¬ polynomial_data_structure dual_algebraic_closure_Q ξ (H_det_one Φ η l)) → Φ.d ≤ T ^ c
def finrank_growth_bound_property : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 N, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  filtered_ring_structure_witt_verschiebung_filtration S T → Top S (Sum.elim ξ η) → period_lift_condition ξ → (∀ l, polynomial_data_structure dual_algebraic_closure_Q ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p a) ∧
      finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def homogeneous_decomposition_property_algebraic_independence_heights_3 : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 20 N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i
def diophantine_approximation_bound_algebraic_independence_heights_3 : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 40 N, ∀ E p₀ D θ (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → dual_algebraic_closure_Q) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → period_lift_condition ξ → test_data E R ψ B → aeval η B ≠ 0 →
  approximation_existence_algebraic_independence_heights_3 ξ η (Φ.d ^ c) (fun a b => cost_structure Φ H a ∧ cost_structure Φ' H b ∧ μ.weight_of_pair cc ψ a b ≤ β₀) → ∃ q : lie_adjoint_and_bilinear_forms N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      cost_structure Φ H a → cost_structure Φ' H b → μ.weight_of_pair cc ψ a b ≤ β₀ + 1 / R
def height_bound_property_algebraic_independence_heights_3 : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 40 N, ∀ (S : Set (lie_adjoint_and_bilinear_forms N)) (Φ Φ' : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → filtered_ring_structure_witt_verschiebung_filtration S R → Top S (Sum.elim ξ η) →
  period_lift_condition ξ → (∀ l, polynomial_data_structure dual_algebraic_closure_Q ξ (η l)) →
  approximation_existence_algebraic_independence_heights_3 ξ η (Φ.d ^ c) (fun a b => bounded_degree_condition_witness_weighted_valuation Φ U a ∧ bounded_degree_condition_witness_weighted_valuation Φ' U b ∧ vector_height (H_det_one Φ a) ≤ U ∧ ∀ l, pair_height (H_det_one Φ' b l) ≤ h₀) →
  ∃ q : lie_adjoint_and_bilinear_forms N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → bounded_degree_condition_witness_weighted_valuation Φ U a → bounded_degree_condition_witness_weighted_valuation Φ' U b →
      ∀ l, pair_height (H_det_one Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + vector_height (H_det_one Φ a))
def number_field_height_bound_algebraic_independence_heights_3 : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : homogeneous_injective_system K N e) (X Y : Set (finsupp_zmod_p K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y → field_data (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * vector_height a ≤ vector_height (H_det_one g a) + e ^ c * U
def number_field_polynomial_system_bound : Prop := ∀ N, ∃ c ≤ hilbert_function_degree_bounds.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : homogeneous_injective_system K N e) (X Y : Set (finsupp_zmod_p K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y → field_data (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      separates_points_by_algebra_maps g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • cons_one_prefix a ∈ X → ∀ i,
        pair_height (commute_with_ring_hom g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U
def hilbert_irreducibility_property_algebraic_independence_heights_3_3 : Prop := ∀ N c₀, ∃ L k : ℕ, L + k ≤ hilbert_function_degree_bounds.Q.T (105 + 20 * N) (N + c₀) ∧ ∀ W, k ≤ W → ∀ w : parameter_conditions N L W c₀ (W ^ k), ∃ (q q' : poly_q N) (G : Fin N → poly_q N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
end height_chain_conjectures.K
