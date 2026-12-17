import Proofs.fast_growing_bounds_algebraic
import Proofs.transcendence_main_hypotheses
import Proofs.bounded_integral_element
import Proofs.iterated_power_tower

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_growth_height_transcendence
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic NumberField
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 integer_matrix_properties monic_bounded_coeff_condition)
open matrix_quadratic_form_bounds.number_theoretic_transfer (valuation_ring_contraction)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open approximation_growth_bounds (E)
open almost_complex_lattice_automorphic.H.countability_and_automorphisms (isomorphism_data_affine_map_intertwining)

def theta_function_properties_trace_identities_and_valuation_bounds {σ L : Type} [Field L] (T : σ → L) (a : L) (X : ℕ) : Prop := ∃ p, monic_bounded_coeff_condition p X ∧ p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) a = 0
def E_le_A : Prop := ∀ j R, growth_param_conditions R → R + 2 * j ≤ E 1 R → E j R ≤ A 3 R
def step_two_vanishing_transfer : Prop := ∀ (σ τ L : Type) [Fintype σ] [Fintype τ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (w : τ → L) a (X ν : ℕ),
  growth_param_conditions X → Fintype.card τ ≤ X → 0 < ν → ν ≤ X → (∀ i, theta_function_properties_trace_identities_and_valuation_bounds T (ν * w i) X) → theta_function_properties_trace_identities_and_valuation_bounds w a X → theta_function_properties_trace_identities_and_valuation_bounds T (ν ^ matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2.scaling_factor_existence X * a) (E 1 X)
def m_def_14 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (X : ℕ), growth_param_conditions X →
  (∀ (q : Polynomial (MvPolynomial σ ℤ)) a, q.natDegree ≤ X → (∀ k, integer_matrix_properties (q.coeff k) X (2 ^ X)) → q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) a = 0 →
    theta_function_properties_trace_identities_and_valuation_bounds T (eval_ring_hom_transcendence_valuation_bounds_3 T q.leadingCoeff * a) (E 1 X)) ∧
  ∀ s : Finset L, s.card ≤ X → (∀ a ∈ s, theta_function_properties_trace_identities_and_valuation_bounds T a X) → (∃ p, monic_bounded_coeff_condition p (E 1 X) ∧ ∀ a ∈ s, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) a = 0) ∧
    ∃ F, F ≠ 0 ∧ integer_matrix_properties F (E 1 X) (2 ^ E 1 X) ∧ ∀ a ∈ s, theta_function_properties_trace_identities_and_valuation_bounds T (eval_ring_hom_transcendence_valuation_bounds_3 T F / a) (E 2 X)
structure transcendence_structure_bounded_growth_height_transcendence {κ : Type} (s : κ → ℂ) (G : isomorphism_data_affine_map_intertwining κ) (pt : integral_closure_with_rationals G.x →+* ℂ) (X Z : ℕ) : Prop where
  le : G.n ≤ X ∧ G.M ≤ X
  int : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds G.x (G.M * G.ξ i) X
  to_mvpolynomial : ∀ j, theta_function_properties_trace_identities_and_valuation_bounds G.ξ (G.x j) X
  ev : ∀ i, val pt (G.ξ i) = s i
  val_power_bound : ∀ a, theta_function_properties_trace_identities_and_valuation_bounds G.x a Z → val pt a = 0 → a = 0
  rel : ∀ f : MvPolynomial κ ℤ, integer_matrix_properties f X (2 ^ X) → aeval s f = 0 → aeval G.ξ f = 0
  alg : ∀ P : MvPolynomial κ ℂ, analytic_path_structure X P → eval s P = 0 → eval (fun i => G.j (G.ξ i)) P = 0
def transcendence_existence_prop : Prop := ∀ (κ : Type) [Fintype κ] (s : κ → ℂ) (k R : ℕ), growth_param_conditions R → Fintype.card κ ≤ R →
  ∃ G pt X, R ≤ X ∧ X ≤ E ((k + R + 9) * (R + 1)) R ∧ G.n ≤ R ∧ transcendence_structure_bounded_growth_height_transcendence s G pt X (E k X)
def main_specialization_theorem_analytic_structural_axioms : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K) (X Y : ℕ), growth_param_conditions X → n ≤ X →
  E (20 * n + 20) X ≤ Y → AlgebraicIndependent ℚ x → Φ.card ≤ X → (∀ φ ∈ Φ, φ ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds x φ X) → ∃ (Ψ : Finset K) (N e : ℕ),
    Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧ N ≤ Y ∧ e ≤ Y ∧ Ψ.card ≤ Y ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ theta_function_properties_trace_identities_and_valuation_bounds x ψ Y) ∧
      ∀ a, ∃ t : Fin n → K, coeff_ratio_eq Ψ N e a t ∧ ∀ ψ ∈ Ψ, theta_function_properties_trace_identities_and_valuation_bounds t (N * ψ) Y
def growth_bound_analytic_matrix_symplectic : Prop := ∀ n R : ℕ, growth_param_conditions R → n ≤ R → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.lattice_reindexing_linear_maps T (x i) Y (2 ^ Y)) →
  Module.finrank (kernel_sub T) (IntermediateField.adjoin (kernel_sub T) (Set.range x)) ≤ Y → (∀ φ : integral_closure_with_rationals T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ E 2 R ∧ ∀ 𝔪 : Ideal (over_element_in_subring T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : over_element_in_subring T) ∈ 𝔪
def integral_element_bound_bounded_growth_height_transcendence : Prop := ∀ (ζ : ℂ) R, growth_param_conditions R → IsIntegral ℤ ζ → vanishing_ideal_cone_geometry R ζ → ∃ c : ℕ, c ≤ E 5 R ∧ 0 < c ∧ U.bounded_integral_element_diophantine_approximation_valuation_3 c ζ ∧
  (∀ O σ, O.valuation (c : ℂ) = 1 → valuation_ring_contraction O σ → σ ζ = ζ) ∧
  ∀ (k : vector_field_and_frame_conditions) [NumberField k], ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * c

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ)
def evaluation_set_equivalence (R : ℕ) : Prop := ∀ c₀, ∃ 𝓟 : Set (MvPolynomial (Fin (C.r 3)) ℂ), (∀ P ∈ 𝓟, analytic_path_structure R P) ∧ ∀ u, bounded_prime_predicate C u →
  ((∀ P ∈ 𝓟, eval u P = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ proportional_entries_from (C.θ 3) c₀ x = u)
def main_hypothesis_structure_hypothesis_chains_and_bounded_existence (R : ℕ) : Prop := growth_param_conditions R ∧ C.r 3 + 2 ≤ R ∧ vanishing_ideal_cone_geometry R ζ ∧ evaluation_set_equivalence C R
def valuation_injectivity_condition (m c : ℕ) : Prop := ∀ l Y (Λ : AuxiliaryDataStructure C ζ m l Y), 2 ≤ Y → ∀ x ∈ D.X, ∀ c₀, C.θ 3 x c₀ ≠ 0 → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, proportional_entries_from (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def auxiliary_approximation_property_bounded_growth_height_transcendence (t : Bool) (m₀ m c : ℕ) : Prop := ∀ y (k : vector_field_and_frame_conditions) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.monotone_predicate_le k y →
  C.bounded_growth_embeddings k y η → unimodular_closure_property D U y → D.projection_structure_step_filtration_projection U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (diophantine_triple_conditions C y O ↔ ¬ t) ∧ (t → ∃ σ, valuation_ring_contraction O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ field_data C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ h_finset_member ∈ ℱ,
    ∃ (I : index_data_structure C m) (x : _) (k' : vector_field_and_frame_conditions) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ shift_le_x I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ prime_set_valuation_condition I ζ m₀ c P' x y' v h_finset_member w
theorem eval_one_iff_mem_span (t : Bool) : H.def_family_of_subgroups t ↔ uniform_predicate_hypothesis fun _ C ζ => ∀ m₀, commutativity_under_transfer C → ∃ m c, auxiliary_approximation_property_bounded_growth_height_transcendence C ζ t m₀ m c := Iff.rfl
def h_injectivity_bound : Prop := uniform_predicate_hypothesis fun _ C ζ => ∀ m R, main_hypothesis_structure_hypothesis_chains_and_bounded_existence C ζ R → m ≤ R → valuation_injectivity_condition C ζ m (A 3 R)
open Classical in
def jet_extension_local : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, commutativity_under_transfer C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (proportional_entries_from (C.θ 3) c₀ p)) →
  growth_param_conditions X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → valuation_injectivity_condition C ζ m₀ X → (∀ ψ ∈ Ψ, theta_function_properties_trace_identities_and_valuation_bounds t (N * ψ) X) →
  ∀ a m (I : index_data_structure C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), coeff_ratio_eq Ψ N e a t → I.c₀ = c₀ → ¬ I.t → shift_le_x I ζ x (fun i => y i) → E 9 X ≤ P → y I.z ≠ 0 →
    unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → prime_set_valuation_condition I ζ m₀ (E 9 X) P x y v 𝒬 w
def def_family_of_subgroups (t : Bool) : Prop := uniform_predicate_hypothesis fun _ C ζ => ∀ m₀ R, main_hypothesis_structure_hypothesis_chains_and_bounded_existence C ζ R → m₀ ≤ R → commutativity_under_transfer C → ∃ m c, m ≤ A 9 R ∧ c ≤ A 9 R ∧ auxiliary_approximation_property_bounded_growth_height_transcendence C ζ t m₀ m c
def h_combined_implication : Prop := E_le_A → m_def_14 → transcendence_existence_prop → growth_bound_analytic_matrix_symplectic → h_zero_set_characterization → h_linear_dependence_transfer → h_injectivity_bound
def to_p_adic_l_function_existence_3 : Prop := m_def_14 → field_automorphism_transfer → h_linear_dependence_transfer → primitive_root_conjugation → h_polynomial_valuation_bound → N.automorphism_power_factorization_analytic_structural_axioms → jet_extension_local
def true_case_hypothesis_bundle : Prop := E_le_A → integral_element_bound_bounded_growth_height_transcendence → h_injectivity_bound → field_automorphism_transfer → matrix_quadratic_form_bounds.number_theoretic_transfer.rational_point_approximation_bound → matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding → def_family_of_subgroups true
def false_case_hypothesis_bundle : Prop := E_le_A → step_two_vanishing_transfer → m_def_14 → transcendence_existence_prop → main_specialization_theorem_analytic_structural_axioms → integral_element_bound_bounded_growth_height_transcendence → h_injectivity_bound → jet_extension_local → matrix_quadratic_form_bounds.number_theoretic_transfer.prime_field_extension → matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding → def_family_of_subgroups false
end fast_growing_bounds_algebraic.bounded_growth_height_transcendence
