import Proofs.gauss_valuation_construction

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def implies_for_all_valuation_extensions (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → p L Ω t

def is_upper_bound_valuation : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (K : Type) [Field K] [Algebra Ω K] (V : ValuationSubring K),
  (Over L Ω V ↔ ∃ b : ring_hom_data L t, adjoin_simple_condition b.1 V) ∧ ∀ b : ring_hom_data L t, adjoin_simple_condition b.1 V →
    (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1

def valuation_extension_existence_main_theorems_and_valuation_conditions : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b => ∀ V : ValuationSubring F,
  (∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1) → (∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) →
    ∃ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, (w f < 1 → f ∈ V) ∧ (f ∈ V → w f ≤ 1)

def valuation_subring_bundle : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ x : valuation_subring_data_reduced_basis_valuation Ω F, (∀ f, f ∈ valuation_subring_from_p_and_b x b ↔ x.upper_tail_sup 0 f ∧ b (x.val f) ≤ 1) ∧ adjoin_simple_condition b (valuation_subring_from_p_and_b x b) ∧ adjoin_simple_condition b x.R ∧
    ∀ β, M.Over x β → ∀ a ∈ M.computable_with_exp_bound β, a ∈ valuation_subring_from_p_and_b x b ∧ a ∈ x.R) ∧
  ∀ β, (∀ f, f ∈ valuation_subring_from_beta M β ↔ M.v β.1 f ≤ 1 ∧ β.2.upper_tail_sup 0 (M.red β.1 f)) ∧ adjoin_simple_condition b (valuation_subring_from_beta M β) ∧
    (∀ a, a ∈ M.computable_with_exp_bound β ↔ ∀ V, adjoin_simple_condition b V → (∀ a' ∈ M.computable_with_exp_bound β, a' ∈ V) → a ∈ V) ∧
    ∀ a ∈ M.computable_with_exp_bound β, a ∈ valuation_subring_from_beta M β ∧ M.ev (S.H_dominates_image β) a = M.ev β a ∧ (a⁻¹ ∈ valuation_subring_from_beta M β → a⁻¹ ∈ M.computable_with_exp_bound β) ∧
      (M.ev β a ≠ 0 ↔ a ≠ 0 ∧ a⁻¹ ∈ M.computable_with_exp_bound β)

def special_inverse_set : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ V, adjoin_simple_condition b V → ∃ β, ∀ a ∈ M.computable_with_exp_bound β, a ∈ V

def m_condition_admissibility : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, gauss_valuation_nondegeneracy M G →
  (∀ x β, M.Over x β → gauss_valuation_on_polynomials M G x = -x.to_fin_conversion (G β)) ∧ (∀ β : S.dependent_pair_type, gauss_valuation_on_field_extension M G β.1 β.2 = -M.lift_to_pair_construction Ω β (G β) ∧
    gauss_valuation_on_field_extension M G (S.H_dominates_image β).1 (S.H_dominates_image β).2 = -M.lift_to_pair_construction Ω (S.H_dominates_image β) (G β) ∧
    gauss_valuation_supremum M G β.1 = M.v β.1 (G β) ∧ gauss_valuation_supremum M G (S.H_dominates_image β).1 = M.v (S.H_dominates_image β).1 (G β)) ∧ (∀ i, gauss_valuation_supremum M G i ≠ 0) ∧
  (∀ φ, φ ∈ phi_set_membership M G ↔ φ ∈ bounded_element_submodule Ω (gauss_valuation_on_polynomials M G) ∧ max_normalized_valuation_ratio M G φ ≤ 1) ∧
  (∀ (c : Ω) φ, max_normalized_valuation_ratio M G (c • φ) = b c * max_normalized_valuation_ratio M G φ) ∧
  ∀ W : Submodule Ω F, Module.Finite Ω W → has_orthogonal_basis b (max_normalized_valuation_ratio M G) W

def m_condition_degree_expansion : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, gauss_valuation_nondegeneracy M G → (gauss_valuation_on_polynomials M G).degree_2 = ∑ i, gauss_valuation_exponent M G i ∧
  (∀ φ, φ ≠ 0 → ∀ i, {P | M.lift_to_pair_construction Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧ ∑ᶠ P, M.lift_to_pair_construction Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = gauss_valuation_exponent M G i) ∧
  ∀ φ ∈ phi_set_membership M G, ∀ i, M.v i φ = gauss_valuation_supremum M G i → 0 ≤ gauss_valuation_exponent M G i

def m_condition_algebraic_closure : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ f, f ≠ 0 → gauss_valuation_nondegeneracy M (fun _ => f) ∧ gauss_valuation_on_polynomials M (fun _ => f) = -property_closed_under_division Ω f ∧ ∀ i, gauss_valuation_exponent M (fun _ => f) i = 0) ∧
  ∀ G, gauss_valuation_nondegeneracy M G → (∀ n : ℤ, gauss_valuation_nondegeneracy M (G ^ n) ∧ gauss_valuation_on_polynomials M (G ^ n) = n • gauss_valuation_on_polynomials M G ∧
      ∀ i, gauss_valuation_on_field_extension M (G ^ n) i = n • gauss_valuation_on_field_extension M G i ∧ gauss_valuation_exponent M (G ^ n) i = n * gauss_valuation_exponent M G i ∧ gauss_valuation_supremum M (G ^ n) i = gauss_valuation_supremum M G i ^ n) ∧
    (∀ G', gauss_valuation_nondegeneracy M G' → gauss_valuation_nondegeneracy M (G * G') ∧ gauss_valuation_on_polynomials M (G * G') = gauss_valuation_on_polynomials M G + gauss_valuation_on_polynomials M G' ∧
      ∀ i, gauss_valuation_on_field_extension M (G * G') i = gauss_valuation_on_field_extension M G i + gauss_valuation_on_field_extension M G' i ∧ gauss_valuation_exponent M (G * G') i = gauss_valuation_exponent M G i + gauss_valuation_exponent M G' i ∧
        gauss_valuation_supremum M (G * G') i = gauss_valuation_supremum M G i * gauss_valuation_supremum M G' i) ∧
    ∀ G', (∀ β, G' β ≠ 0 ∧ G' β / G β ∈ M.computable_with_exp_bound β ∧ G β / G' β ∈ M.computable_with_exp_bound β) → gauss_valuation_nondegeneracy M G' ∧ gauss_valuation_on_polynomials M G' = gauss_valuation_on_polynomials M G ∧
      gauss_valuation_on_field_extension M G' = gauss_valuation_on_field_extension M G ∧ gauss_valuation_supremum M G' = gauss_valuation_supremum M G ∧ phi_set_membership M G' = phi_set_membership M G

def m_condition_existence : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M =>
  (gauss_valuation_nondegeneracy M (M.gen X)⁻¹ ∧ gauss_valuation_on_polynomials M (M.gen X)⁻¹ = X.K ∧
    ∀ i, gauss_valuation_exponent M (M.gen X)⁻¹ i = S.d i ∧ gauss_valuation_supremum M (M.gen X)⁻¹ i = M.v i (X.D (M.z i))) ∧
  ∀ E : divisor_data Ω F, (∀ x, E x ≠ 0 → M.sp x ∉ S.count_in_N) → ∃ G, gauss_valuation_nondegeneracy M G ∧ gauss_valuation_on_polynomials M G = E ∧ gauss_valuation_on_field_extension M G = M.push E ∧
    (∀ i, gauss_valuation_supremum M G i = 1) ∧ ∀ β ∈ S.count_in_N, G β = 1

def graded_trace_decomposition : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ (s : S.ι → Ω) (k : S.dependent_pair_type → ℤ) (G : S.dependent_pair_type → F),
  (∀ i, s i ≠ 0) → (∀ β ∈ S.count_in_N, neg_log (b (s (S.H_dominates_image β).1)) - neg_log (b (s β.1)) = k β * M.edge_length β) →
  (∀ β, G β = s β.1 • if β ∈ S.count_in_N then M.par β ^ k β else 1) → gauss_valuation_nondegeneracy M G ∧ gauss_valuation_on_polynomials M G = 0 ∧
    ∀ i, gauss_valuation_supremum M G i = b (s i) ∧ gauss_valuation_exponent M G i = -∑ β ∈ S.count_in_N with β.1 = i, k β

def rational_flow_solvability : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (w : S.dependent_pair_type → ℚ) (e : S.ι → ℚ), S.group_action_transitive →
  (∀ β ∈ S.count_in_N, 0 < w β ∧ w (S.H_dominates_image β) = w β) → ∑ i, e i = 0 →
    ∃ h : S.ι → ℚ, ∀ i, ∑ β ∈ S.count_in_N with β.1 = i, w β * (h β.1 - h (S.H_dominates_image β).1) = e i

def m_condition_integer_approximation : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ gauss_valuation_nondegeneracy M G ∧ gauss_valuation_on_polynomials M G = 0 ∧ ∀ i, gauss_valuation_exponent M G i = n * e i) ∧
  ∀ (e : S.ι → ℤ) (c : ℤ), 0 ≤ e → e ≠ 0 → ∃ (n₀ : ℕ) (G : _), gauss_valuation_nondegeneracy M G ∧ gauss_valuation_on_polynomials M G = 0 ∧
    ∀ n ≥ n₀, ∀ i, c ≤ n * e i + gauss_valuation_exponent M G i

def surjective_pair_condition : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, gauss_valuation_nondegeneracy M G → tree_data_validity M G T →
  bounded_element_submodule Ω (X.K - gauss_valuation_on_polynomials M G) = ⊥ ∧ ∀ h : S.ι → F, (∀ β, h β.1 / G β ∈ valuation_subring_from_beta M β) →
    (∀ β ∈ S.count_in_N, M.ev β (h β.1 / G β) = M.ev (S.H_dominates_image β) (h (S.H_dominates_image β).1 / G β)) →
      ∃ φ ∈ phi_set_membership M G, ∀ i, M.v i (φ - h i) < gauss_valuation_supremum M G i

def m_condition_finite_pole_approximation : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, gauss_valuation_nondegeneracy M G → tree_data_validity M G T →
  ∀ h : S.dependent_pair_type → F, (∀ β, (h (S.H_dominates_image β) - h β) / G β ∈ M.computable_with_exp_bound β) →
    (∀ i P P', M.v i (h ⟨i, P⟩ - h ⟨i, P'⟩) ≤ gauss_valuation_supremum M G i) → {x : valuation_subring_data_reduced_basis_valuation Ω F | ¬x.upper_tail_sup 0 (h (M.sp x))}.Finite →
      ∃ φ, ∀ β, (φ - h β) / G β ∈ M.computable_with_exp_bound β

def combinatorial_structure_probabilistic_independence_bounds_2 : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ G (n : ∀ i, divisor_data L (S.K i)) (a : S.dependent_pair_type → F),
  gauss_valuation_nondegeneracy M G → (∀ i, 0 ≤ n i ∧ S.d i + (n i).degree_2 < gauss_valuation_exponent M G i) →
  (∀ β, a β / G β ∈ M.computable_with_exp_bound β ∧ a (S.H_dominates_image β) = a β) → ∃ φ ∈ phi_set_membership M G,
    ∀ β : S.dependent_pair_type, β.2.upper_tail_sup (n β.1 β.2 + S.indicator_divisor β.1 β.2) (M.red β.1 ((φ - a β) / G β))

def m_condition_evaluation_surjectivity : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, gauss_valuation_nondegeneracy M G → ∀ β,
  ((∀ i, S.d i + 1 < gauss_valuation_exponent M G i) → ∃ φ ∈ phi_set_membership M G, M.ev β (φ / G β) = 1) ∧
  ((∀ i, S.d i + 2 < gauss_valuation_exponent M G i) → ∃ φ ∈ phi_set_membership M G, β.2.to_fin_conversion (M.red β.1 (φ / G β)) = 1 ∧
    (β ∈ S.count_in_N → (S.H_dominates_image β).2.upper_tail_sup 2 (M.red (S.H_dominates_image β).1 (φ / G β))))

def descent_data_frobenius_lifting : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ ψ : ring_hom_data L t → ℝ, finite_dg_structure ψ → 0 < step_mean ψ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ ψ b + neg_log (b.1 a)

def valuation_growth_finiteness : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => finite_dg_structure (fun b : ring_hom_data L t => neg_log (max 1 (b.1 t))) ∧
  step_mean (fun b : ring_hom_data L t => neg_log (max 1 (b.1 t))) = -1 ∧
  ∀ φ : ring_hom_data L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → finite_dg_structure (fun b => neg_log (φ b)) →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k

def module_approximation_by_finite_set : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V), admissible_norm ν W → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset V, ∀ b,
    (∀ q ∈ A, q ∈ W ∧ ν b q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ W, ν b v ≤ max 1 (b.1 t) ^ k →
      ∃ c : V → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ A, c q • q

def ultraproduct_transfer_framework : Prop := ∀ (Ω K W : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup W] [Module K W] (G : Finset W)
  (w : W), (∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ energy_vector G V) → ∃ A : Finset Ω,
    ∀ (V : ValuationSubring K) (c : K), c ∈ V → (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c • w ∈ energy_vector G V

def transcendence_degree_realization : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t => ∀ (C : derivation_interpolation_data L F t) (Φ : Finset F),
  (∃ C' : derivation_interpolation_data L F t, C'.X = C.X ∧ C.N.1 ≤ C'.N.1 ∧ ∀ γ, ∀ u ∈ Φ, C'.ρ γ u = u) ∧
  ∀ (b : ring_hom_data L t) w z, valuation_subring_condition_Frame b.1 w z → ∃ N : finite_intermediate_fields L t, ∀ γ : Ω ≃ₐ[C.N.1] Ω, (∀ a ∈ N.1, γ a = a) →
    b.row_op_closed_property γ b → ∀ f, w (C.ρ γ f) = w f

def linear_independence_from_nonmembership : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t => ∀ (x : F) (r : ℕ) (e : Fin r → F),
  (∀ c, x ≠ algebraMap Ω F c) → LinearIndependent Ω e →
    generic_valuation_property fun b : ring_hom_data L t => ∀ w, valuation_subring_condition_Frame b.1 w x → orthogonal_basis b.1 w e

def weight_function_on_submodule : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t => ∀ (C : derivation_interpolation_data L F t) (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → F → ℝ≥0)
  (W : Submodule Ω F), (∀ b, has_orthogonal_basis b.1 (ν b) W) → (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b b', (∀ a ∈ N.1, γ a = a) → b.row_op_closed_property γ b' →
    ∀ φ ∈ W, C.ρ γ φ ∈ W → ν b' φ = ν b (C.ρ γ φ)) →
  generic_valuation_property (fun b => ∃ w, valuation_subring_condition_Frame b.1 w C.X.x ∧ ∀ φ ∈ W, ν b φ = w φ) → admissible_norm ν W

def valuation_membership_in_value_group : Prop := induction_scheme_reduced_basis_valuation fun L Ω F _ _ _ _ _ _ X b S M => ∀ u, (∀ w, valuation_subring_condition_Frame b w u → ∃ i, M.v i = w) →
  ∀ β, u ∈ M.computable_with_exp_bound β ∨ u⁻¹ ∈ M.computable_with_exp_bound β

def finite_set_chart_decomposition : Prop := uniformly_for_all_frames fun L Ω F _ _ _ _ _ _ X b => ∀ Φ : Finset F, ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S),
  full_reduction_structure_axioms X b M ∧ tendsto_cubic_bound M Φ ∧ ∀ u ∈ Φ, ∀ w, valuation_subring_condition_Frame b w u → ∃ i, M.v i = w

def frame_chart_with_subsingleton_index : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  generic_valuation_property fun b : ring_hom_data L t => ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms X b.1 M ∧ tendsto_cubic_bound M Φ ∧ Subsingleton S.ι ∧
    ∀ w, valuation_subring_condition_Frame b.1 w X.x ↔ ∃ i, M.v i = w

def property_existence : Prop := unconditional_element_property_lift fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  ∃ 𝒜 : extended_polynomial_valuation_conditions L F t, atlas_condition 𝒜 X Φ

def equivalent_characters : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ B, bilinear_form_axioms L t x B → ∀ D N : lattice_integral_closure K,
  (∀ (N' : lattice_integral_closure K) (s : K), s ≠ 0 → (∀ V, Over L Ω V → ∃ u, good_element_structure_derivation_valuation_approximation N V u ∧ good_element_structure_derivation_valuation_approximation N' V (s * u)) → B D N = B D N') ∧
  ∀ ψ : ring_hom_data L t → ℝ, finite_dg_structure ψ → (∀ b, ∃ c : Ω, neg_log (b.1 c) = -ψ b ∧ ∀ V, adjoin_simple_condition b.1 V → good_element_structure_derivation_valuation_approximation N V (algebraMap Ω K c)) →
    B D N = step_mean ψ * B D (ef K t)

def main_theorem_statement_a : Prop := main_prop_structure → is_upper_bound_valuation
def main_theorem_statement_b : Prop := main_prop_structure → valuation_extension_existence_main_theorems_and_valuation_conditions
def main_theorem_statement_c : Prop := main_prop_structure → valuation_subring_bundle
def approximation_classification_chain : Prop := main_prop_structure → is_upper_bound_valuation → valuation_extension_existence_main_theorems_and_valuation_conditions → valuation_subring_bundle → special_inverse_set
def main_theorem_statement_d : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility
def main_theorem_part_e : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility → m_condition_degree_expansion
def main_theorem_part_f : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility → m_condition_algebraic_closure
def main_theorem_part_g : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility → m_condition_existence
def derivation_and_valuation_properties : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility → graded_trace_decomposition
def rational_flow_solvability_alias : Prop := rational_flow_solvability
def integer_approximation_implication : Prop := main_prop_structure → m_condition_algebraic_closure → graded_trace_decomposition → rational_flow_solvability → m_condition_integer_approximation
def is_additive_surjective_map_prop : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility → m_condition_degree_expansion → m_condition_algebraic_closure → surjective_pair_condition
def finite_pole_approximation_implication : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility → surjective_pair_condition → m_condition_finite_pole_approximation
def lattice_axioms_to_linear_independence_vanishing : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility → m_condition_degree_expansion → surjective_pair_condition → combinatorial_structure_probabilistic_independence_bounds_2
def admissibility_implies_evaluation_surjectivity : Prop := main_prop_structure → valuation_subring_bundle → m_condition_admissibility → combinatorial_structure_probabilistic_independence_bounds_2 → m_condition_evaluation_surjectivity
def cubic_substitution_nonvanishing : Prop := main_prop_structure → descent_data_frobenius_lifting
def scheme_structure_implies_valuation_growth_finiteness : Prop := main_prop_structure → valuation_growth_finiteness
def valuation_growth_implies_module_approximation : Prop := main_prop_structure → valuation_growth_finiteness → module_approximation_by_finite_set
def rank_two_boundedness_prop : Prop := ultraproduct_transfer_framework
def scheme_structure_implies_restricted_galois_action : Prop := main_prop_structure → transcendence_degree_realization
def scheme_structure_implies_linear_independence_from_nonmembership : Prop := main_prop_structure → linear_independence_from_nonmembership
def nonmembership_linear_independence_implies_weight_function : Prop := main_prop_structure → linear_independence_from_nonmembership → weight_function_on_submodule
def two_hypothesis_implication_to_valuation_membership : Prop := main_prop_structure → valuation_subring_bundle → valuation_membership_in_value_group
def two_hypothesis_implication_to_finite_chart_decomposition : Prop := main_prop_structure → valuation_membership_in_value_group → finite_set_chart_decomposition
def three_hypothesis_implication_to_frame_chart_existence : Prop := main_prop_structure → linear_independence_from_nonmembership → valuation_membership_in_value_group → frame_chart_with_subsingleton_index
def implication_to_covering : Prop := main_prop_structure → transcendence_degree_realization → finite_set_chart_decomposition → frame_chart_with_subsingleton_index → property_existence
def four_hypothesis_implication_to_equivalent_characters : Prop := main_prop_structure → is_upper_bound_valuation → descent_data_frobenius_lifting → valuation_growth_finiteness → equivalent_characters

end main_theorems_and_valuation_conditions

structure hyperelliptic_data_bundle : Prop where
  under : main_theorems_and_valuation_conditions.is_upper_bound_valuation
  rings : main_theorems_and_valuation_conditions.valuation_subring_bundle
  centre : main_theorems_and_valuation_conditions.special_inverse_set
  one : main_theorems_and_valuation_conditions.m_condition_admissibility
  deg : main_theorems_and_valuation_conditions.m_condition_degree_expansion
  mul : main_theorems_and_valuation_conditions.m_condition_algebraic_closure
  m_condition_existence_2 : main_theorems_and_valuation_conditions.m_condition_existence
  vertical : main_theorems_and_valuation_conditions.graded_trace_decomposition
  laplace_transform_laplace_transform_analyticity : main_theorems_and_valuation_conditions.m_condition_integer_approximation
  surjective_cover : main_theorems_and_valuation_conditions.surjective_pair_condition
  approximation_existence_with_valuation_bound : main_theorems_and_valuation_conditions.m_condition_finite_pole_approximation
  construct_jacket_instance : main_theorems_and_valuation_conditions.combinatorial_structure_probabilistic_independence_bounds_2
  composition_is_well_behaved : main_theorems_and_valuation_conditions.m_condition_evaluation_surjectivity
  core_K_indexed : main_theorems_and_valuation_conditions.descent_data_frobenius_lifting
  valuation_growth : main_theorems_and_valuation_conditions.valuation_growth_finiteness
  module_approximation : main_theorems_and_valuation_conditions.module_approximation_by_finite_set
  lift_to_QD : main_theorems_and_valuation_conditions.ultraproduct_transfer_framework
  witness_equality_extension : main_theorems_and_valuation_conditions.transcendence_degree_realization
  lin_indep_from_nonmem : main_theorems_and_valuation_conditions.linear_independence_from_nonmembership
  trace_inequality_for_minimal_weight : main_theorems_and_valuation_conditions.weight_function_on_submodule
  valuation_membership_3 : main_theorems_and_valuation_conditions.valuation_membership_in_value_group
  finite_chart_decomposition : main_theorems_and_valuation_conditions.finite_set_chart_decomposition
  frame_chart : main_theorems_and_valuation_conditions.frame_chart_with_subsingleton_index
  atlas : main_theorems_and_valuation_conditions.property_existence
  T_r_determine_point : main_theorems_and_valuation_conditions.equivalent_characters

end bounded_height_framework.scheme_height_bounds
