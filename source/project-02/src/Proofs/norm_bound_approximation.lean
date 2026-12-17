import Proofs.incremental_valuation_approximation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def universal_norm_bound_property (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (r : ℕ),
    (ring_hom_data L t → (Fin r → Ω) → ℝ≥0) → Prop) : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (r : ℕ)
  (ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0), admissible_norm ν (⊤ : Submodule Ω (Fin r → Ω)) → p L Ω t r ν

def norm_existence_from_finset : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (F : Type) (ρ : ℕ) (d : Finset (ExtData Ω F ρ)),
  (∃ i ∈ d, i.c ≠ 0) → Submodule.span Ω (e_image_finset d : Set (Fin ρ → Ω)) = ⊤ → ∃ ν : ring_hom_data L t → (Fin ρ → Ω) → ℝ≥0,
    admissible_norm ν (⊤ : Submodule Ω (Fin ρ → Ω)) ∧ ∀ b v, ν b v ≤ 1 ↔ v ∈ bounded_degree_set b.1 d

def summable_log_weighted : Prop := universal_norm_bound_property fun L Ω _ _ _ t r ν => ∀ κ : Fin r → Ω,
  (∀ b, ∃ c : L, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) → finite_approximation_set_exists ν κ

def place_log_inequality : Prop := universal_norm_bound_property fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  admissible_norm (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω)) ∧
  finite_dg_structure (lift_scale_factor ν Ξ) ∧ ∀ b (m m' : Matrix (Fin r) (Fin r) Ω),
    (∀ v, ν b v ≤ 1 → v ∈ Submodule.span b.1.integer (Set.range m)) →
    (∀ j, ν b (m' j) ≤ 1 ∧ ∀ a, b.1 ((Ξ *ᵥ m' j) a) ≤ 1) → m'.det ≠ 0 →
      lift_scale_factor ν Ξ b ≤ neg_log (b.1 m'.det) - neg_log (b.1 m.det)

def sup_norm_on_module : Prop := universal_norm_bound_property fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  ∀ U ≤ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin, volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) Ξ.mulVecLin ⊤) U ≤ step_mean (lift_scale_factor ν Ξ)

def approximate_basis_existence : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) (k ε : ℝ), admissible_norm ν W → (∀ U ≤ W, volume_of_submodule ν U ≤ k) → 0 < ε →
    ∃ (n : ℕ) (e : Fin n → V), LinearIndependent Ω e ∧ Submodule.span Ω (Set.range e) = W ∧
      ∑ i, max 0 (borel_step (Ω := Ω) ν e i) ≤ k + ε

def triangular_factorization_fin : Prop := universal_norm_bound_property fun L Ω _ _ _ t r ν => ∀ ε : Matrix (Fin r) (Fin r) Ω, ε.det ≠ 0 →
  (∃ m, derivation_on_polynomial_ring ν ε m) ∧ ∑ i, borel_step (Ω := Ω) ν ε i = volume_of_submodule ν (⊤ : Submodule Ω (Fin r → Ω)) ∧ ∀ m, derivation_on_polynomial_ring ν ε m → ∀ i,
    (∀ b, m b i i ≠ 0) ∧ finite_dg_structure (fun b => -neg_log (b.1 (m b i i))) ∧
      step_mean (fun b => -neg_log (b.1 (m b i i))) = borel_step (Ω := Ω) ν ε i

def approximate_valuation_extension : Prop := universal_norm_bound_property fun L Ω _ _ _ t r ν => ∀ (κ : Fin r → Ω) (ε : ℝ), finite_approximation_set_exists ν κ → 0 < ε →
  ∃ ν' : ring_hom_data L t → (Fin r → Ω) → ℝ≥0, admissible_norm ν' (⊤ : Submodule Ω (Fin r → Ω)) ∧ ν' ≤ ν ∧ finite_approximation_set_exists ν' κ ∧
    (∀ i, 0 ≤ borel_step (Ω := Ω) ν' (1 : Matrix (Fin r) (Fin r) Ω) i) ∧
    volume_of_submodule ν' (⊤ : Submodule Ω (Fin r → Ω)) ≤ ∑ i, max 0 (borel_step (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε

def linear_map_valuation_transfer : Prop := universal_norm_bound_property fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω) (κ : Fin r → Ω) (ε : ℝ),
  (∀ v, Ξ *ᵥ v = 0 → κ ⬝ᵥ v = 0) → finite_approximation_set_exists ν κ → 0 < ε → ∃ (n : ℕ) (π : Matrix (Fin (n + 1)) (Fin r) Ω)
    (κ' : Fin (n + 1) → Ω) (ν' : ring_hom_data L t → (Fin (n + 1) → Ω) → ℝ≥0), admissible_norm ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ∧
      (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) ∧ κ' ᵥ* π = κ ∧ finite_approximation_set_exists ν' κ' ∧
      (∀ i, 0 ≤ borel_step (Ω := Ω) ν' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i) ∧
      volume_of_submodule ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ≤ step_mean (lift_scale_factor ν Ξ) + ε

def invertible_matrix_existence : Prop := implies_for_all_valuation_extensions fun L Ω _ _ _ t => ∀ (r : ℕ) (ν : ring_hom_data L t → (Fin (r + 1) → Ω) → ℝ≥0)
  (P : Finset (Fin (r + 1) → Ω)) (a : Ω), admissible_norm ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) → a ≠ 0 →
    ∃ ε, ε.det ≠ 0 ∧ not_algebraically_independent_wrt_bound ν P a ε

def valuation_divisibility_axioms : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K), (∀ D, ∃ u, good_element_structure_derivation_valuation_approximation D V u) ∧
  (∀ D u, good_element_structure_derivation_valuation_approximation D V u → u ≠ 0 ∧ good_element_structure_derivation_valuation_approximation (-D) V u⁻¹ ∧ (∀ u', good_element_structure_derivation_valuation_approximation D V u' ↔ V.valuation u' = V.valuation u) ∧
    ∀ D' u', good_element_structure_derivation_valuation_approximation D' V u' → good_element_structure_derivation_valuation_approximation (D + D') V (u * u') ∧ good_element_structure_derivation_valuation_approximation (D - D') V (u / u')) ∧
  (∀ D u (n : ℕ), (good_element_structure_derivation_valuation_approximation D V u → good_element_structure_derivation_valuation_approximation ((n : ℚ) • D) V (u ^ n)) ∧ (0 < n → good_element_structure_derivation_valuation_approximation ((n : ℚ) • D) V (u ^ n) → good_element_structure_derivation_valuation_approximation D V u)) ∧
  ∀ (ι : Type) [Fintype ι] (s : ι → K) u, s ≠ 0 →
    (good_element_structure_derivation_valuation_approximation (mk_word s) V u ↔ V.valuation u = Finset.univ.sup fun i => V.valuation (s i))

def bilinear_height_inequality : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) (H N : lattice_integral_closure K)
  (c : ring_hom_data L t → Ω), bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B H → (∀ b, c b ≠ 0) → finite_dg_structure (fun b => -neg_log (b.1 (c b))) →
  (∀ b V, adjoin_simple_condition b.1 V → ∀ u, good_element_structure_derivation_valuation_approximation N V u → algebraMap Ω K (c b) / u ∈ V) →
    step_mean (fun b => -neg_log (b.1 (c b))) * B H (ef K t) ≤ B H N

def height_pair_extraction : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ B, bilinear_form_axioms L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (r : ℕ) (G : Finset W) (e : Basis (Fin (r + 2)) K W) (M : Fin (r + 2) → lattice_integral_closure K), polynomial_conditions_structure L Ω G e M →
    bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (M (.last _)) ∧ bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (M (.last _) + M (Fin.last r).castSucc)

def kaehler_differential_generators : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t x : K),
  Algebra.IsAlgebraic k⟮t, x⟯ K → Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} = ⊤

def tensor_span_reflection : Prop := ∀ (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K] (V₀ : ValuationSubring K₀),
  ∃ V : ValuationSubring K, V.comap (algebraMap K₀ K) = V₀ ∧ ∀ (Ψ : Finset (K₀ × K₀)) (ω : K₀ × K₀) (c : K),
    ω ≠ 0 → c ≠ 0 → c⁻¹ • Prod.map (algebraMap K₀ K) (algebraMap K₀ K) ω ∈
      Submodule.span V (Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' Ψ) →
        ∃ c₀ : K₀, c₀ ≠ 0 ∧ algebraMap K₀ K c₀ / c ∈ V ∧ c₀⁻¹ • ω ∈ Submodule.span V₀ (Ψ : Set (K₀ × K₀))

def no_universal_valuation_witness : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ A A', derivation_pair_structure L t x A A' → ∀ (Ψ : Finset K) (ω : K × K)
  (m : ℕ) (s : K), ω ≠ 0 → 0 < m → s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c : K, c ≠ 0 ∧
    c⁻¹ • ω ∈ Submodule.span V (ratio_pair A A' '' Ψ) ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

def inductive_predicate_transfer (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (_ : K) (r : ℕ),
    (ring_hom_data L t → (Fin (r + 1) → Ω) → ℝ≥0) → Finset (Fin (r + 1) → Ω) → Finset (multiplicative_submultiplicative K (r + 1)) → lattice_integral_closure K → lattice_integral_closure K → lattice_integral_closure K →
      Prop) : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ A A', derivation_pair_structure L t x A A' → ∀ r κ ν P G D full_reduction_construction admissible_degree_instances,
  approx_condition_A A A' κ ν P G D full_reduction_construction admissible_degree_instances → p L Ω K t x r ν P G D full_reduction_construction admissible_degree_instances

def witt_vector_valuation_span : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ A A', derivation_pair_structure L t x A A' → ∀ (r n : ℕ) κ
  (ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0) P G (ι : Type) [Fintype ι] (s : ι → K) full_reduction_construction admissible_degree_instances, s ≠ 0 →
  approx_condition_A A A' κ ν P G (mk_word s) full_reduction_construction admissible_degree_instances → ∀ (π : Matrix (Fin n) (Fin r) Ω) κ' (ν' : ring_hom_data L t → (Fin n → Ω) → ℝ≥0),
  admissible_norm ν' (⊤ : Submodule Ω (Fin n → Ω)) → (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) → κ' ᵥ* π = κ → finite_approximation_set_exists ν' κ' →
    ∃ (P' : _) (G' : _) (k : ℕ), approx_condition_A A A' κ' ν' P' G' (mk_word s + (k : ℚ) • ef K t) full_reduction_construction admissible_degree_instances

def base_case_generators_span : Prop := inductive_predicate_transfer fun L Ω K _ _ _ _ _ t x r ν P G D full_reduction_construction admissible_degree_instances => thin_condition L t x G D

def graded_family_basis_construction : Prop := inductive_predicate_transfer fun L Ω K _ _ _ _ _ t x r ν P G D full_reduction_construction admissible_degree_instances =>
  Submodule.span K (G : Set (multiplicative_submultiplicative K (r + 1))) = ⊤ ∧ ∀ ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, ε.det ≠ 0 →
    ∃ e : Basis (Fin (r + 2)) K (multiplicative_submultiplicative K (r + 1)), basis_from_matrix_condition ε e

def upper_triangular_repr : Prop := inductive_predicate_transfer fun L Ω K _ _ _ _ _ t x r ν P G D full_reduction_construction admissible_degree_instances => ∀ ε e m M, basis_from_matrix_condition ε e → derivation_on_polynomial_ring ν ε m →
  polynomial_conditions_structure L Ω G e M → ∀ b V, adjoin_simple_condition b.1 V → (∀ u, good_element_structure_derivation_valuation_approximation (M (.last _) - D) V u ↔ good_element_structure_derivation_valuation_approximation (full_reduction_construction - admissible_degree_instances) V u) ∧
    (∀ (i : Fin (r + 1)) u, (good_element_structure_derivation_valuation_approximation (M i.castSucc - D) V u → algebraMap Ω K (m b i i) / u ∈ V) ∧
      (good_element_structure_derivation_valuation_approximation (admissible_degree_instances - (M i.castSucc - D)) V u → algebraMap Ω K (m b i i)⁻¹ / u ∈ V)) ∧
    ∀ a, not_algebraically_independent_wrt_bound ν P a ε → (b.1 a = 1 → good_element_structure_derivation_valuation_approximation admissible_degree_instances V 1) → ∀ i : Fin r,
      good_element_structure_derivation_valuation_approximation (M i.castSucc.castSucc - D) V (algebraMap Ω K (m b i.castSucc i.castSucc))

def gradient_vanishing_mod_ideal : Prop := inductive_predicate_transfer fun L Ω K _ _ _ _ _ t x r ν P G D full_reduction_construction admissible_degree_instances => ∀ B z, bilinear_form_axioms L t x B → arithmetic_intersection_structure L t B D full_reduction_construction admissible_degree_instances z →
  ∀ ε e M, ε.det ≠ 0 → basis_from_matrix_condition ε e → polynomial_conditions_structure L Ω G e M →
    B full_reduction_construction (M (.last _) - D) = B full_reduction_construction full_reduction_construction ∧ B (ef K t) (M (.last _) - D) = B (ef K t) full_reduction_construction ∧
    (∀ i : Fin (r + 1), B full_reduction_construction (M i.castSucc - D) = borel_step (Ω := Ω) ν ε i * B (ef K t) full_reduction_construction ∧
      B (ef K t) (M i.castSucc - D) = 0) ∧
    ∀ a, not_algebraically_independent_wrt_bound ν P a ε → (∀ b : ring_hom_data L t, b.1 a = 1 → ∀ V, adjoin_simple_condition b.1 V → good_element_structure_derivation_valuation_approximation admissible_degree_instances V 1) →
      B full_reduction_construction full_reduction_construction - 2 * z ≤ ∑ i, B (M i - D) (M i - D)

def multi_step_construction : Prop := inductive_predicate_transfer fun L Ω K _ _ _ _ _ t x r ν P G D full_reduction_construction admissible_degree_instances => ∀ B z, bilinear_form_axioms L t x B → arithmetic_intersection_structure L t B D full_reduction_construction admissible_degree_instances z →
  (∀ i, 0 ≤ borel_step (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B full_reduction_construction full_reduction_construction ≤ volume_of_submodule ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (ef K t) full_reduction_construction + 3 * z

def scheme_structure_implies_norm_existence : Prop := main_prop_structure → norm_existence_from_finset
def scheme_structure_implies_summable_log_weighted : Prop := main_prop_structure → summable_log_weighted
def axioms_imply_matrix_determinant_norm_bound : Prop := main_prop_structure → place_log_inequality
def determinant_bound_implies_submodule_image_norm_bound : Prop := main_prop_structure → place_log_inequality → sup_norm_on_module
def scheme_structure_implies_approximate_basis : Prop := main_prop_structure → approximate_basis_existence
def scheme_structure_implies_invertible_matrix_diagonal_bound : Prop := main_prop_structure → triangular_factorization_fin
def implication_prop_f_g_to_i : Prop := main_prop_structure → hyperelliptic_data_bundle → triangular_factorization_fin → approximate_valuation_extension
def implication_e_f_i_j : Prop := main_prop_structure → sup_norm_on_module → approximate_basis_existence → approximate_valuation_extension → linear_map_valuation_transfer
def implication_h_to_invertible_matrix : Prop := main_prop_structure → hyperelliptic_data_bundle → invertible_matrix_existence
def alias_valuation_divisibility_axioms : Prop := valuation_divisibility_axioms
def implication_h_m_to_bilinear_height : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → bilinear_height_inequality
def implication_h_m_to_height_pair : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → height_pair_extraction
def alias_log_height_inequality : Prop := kaehler_differential_generators
def prop_alias_tensor_span_reflection : Prop := tensor_span_reflection
def implication_q_p_r_to_no_universal_valuation : Prop := valuation_algebraic_dependence_2.algebraic_dependence_criterion_valuation_algebraic_dependence_2 → kaehler_differential_generators → tensor_span_reflection → no_universal_valuation_witness
def implication_h_m_to_exponential_projection : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → witt_vector_valuation_span
def implication_chain_four_hypotheses_to_conclusion_a : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → no_universal_valuation_witness → base_case_generators_span
def implication_chain_three_hypotheses_to_conclusion_b : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → graded_family_basis_construction
def implication_chain_three_hypotheses_to_conclusion_c : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → upper_triangular_repr
def implication_chain_seven_hypotheses_to_conclusion_d : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → triangular_factorization_fin → bilinear_height_inequality → height_pair_extraction → upper_triangular_repr → gradient_vanishing_mod_ideal
def multidegree_valuation : Prop := main_prop_structure → hyperelliptic_data_bundle → valuation_divisibility_axioms → existence_of_module_approximation → main_inequality_scheme_height_bounds → triangular_factorization_fin → invertible_matrix_existence → base_case_generators_span → graded_family_basis_construction →
  gradient_vanishing_mod_ideal → multi_step_construction

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
