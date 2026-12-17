import Proofs.valuation_chart_existence
import Proofs.valuation_approximation_classification
import Proofs.adelic_height_approximation
import Proofs.frame_extension_conditions
import Proofs.scheme_height_bounds_3

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical

structure main_prop_structure : Prop where
  def_X : conjecture_bundle_reduced_basis_valuation
  combined_axioms : combined_axioms_bundle
  model : main_structure_reduced_basis_valuation
  form : bundled_prop_structure_with_evaluation_and_reduction
  val_ev_dominated_by_const : valuation_approximation_main_reduced_basis_valuation
  valuation_residue_field_2 : counting_bound_axioms.main_valuation_theorem_valuation_residue_field_approximation
  tree : counting_bound_axioms.frame_offdiag_factorization_existence
  conn : def_derivation_height_main_2
  nodal : combined_coverage_property
  upper_range_set_is_closed : frame_existence_property_reduced_basis_valuation
  insert : valuation_chart_existence.valuation_extension_with_new_points
  refined : valuation_chart_existence.extension_structure_constraints
  family : frame_extension_property
  flatten_triple_indexed_function : valuation_growth_and_submultiplicativity
  pairing : derivation_extension_and_trace
  sublevel_set_inclusion_2 : sublevel_set_inclusion
  divisibility_condition : divisibility_condition_artin_hasse_witt_product
  delta_lacunary_formula : delta_function_and_lacunary_formula
  positivity : nonnegativity_and_upper_bound
  height : Height.height_bound_existence_axiom
  sign : Height.height_nonnegativity_height_implication_chain
  loc : skeleton_structure
  connect : counting_bound_axioms.frame_factorization_implies_property_S
  approx : counting_bound_axioms.approximation_sequence
  kappa_formula : counting_bound_axioms.kappa_formula_for_linear_shift
  valuation_residue_approx_4 : counting_bound_axioms.valuation_offdiag_equivalence_valuation_residue_field_approximation_3
  residue_field_approx_2 : counting_bound_axioms.non_algebraic_valuation_bound_valuation_residue_field_approximation_2
  bounded_module_condition : counting_bound_axioms.bounded_module_condition_valuation_residue_field_approximation
  valuation_characterization : counting_bound_axioms.transcendental_valuation_characterization
  transc_val_prop : counting_bound_axioms.transcendental_valuation_property
  finite_submodule_valuation : counting_bound_axioms.finite_submodule_valuation_bound
  gauss_norm_exists_2 : counting_bound_axioms.gauss_norm_exists
  witt_cross_product : lattice_reduction_dimension_formula.frame_span_condition
  galois_unipotent : lattice_reduction_dimension_formula.galois_action_on_filtration_is_unipotent
  trivial_val_on_units : lattice_reduction_dimension_formula.trivial_valuation_on_units
  h_covering_linear_sub : Height.adelic_height_approximation
  height_implication : Height.height_function_properties_height_implication_chain
  discriminant_like_poly_neighborhood_homogeneous_units : Height.cubic_height_equality_condition
  has_valuation_axioms_2 : lattice_reduction_core.has_valuation_axioms
  rescale_compat : lattice_reduction_core.rescale_compat_conditions
  critical_set_definition : approximation_refinement_reduced_basis_valuation
  degree_additivity : counting_bound_axioms.degree_additivity_under_valuation
  alg_val_extension : counting_bound_axioms.algebraic_valuation_extension

def zeta_function_structure (K : Type) [Field K] : Type := {S : Finset K // ∃ s ∈ S, s ≠ 0}

abbrev lattice_integral_closure (K : Type) [Field K] : Type := zeta_function_structure K →₀ ℚ

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]

def mk_word {ι : Type} [Fintype ι] (s : ι → K) : lattice_integral_closure K :=
  if h : ∃ a ∈ Finset.univ.image s, a ≠ 0 then Finsupp.single ⟨_, h⟩ 1 else 0

def good_element_structure_derivation_valuation_approximation (D : lattice_integral_closure K) (V : ValuationSubring K) (u : K) : Prop := ∃ (n : ℕ) (m : zeta_function_structure K →₀ ℤ), 0 < n ∧
  (∀ S, (m S : ℚ) = n * D S) ∧ V.valuation u ^ n = m.prod fun S k => S.1.sup V.valuation ^ k

variable (L Ω) in
def Over (V : ValuationSubring K) : Prop := ∀ c : L, card_le_pow_self Ω c ∈ V

variable (L Ω) in
def algebraic_independence_bounding (D : lattice_integral_closure K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → ∀ u, good_element_structure_derivation_valuation_approximation D V u → s / u ∈ V

variable (K) in
def ef (t : Ω) : lattice_integral_closure K := mk_word ![1, algebraMap Ω K t]

section step_function_structure_matrix_step_filtration_foundations

variable {ι : Type} [Fintype ι] (s : ι → F)

def low (P : valuation_subring_data_reduced_basis_valuation Ω F) : ℤ := sInf {n | ∃ i, s i ≠ 0 ∧ P.to_fin_conversion (s i) = n}

variable (Ω) in
def neg_low_s : divisor_data Ω F := .witt_vector_curry fun P => -low s P

def center_subring (P : valuation_subring_data_reduced_basis_valuation Ω F) (b : Valuation Ω ℝ≥0) : ℝ≥0 := Finset.univ.sup fun i => b (P.val (s i / P.frame_K_of_other_place ^ low s P))

variable (L) in
def weighted_sum_sieve_parameters_and_approximation (t : Ω) (P : valuation_subring_data_reduced_basis_valuation Ω F) : ℝ := -step_mean fun b : ring_hom_data L t => neg_log (center_subring s P b.1)

def inf_coefficient_bound (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) : ℝ≥0 := sInf {r | ∃ c : Ω, c ≠ 0 ∧ b c = r ∧
  ∀ V : ValuationSubring F, (∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V) → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)}

end step_function_structure_matrix_step_filtration_foundations

variable (L) (t : Ω) (x : K) (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ)

structure admissibility_conditions_scheme_height_bounds [Algebra F K] (y : F) {ι : Type} [Fintype ι] (s : ι → F) : Prop where
  fibre : finrank Ω⟮y⟯ F * B (ef K t) (mk_word (algebraMap F K ∘ s)) = (neg_low_s Ω s).degree_2
  psi_fibre_iff : ∀ (κ : Type) [Fintype κ] (s' : κ → F), s' ≠ 0 → ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L,
    (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → ∀ σ, σ = ∑ i, card_le_pow_self Ω (l i) * s i → σ ≠ 0 ∧
      finite_dg_structure (fun b : ring_hom_data L t => neg_log (inf_coefficient_bound s 1 b.1 σ)) ∧
      finrank Ω⟮y⟯ F * B (mk_word (algebraMap F K ∘ s')) (mk_word (algebraMap F K ∘ s)) =
        (property_closed_under_division Ω σ + neg_low_s Ω s).sum (fun P k => k * weighted_sum_sieve_parameters_and_approximation L s' t P) +
          norm_of_vector (fun b : ring_hom_data L t => inf_coefficient_bound s 1 b.1) σ * (neg_low_s Ω s').degree_2
  weighted_sum_bound_3 : ∀ a : ℝ, (∀ P, a ≤ weighted_sum_sieve_parameters_and_approximation L s t P) → ∀ D, algebraic_independence_bounding L Ω D → a * B (ef K t) D ≤ B (mk_word (algebraMap F K ∘ s)) D
  volume : 0 < (neg_low_s Ω s).degree_2 → ∃ c : ℝ, ∀ n : ℕ, admissible_norm (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s)) ∧
    volume_of_submodule (fun b : ring_hom_data L t => inf_coefficient_bound s n b.1) (bounded_element_submodule Ω (n • neg_low_s Ω s)) ≤
      n ^ 2 / 2 * (finrank Ω⟮y⟯ F * B (mk_word (algebraMap F K ∘ s)) (mk_word (algebraMap F K ∘ s))) + c * (n + 1)

structure bilinear_form_axioms : Prop where
  symm : ∀ D D', B D D' = B D' D
  effective_hilbert_nullstellensatz_char_zero_reduction_valuation : ∀ (S : zeta_function_structure K) D, algebraic_independence_bounding L Ω D → 0 ≤ B (Finsupp.single S 1) D
  def_X : ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [alg_closed_char_zero_with_transcendental_ext Ω F] (y : F),
    algebraMap F K y = x → ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → admissibility_conditions_scheme_height_bounds L t B y s

section Bundle

variable {W : Type} [AddCommGroup W] [Module K W] {ρ : ℕ} (G : Finset W) (e : Basis (Fin ρ) K W)

def energy_vector (V : ValuationSubring K) : Submodule V W := Submodule.span V (G : Set W)

def monic_of_neg_degree (V : ValuationSubring K) (i : Fin ρ) (u : K) : Prop :=
  ∃ w ∈ energy_vector G V, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = u

variable (Ω)

def weighted_homogeneous_support_condition (M : Fin ρ → lattice_integral_closure K) : Prop := ∀ V, Over L Ω V → ∀ i u, good_element_structure_derivation_valuation_approximation (M i) V u → monic_of_neg_degree G e V i u

def polynomial_conditions_structure (M : Fin ρ → lattice_integral_closure K) : Prop :=
  weighted_homogeneous_support_condition L Ω G e M ∧ ∀ V, Over L Ω V → ∀ i u u', good_element_structure_derivation_valuation_approximation (M i) V u → monic_of_neg_degree G e V i u' → u' / u ∈ V

variable {Ω}

def thin_condition (D : lattice_integral_closure K) : Prop := ∀ w : W, w ≠ 0 → ∀ m : ℕ, 0 < m → ∀ s : K, s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c u : K,
  c ≠ 0 ∧ good_element_structure_derivation_valuation_approximation D V u ∧ (u / c) • w ∈ energy_vector G V ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

end Bundle

def universal_quantifier_wrapper_scheme_height_bounds (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K → Prop) :
    Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
  transcendental_extension_setup L t → transcendental_extension_setup Ω x → p L Ω K t x

def existence_of_bilinear_form_scheme_height_bounds : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L _ K _ _ _ _ _ t x => ∃ B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ, bilinear_form_axioms L t x B

def existence_of_module_approximation : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W), Submodule.span K (G : Set W) = ⊤ → ∃ M, polynomial_conditions_structure L Ω G e M

def main_inequality_scheme_height_bounds : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ B, bilinear_form_axioms L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (ρ : ℕ) (G : Finset W) (e e' : Basis (Fin ρ) K W) (M M' : Fin ρ → lattice_integral_closure K) (D H : lattice_integral_closure K),
  polynomial_conditions_structure L Ω G e M → weighted_homogeneous_support_condition L Ω G e' M' → (∀ i, 0 ≤ B H (M' i - D)) → (∀ E, algebraic_independence_bounding L Ω E → 0 ≤ B H E) → 0 < B H H →
  thin_condition L t x G D → 3 * (∑ i, B (M i - D) (M i - D)) * B H H ≤ B H (∑ i, (M i - D)) ^ 2

end bounded_height_framework.scheme_height_bounds
