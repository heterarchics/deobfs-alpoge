import Proofs.special_polynomial_transcendence
import Proofs.partial_fraction_vanishing

noncomputable section

open Polynomial Function
open scoped Classical

namespace bounded_height_framework.partial_fraction_and_approximation_framework

open bounded_height_framework.V.extended_scheme_height_properties

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {e n : ℕ}

def derivation_apply_polynomial (D : Derivation k K K) (f : K[X]) : K[X] := f.sum fun i a => monomial i (D a)
def inv_sq [NeZero n] (Z : periodic_orbit_structure K e n) (D : Fin e → Derivation k K K) : K :=
  resultant_like_determinant Z.f (fun i => derivation_apply_polynomial (D i) Z.f) / (Z.summand_weight - 1)
def dual_basis_derivation (z : Fin e → K) (D : Fin e → Derivation k K K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0
structure sub_equiv_mapped_inductive (k : Type) [Field k] [Algebra k K] (Z : periodic_orbit_structure K e n) : Prop where
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  gen : IntermediateField.adjoin k (Set.range Z.x) = ⊤
  dim : has_transcendence_basis k K e
def Over (Z : periodic_orbit_structure K e n) (Z' : split_structure (AlgebraicClosure K) e n) : Prop :=
  Z'.f = Z.f.map (algebraMap K _) ∧ ∀ a, Z'.x a = algebraMap K _ (Z.x a)
def represents (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e) : Prop :=
  (∀ i, z i ∈ O) ∧ z i₀ ≠ 0 ∧ O.valuation (z i₀) < 1 ∧ (∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation y = O.valuation (z i₀) ^ m) ∧
    ∀ P : MvPolynomial {i // i ≠ i₀} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => z i.1) P) = 1
end

def derivation_extension_lattice_reduction (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e : ℕ), 1 ≤ e → has_transcendence_basis k K e →
    (⊤ : IntermediateField k K).FG → P k K e

def existence_of_frame_partial_fraction_and_approximation_framework : Prop := derivation_extension_lattice_reduction fun k K _ _ _ e => ∀ O : ValuationSubring K, n_residue_valuation_subring k e O →
  ∃ (z : Fin e → K) (i₀ : Fin e), represents k O z i₀
def is_orthogonal_all_levels : Prop := derivation_extension_lattice_reduction fun k K _ _ _ e => ∀ (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e),
  represents k O z i₀ → ∃ D : Fin e → Derivation k K K, dual_basis_derivation z D ∧ (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    ∀ δ : Derivation k K K, δ = ∑ i, δ (z i) • D i
def Frame : Prop := derivation_extension_lattice_reduction fun k K _ _ _ e => ∀ O : ValuationSubring K, n_residue_valuation_subring k e O →
  ∃ (v : AbsoluteValue (AlgebraicClosure K) ℝ) (q : ℝ) (z : Fin e → K) (i₀ : Fin e) (D : Fin e → Derivation k K K)
    (D' : Fin e → Derivation k (AlgebraicClosure K) (AlgebraicClosure K)), chain_and_tails_property v ∧ 0 < q ∧ q < 1 ∧
    (∀ y : K, y ∈ O ↔ v (algebraMap K _ y) ≤ 1) ∧ v (algebraMap K _ (z i₀)) = q ∧
    (∀ y : K, y ≠ 0 → ∃ m : ℤ, v (algebraMap K _ y) = q ^ m) ∧ (∀ i, z i ∈ O) ∧ dual_basis_derivation z D ∧
    (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    (∀ i y, D' i (algebraMap K _ y) = algebraMap K _ ((if i = i₀ then z i₀ else 1) * D i y)) ∧
    ∀ i h, v (D' i h) ≤ v h
def wronskian_nonvanishing_implies_result : Prop := derivation_extension_lattice_reduction fun k K _ _ _ e => ∀ (ι : Type) (y : ι → K) (m : ℕ) (H : K)
  (Ω : (Fin e → Derivation k K K) → K), IntermediateField.adjoin k (Set.range y) = ⊤ → H ≠ 0 →
  (∀ (A : Matrix (Fin e) (Fin e) K) D, Ω (fun i => ∑ j, A i j • D j) = A.det * Ω D) →
  (∀ z D, dual_basis_derivation z D → Ω D ≠ 0) →
  (∀ O : ValuationSubring K, n_residue_valuation_subring k e O → ∃ z D, (∀ i, z i ∈ O) ∧ dual_basis_derivation z D ∧ Ω D ^ m * H ∈ O ∧
    ∀ a, Ω D ^ m * H * y a ∈ O) → satisfies_global_condition k K e

def induction_scheme_on_tuples (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n], periodic_orbit_structure K e n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (Z : periodic_orbit_structure K e n),
    sub_equiv_mapped_inductive k Z → P k K e n Z

def mirror_pair_structure : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (f : K[X]), 1 ≤ e →
  e + 2 ≤ n → special_polynomial_structure k (e + 1) n f → ∃ Z : periodic_orbit_structure K e n, sub_equiv_mapped_inductive k Z
def wronskian_nonzero_partial_fraction_and_approximation_framework : Prop := induction_scheme_on_tuples fun k K _ _ _ e _ _ Z => ∀ (z : Fin e → K) (D : Fin e → Derivation k K K), dual_basis_derivation z D →
  resultant_like_determinant Z.f (fun i => derivation_apply_polynomial (D i) Z.f) ≠ 0
def denominator_not_one : Prop := induction_scheme_on_tuples fun _ _ _ _ _ _ _ _ Z => Z.summand_weight ≠ 1
def good_hypothesis : Prop := induction_scheme_on_tuples fun _ _ _ _ _ _ _ _ Z => ∃ Z', Over Z Z'
def integrality_bound_partial_fraction_and_approximation_framework : Prop := induction_scheme_on_tuples fun k K _ _ _ e n _ Z => ∀ S, 2 ≤ e → e + 3 ≤ n → special_pair_condition e n S →
  ∀ O : ValuationSubring K, n_residue_valuation_subring k e O → ∃ (z : Fin e → K) (D : Fin e → Derivation k K K),
    (∀ i, z i ∈ O) ∧ dual_basis_derivation z D ∧ inv_sq Z D ^ (action_2 e n * (action_2 e n + 1)) * Z.jac_times_prod S ^ (action_2 e n + 1) ∈ O ∧
    ∀ a, inv_sq Z D ^ (action_2 e n * (action_2 e n + 1)) * Z.jac_times_prod S ^ (action_2 e n + 1) * Z.x a ∈ O

def quotient_trdeg_lemmas : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ d → 0 < n → f.natDegree = d → IsPeriodicPt (fun z => f.eval z) n 0 → f.eval 0 = 1 →
  IntermediateField.adjoin k (Set.range f.coeff) = ⊤ → ∀ s : Fin d → K, ¬ AlgebraicIndependent k s
def minimal_period_coefficient_relation : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∀ u : Fin (d - 1) → Fin (d + 1), ∃ Ψ : MvPolynomial (Fin (d - 1)) F, Ψ ≠ 0 ∧ ∀ f : F[X], f.natDegree = d →
    minimalPeriod (fun z => f.eval z) 0 = n → f.eval 0 = 1 → MvPolynomial.eval (fun i => f.coeff (u i)) Ψ = 0
def minimal_period_all_coefficients_relation : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

structure conjunction_bundle_main_implication_framework : Prop where
  change_of_variables_partition : holomorphic_polynomial_eval
  h_holo_poly : holomorphic_polynomial_eval → partial_fraction_vanishing_complex
  nsmul_kernel_card_eq : partial_fraction_vanishing_complex → boundedness_uniqueness
  gauss_sum_quadratic : height_bound_system
  steps : height_bound_system → polynomial_conditions_structure
  h_approx_seq_prop : height_bound_system → monomial_evaluation_computation → approximation_sequence_property
  classes : height_bound_system → monomial_evaluation_computation
  dual : Dual
  generalized_permanent_either_attained_or_zero : Dual → top_existence_partial_fraction_and_approximation_framework
  edge : implicit_function_data_witt_verschiebung_filtration
  trace : lattice_reduction_core
  lift : height_bound_system → Lift
  back : height_bound_system → implicit_function_data_witt_verschiebung_filtration → lattice_reduction_core → Lift → top_shift_property
  h_no_top_below_bound : boundedness_uniqueness → height_bound_system → monomial_evaluation_computation → Dual → implicit_function_data_witt_verschiebung_filtration → lattice_reduction_core → Lift → no_top_below_bound
  below : height_bound_system → monomial_evaluation_computation → Dual → implicit_function_data_witt_verschiebung_filtration → lattice_reduction_core → Lift → equiv_structure
  isometric : approximation_sequence_property → top_existence_partial_fraction_and_approximation_framework → implicit_function_data_witt_verschiebung_filtration → top_shift_property → no_top_below_bound → equiv_structure → bound_transfer_partial_fraction_and_approximation_framework
  minor : matrix_determinant_bound_partial_fraction_and_approximation_framework
  covolume : Dual → lattice_reduction_core → bound_transfer_partial_fraction_and_approximation_framework → matrix_determinant_bound_partial_fraction_and_approximation_framework → determinant_product_bound
  det_product_implies_resultant : determinant_product_bound → resultant_bound_partial_fraction_and_approximation_framework
  smooth : boundedness_uniqueness → matrix_determinant_bound_partial_fraction_and_approximation_framework → smooth_lift_on_base
  count : noetherian_fiberwise_analysis
  depth_identities : height_bound_system → noetherian_fiberwise_analysis → bound_product_condition
  cases : height_bound_system → polynomial_conditions_structure → monomial_evaluation_computation → bound_product_condition → size_or_gap_property
  theta : height_bound_system → polynomial_conditions_structure → bound_product_condition → size_or_gap_property → V_sum
  extra : height_bound_system → polynomial_conditions_structure → bound_product_condition → diophantine_approximation_bounds
  regular : height_bound_system → polynomial_conditions_structure → bound_product_condition → size_or_gap_property → V_sum → diophantine_approximation_bounds → integrality_condition_valuation_transcendence
  partition_exists : exists_partition_for_large_n
  discrete : existence_of_frame_partial_fraction_and_approximation_framework
  step_bound_transfer : is_orthogonal_all_levels
  frame : existence_of_frame_partial_fraction_and_approximation_framework → is_orthogonal_all_levels → Frame
  betweenness_triangle_inequality : wronskian_nonvanishing_implies_result
  main_extension_construction : mirror_pair_structure
  wronskian_nonzero_4 : wronskian_nonzero_partial_fraction_and_approximation_framework
  denominator_not_one_2 : smooth_lift_on_base → wronskian_nonzero_partial_fraction_and_approximation_framework → denominator_not_one
  lifted_polynomial : good_hypothesis
  main_estimate_property : height_bound_system → resultant_bound_partial_fraction_and_approximation_framework → smooth_lift_on_base → integrality_condition_valuation_transcendence → Frame → wronskian_nonzero_partial_fraction_and_approximation_framework → denominator_not_one → good_hypothesis → integrality_bound_partial_fraction_and_approximation_framework
  monotone_error_bound_transfer : exists_partition_for_large_n → wronskian_nonvanishing_implies_result → mirror_pair_structure → wronskian_nonzero_partial_fraction_and_approximation_framework → denominator_not_one → good_hypothesis → integrality_bound_partial_fraction_and_approximation_framework → transcendence_basis_derivation_property
  dimension : quotient_trdeg_lemmas
  min_period_coeff : property_v_valuation_ring_extension → transcendence_basis_derivation_property → quotient_trdeg_lemmas → minimal_period_coefficient_relation
  minimal_period_coeff_relation : minimal_period_coefficient_relation → minimal_period_all_coefficients_relation
  no_intermediate_field : diophantine_approximation_height_bounds.bounded_periodic_points_bound → minimal_period_all_coefficients_relation → period_constraint_multivar_annihilator
  bounded_degree_polynomial_representation_height_integrality_etal : number_field_p_adic_transfer
  sieve_bilinear_field : Exists
  dense : strong_nondegeneracy

theorem conjunction_bundle_main_implication_framework.main_theorem_consequences (h : conjunction_bundle_main_implication_framework) : transcendence_basis_derivation_property ∧ number_field_p_adic_transfer ∧ Exists := by
  have hr := h.nsmul_kernel_card_eq (h.h_holo_poly h.change_of_variables_partition)
  have hg := h.gauss_sum_quadratic
  have hs := h.steps hg
  have hc := h.classes hg
  have hl := h.lift hg
  have hi := h.isometric (h.h_approx_seq_prop hg hc) (h.generalized_permanent_either_attained_or_zero h.dual) h.edge (h.back hg h.edge h.trace hl)
    (h.h_no_top_below_bound hr hg hc h.dual h.edge h.trace hl) (h.below hg hc h.dual h.edge h.trace hl)
  have ht := h.det_product_implies_resultant (h.covolume h.dual h.trace hi h.minor)
  have hm := h.smooth hr h.minor
  have hra := h.depth_identities hg h.count
  have hca := h.cases hg hs hc hra
  have hasFDeriv_re_of_hasDerivAt := h.regular hg hs hra hca (h.theta hg hs hra hca) (h.extra hg hs hra)
  have kernel_nonzero := h.denominator_not_one_2 hm h.wronskian_nonzero_4
  exact ⟨h.monotone_error_bound_transfer h.partition_exists h.betweenness_triangle_inequality h.main_extension_construction h.wronskian_nonzero_4 kernel_nonzero h.lifted_polynomial
    (h.main_estimate_property hg ht hm hasFDeriv_re_of_hasDerivAt (h.frame h.discrete h.step_bound_transfer) h.wronskian_nonzero_4 kernel_nonzero h.lifted_polynomial), h.bounded_degree_polynomial_representation_height_integrality_etal, h.sieve_bilinear_field⟩

theorem conjunction_bundle_main_implication_framework.secondary_conclusions (h : conjunction_bundle_main_implication_framework) (hB : property_v_valuation_ring_extension) (hM : diophantine_approximation_height_bounds.bounded_periodic_points_bound) :
    period_constraint_multivar_annihilator ∧ strong_nondegeneracy :=
  ⟨h.no_intermediate_field hM (h.minimal_period_coeff_relation (h.min_period_coeff hB h.main_theorem_consequences.1 h.dimension)), h.dense⟩

end bounded_height_framework.partial_fraction_and_approximation_framework
