import Proofs.multiplicative_seq_eval
import Proofs.local_resolution_config
import Proofs.discriminant_fiber_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting (step_function_structure_matrix_step_filtration_foundations leading_term_at_k)
open discriminant_fiber_algebra (denominator_2 order_gap_property proper_flat_cover_structure dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 adjoin_element_of_sequence quadratic_extension_data shift vanishing_hom_set second_order_expansion)

def shift_pair_condition {g n k d : ℕ} (M : extended_curve_data ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : resolution_configuration_properties k d n) : Prop :=
  (∀ φ f : M.ring, φ.1 = shift M.tostep_function_structure_matrix_step_filtration_foundations k a → f.1 = shift M.tostep_function_structure_matrix_step_filtration_foundations (k + 1) a' → quadratic_extension_data φ f u.1) ∧
    ∀ i, u.2 i = (gen_element_of_index_schanuel_main_existence (M.val i) (shift M.tostep_function_structure_matrix_step_filtration_foundations k a), gen_element_of_index_schanuel_main_existence (M.val i) (shift M.tostep_function_structure_matrix_step_filtration_foundations (k + 1) a'))

def separability_polynomial_characterization_analytic_shift_and_subalgebra_2 : Prop := ∀ k : ℕ, 0 < k → ∃ Θ : MvPolynomial (Option (configuration_type_transcendence_size_parameter_2 k)) ℤ, ∀ (d : ℕ) (u : integral_data k d) (T : ℂ),
  MvPolynomial.aeval (fun o : Option (configuration_type_transcendence_size_parameter_2 k) => o.elim T u.1) Θ ≠ 0 ↔ (u.F T).Separable

def fiberwise_factorization_existence : Prop := ∀ (g n k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (M : P → extended_curve_data ℂ g n)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (M p).good_hypotheses ∧ (M p).cardinality_delta_norm_bounds = G) → (∀ q, (fun p => (M p).indicator_map q) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ (u : P → resolution_configuration_properties k d n) (θ : S) (τ : Fin n → S), (∀ i, (fun p => (u p).1.1 i) ∈ S) ∧
    (∀ i, (fun p => (u p).1.2 i) ∈ S) ∧ (∀ i, (fun p => ((u p).2 i).1) ∈ S ∧ (fun p => ((u p).2 i).2) ∈ S) ∧ ∀ p,
      (∀ v, shift_pair_condition (M p) (a p) (a' p) v ↔ v = u p) ∧ (θ.1 p ≠ 0 ↔ (u p).good_function_structure_probabilistic_independence_bounds) ∧
      ∀ i, ((u p).1.F ((u p).2 i).1).IsRoot ((u p).2 i).2 ∧ ((τ i).1 p ≠ 0 ↔ ((u p).1.F ((u p).2 i).1).Separable)

def quotient_finite_over_base : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b → IsIntegrallyClosed A →
  (∀ l : List (A →ₐ[ℂ] ℂ), Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = l.length) ∧
    ∀ β, (adjoin_element_of_sequence φ β).ncard < k → ∃ x : A →ₐ[ℂ] ℂ, φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2

def curve_injectivity_existence : Prop := ∀ (g k : ℕ) (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (x : C.ring →ₐ[ℂ] ℂ) (f : C.ring), C.good_hypotheses →
  IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k → leading_term_at_k (k + 1) f.1 →
    ∃ φ : C.ring, leading_term_at_k k φ.1 ∧ k ≤ (adjoin_element_of_sequence φ (x φ)).ncard ∧ InjOn (fun y => y f) (adjoin_element_of_sequence φ (x φ))

def conjecture_main_properties : Prop := ∀ (g k : ℕ) (C : step_function_structure_matrix_step_filtration_foundations ℂ g), C.good_hypotheses → 2 * g + 2 ≤ k →
  (∀ x x' : C.ring →ₐ[ℂ] ℂ, (∀ (j : Fin k) (y : C.ring), y.1 = C.f j → x y = x' y) → x = x') ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (Z : Set (C.ring →ₐ[ℂ] ℂ)), proper_flat_cover_structure C.ring B → Z.Finite →
    ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
      φ.1 = shift C k a → InjOn (fun x => x φ) (vanishing_hom_set C.ring B ∪ Z)

def generic_factorization_property : Prop := ∀ (g n k d : ℕ) (M : extended_curve_data ℂ g n) (a' : Fin (k + 1) → ℂ), M.good_hypotheses → 2 * g + 6 ≤ k →
  d + 1 = 2 * g + k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : resolution_configuration_properties k d n),
    MvPolynomial.eval a Q ≠ 0 → shift_pair_condition M a a' u → u.not_algebraically_independent_wrt_bound ∧ (u.sub_equiv_mapped_inductive ↔ M.eventually_proj_converges) ∧ (M.eventually_proj_converges → u.good_function_structure_probabilistic_independence_bounds)

def deformation_factorization_property : Prop := ∀ (g n k d : ℕ) (M : ℂ → extended_curve_data ℂ g n), 0 < g → 2 * g + 2 ≤ k → d + 1 = 2 * g + k → (M 0).good_hypotheses →
  ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : ℂ → resolution_configuration_properties k d n), MvPolynomial.eval a Q ≠ 0 →
    second_order_expansion (fun s => (M s).tostep_function_structure_matrix_step_filtration_foundations) a (fun s => (u s).1) → shift_pair_condition (M 0) a 0 (u 0) → resolution_configuration_properties.separation_condition_fiber_polynomial_separation u → (M 0).axiomatic_witness_structure

def wedge_base_change : Prop := ∀ (k d n : ℕ) (κ : ℂˣ) (u : resolution_configuration_properties k d n), 0 < k → ((u.loc_scale κ).sub_equiv_mapped_inductive ↔ u.sub_equiv_mapped_inductive) ∧
  ((u.loc_scale κ).good_function_structure_probabilistic_independence_bounds ↔ u.good_function_structure_probabilistic_independence_bounds) ∧ ∀ (g : ℕ) (M M' : extended_curve_data ℂ g n) Φ a a' b b', 2 * g ≤ k → M.good_hypotheses → M'.good_hypotheses →
    M.matroid_isomorphism M' κ⁻¹ Φ → (M.eventually_proj_converges ↔ M'.eventually_proj_converges) ∧ (Φ (shift M.tostep_function_structure_matrix_step_filtration_foundations k a) = (κ : ℂ) ^ k • shift M'.tostep_function_structure_matrix_step_filtration_foundations k b →
      Φ (shift M.tostep_function_structure_matrix_step_filtration_foundations (k + 1) a') = (κ : ℂ) ^ (k + 1) • shift M'.tostep_function_structure_matrix_step_filtration_foundations (k + 1) b' → shift_pair_condition M' b b' u →
        shift_pair_condition M a a' (u.loc_scale κ))

def complementary_pair : Prop := ∀ (g n k d : ℕ) (M : ℂ → extended_curve_data ℂ g n) (r : ℝ) (z w : Fin n → ℂ → ℂ), 0 < g → 0 < r →
  2 * g + 6 ≤ k → d + 1 = 2 * g + k → (∀ p, DifferentiableOn ℂ (fun s => (M s).indicator_map p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M s).cardinality_delta_norm_bounds = (M 0).cardinality_delta_norm_bounds ∧ (M s).good_hypotheses) → ¬ (M 0).axiomatic_witness_structure →
  (∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).eventually_proj_converges ∧ Function.Injective fun i => w i s) → ∃ (a : Fin k → ℂ) (u : ℂ → resolution_configuration_properties k d n),
    AnalyticAt ℂ u 0 ∧ (u 0).not_algebraically_independent_wrt_bound ∧ ¬ resolution_configuration_properties.separation_condition_fiber_polynomial_separation u ∧ ((u 0).sub_equiv_mapped_inductive ↔ (M 0).eventually_proj_converges) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      shift_pair_condition (M s) a 0 (u s) ∧ (u s).good_function_structure_probabilistic_independence_bounds ∧ ∀ i j, i ≠ j →
        (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1)

def duality_integral_closure_equivalence : Prop := ∀ (g n k d N : ℕ) (e : ℤ) (M M' : ℂ → extended_curve_data ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
  (y : ℂ → resolution_configuration_properties k d n), 0 < g → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → full_reduction_structure_axioms M N e M' → ¬ (M' 0).axiomatic_witness_structure →
  (∀ i, MeromorphicAt (fun s => ((y s).2 i).1) 0 ∧ MeromorphicAt (fun s => ((y s).2 i).2) 0) →
  (∀ s, (M s).good_hypotheses ∧ shift_pair_condition (M s) a a' (y s) ∧ (y s).good_function_structure_probabilistic_independence_bounds ∧ Function.Injective fun i => ((y s).2 i).2) →
    ∃ u, resolution_configuration_properties.full_reduction_structure_axioms y N (-e) u ∧ ((u 0).sub_equiv_mapped_inductive ↔ (M' 0).eventually_proj_converges)

def arithmetic_transfer_property : Prop := ∀ (g n k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : extended_curve_data R g n), M.good_hypotheses → M.smooth_homogeneous → Function.Injective M.val → 2 * g + 6 ≤ k → d + 1 = 2 * g + k →
  ∃ (a : Fin k → ℤ) (a' : Fin (k + 1) → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ) (u : resolution_configuration_properties k d n), ρ h ≠ 0 →
    shift_pair_condition (M.map ρ) (fun j => a j) (fun j => a' j) u → u.good_function_structure_probabilistic_independence_bounds ∧ Function.Injective fun i => (u.2 i).2

structure core_hypotheses_bundle : Prop where
  lattice_reduction_axioms : discriminant_fiber_algebra.conjecture_bundle_reduced_basis_valuation
  subalgebra_genus_properties_2 : discriminant_fiber_algebra.subalgebra_genus_properties
  disc_and_sep : discriminant_fiber_algebra.discriminant_and_separability
  monic_discriminant : discriminant_fiber_algebra.monic_discriminant_and_inclusion
  disc_universal_over_ring : discriminant_fiber_algebra.discriminant_universal_over_ring
  uniform_discriminant : discriminant_fiber_algebra.uniform_discriminant_family
  graded_unit_scaling_alg_hom : discriminant_fiber_algebra.laurent_series_twist
  conn_near_roots : discriminant_fiber_algebra.special_element_transfer
  conclusion_f_2 : discriminant_fiber_algebra.integrally_closed_characterization
  avoid : discriminant_fiber_algebra.basis_element_not_in_span
  conclusion_g_2 : discriminant_fiber_algebra.existence_large_cardinality_element
  derivation_existence_weierstrass : discriminant_fiber_algebra.normal_form_local
  integrally_closed_curve : integral_covering_and_lifting.integrally_closed_curve_properties
  points : embedding_structure_sieve_bilinear_intersection_axioms

def implies_fiberwise_factorization : Prop := core_hypotheses_bundle → separability_polynomial_characterization_analytic_shift_and_subalgebra_2 → fiberwise_factorization_existence

def implies_rank_and_injectivity : Prop := core_hypotheses_bundle → quotient_finite_over_base → curve_injectivity_existence

def conclusion_h : Prop := core_hypotheses_bundle → conjecture_main_properties

def implies_generic_factorization : Prop := core_hypotheses_bundle → fiberwise_factorization_existence → curve_injectivity_existence → conjecture_main_properties → generic_factorization_property

def implies_deformation_factorization : Prop := core_hypotheses_bundle → conjecture_main_properties → deformation_factorization_property

def xi_implies_property : Prop := core_hypotheses_bundle → wedge_base_change

def central_prop : Prop := core_hypotheses_bundle → fiberwise_factorization_existence → conjecture_main_properties → generic_factorization_property → deformation_factorization_property → complementary_pair

def aux_prop_duality_transfer : Prop := core_hypotheses_bundle → fiberwise_factorization_existence → wedge_base_change → complementary_pair → duality_integral_closure_equivalence

def aux_prop : Prop := core_hypotheses_bundle → separability_polynomial_characterization_analytic_shift_and_subalgebra_2 → fiberwise_factorization_existence → conjecture_main_properties → generic_factorization_property → arithmetic_transfer_property

def aux_prop_2 : Prop := entropy_admissibility → admissible_axioms → core_hypotheses_bundle → fiberwise_factorization_existence → duality_integral_closure_equivalence → arithmetic_transfer_property → main_resolution_theorem_statement → main_conjecture

structure valuation_subring_axioms : Prop where
  sep_poly_char : separability_polynomial_characterization_analytic_shift_and_subalgebra_2
  finrank_quotient_I_eq_a : quotient_finite_over_base
  implies_fiberwise_factorization_2 : implies_fiberwise_factorization
  implies_rank_inj : implies_rank_and_injectivity
  separating_polynomial_def : conclusion_h
  implies_generic_factorization_2 : implies_generic_factorization
  implies_deform_factor : implies_deformation_factorization
  transport : xi_implies_property
  central : central_prop
  discriminant_fiber_aux : aux_prop_duality_transfer
  aux_prop_3 : aux_prop
  bogomolov_main_from_period : aux_prop_2

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (l : entropy_admissibility) (a : admissible_axioms) (e : core_hypotheses_bundle) (t : main_resolution_theorem_statement) :
    main_conjecture := by
  have implies_fiberwise_factorization_2 := s.implies_fiberwise_factorization_2 e s.sep_poly_char
  have implies_rank_inj := s.implies_rank_inj e s.finrank_quotient_I_eq_a
  have separating_polynomial_def := s.separating_polynomial_def e
  have implies_generic_factorization_2 := s.implies_generic_factorization_2 e implies_fiberwise_factorization_2 implies_rank_inj separating_polynomial_def
  have implies_deform_factor := s.implies_deform_factor e separating_polynomial_def
  have transport := s.transport e
  have central := s.central e implies_fiberwise_factorization_2 separating_polynomial_def implies_generic_factorization_2 implies_deform_factor
  have discriminant_fiber_aux := s.discriminant_fiber_aux e implies_fiberwise_factorization_2 transport central
  have aux_prop_3 := s.aux_prop_3 e s.sep_poly_char implies_fiberwise_factorization_2 separating_polynomial_def implies_generic_factorization_2
  have bogomolov_main_from_period := s.bogomolov_main_from_period l a e implies_fiberwise_factorization_2 discriminant_fiber_aux aux_prop_3 t
  exact bogomolov_main_from_period

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
