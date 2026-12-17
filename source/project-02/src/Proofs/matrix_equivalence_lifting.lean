import Proofs.multiplicative_seq_eval
import Proofs.bounded_poly_representation
import Proofs.integral_covering_lifting

noncomputable section

open MvPolynomial NumberField IsLocalRing bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
open Cone integral_covering_and_lifting

abbrev extended_curve_data.degree_preservation_with_transcendental {R : Type} [CommRing R] {g n : ℕ} (M : extended_curve_data R g n) : Prop := M.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1

def number_field_data_structure_number_field_p_adic_transfer_2 : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g a : ℕ) (D : step_function_structure_matrix_step_filtration_foundations O g) (p : ℕ → K) (y : O⸨X⸩), D.good_hypotheses → is_cone_point (D.map (algebraMap O K)) p →
  0 < a → y ∈ D.ring → leading_term_at_k a y → gen_element_of_index_schanuel_main_existence p (y.map (algebraMap O K)) ∈ (algebraMap O K).range →
    ∃ p₀, is_cone_point D p₀ ∧ algebraMap O K ∘ p₀ = p

def diophantine_height_bounds : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g) (p : ℕ → R), 0 < g → C.good_hypotheses →
  (is_cone_point C p ↔ p 0 = 1 ∧ (∀ j ∈ C.cardinality_delta_norm_bounds, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = gen_element_of_index_schanuel_main_existence p (C.f a * C.f b)) ∧
  ∀ (C₀ : step_function_structure_matrix_step_filtration_foundations R g) μ Φ p', C₀.good_hypotheses → C₀.matroid_isomorphism C μ Φ → (∀ j ∈ C.cardinality_delta_norm_bounds, p j = 0 ∧ p' j = 0) →
    (∀ l ≤ 4 * g + 1, gen_element_of_index_schanuel_main_existence p (Φ (C₀.f l)) = gen_element_of_index_schanuel_main_existence p' (Φ (C₀.f l))) → ∀ j ≤ 4 * g + 1, p j = p' j

def matrix_completeness_property : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (M : extended_curve_data R g n), 0 < g → M.good_hypotheses → M.matroid_isomorphism M 1 AlgEquiv.refl ∧
  (∀ μ : Rˣ, ∃ M' Φ, M'.good_hypotheses ∧ M.scale_constraints μ M' ∧ M.matroid_isomorphism M' μ Φ ∧ ∀ S, M.period_matrix_structure S → M'.period_matrix_structure S) ∧
  (∀ μ M' M'', M.scale_constraints μ M' → M.scale_constraints μ M'' → M' = M'') ∧
  (∀ D μ Φ, D.good_hypotheses → M.matroid_isomorphism D μ Φ → D.matroid_isomorphism M μ⁻¹ Φ.symm ∧ (M.degree_preservation_with_transcendental → D.degree_preservation_with_transcendental) ∧ (M.axiomatic_witness_structure → D.axiomatic_witness_structure) ∧
    ∀ D' ν Ψ, D'.good_hypotheses → D.matroid_isomorphism D' ν Ψ → M.matroid_isomorphism D' (μ * ν) (Φ.trans Ψ)) ∧
  (∀ μ M' D D' S b, M.scale_constraints μ M' → D.scale_constraints μ D' → M.valid_transition S b D → ∃ b', M'.valid_transition S b' D') ∧
  (IsUnit (small g : R) → ∀ S b C', M.tostep_function_structure_matrix_step_filtration_foundations.valid_transition S b C' → ∃! p, M.valid_transition S b ⟨C', p⟩) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (M.map ρ).good_hypotheses ∧ (∀ S b D, M.valid_transition S b D → (M.map ρ).valid_transition S (ρ ∘ b) (D.map ρ)) ∧
    ∀ D μ Φ, D.good_hypotheses → M.matroid_isomorphism D μ Φ → ∃ Φ', (M.map ρ).matroid_isomorphism (D.map ρ) (Units.map (ρ : R →* R') μ) Φ'

def discrete_valuation_ring_lifting : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] (g n : ℕ) (M : extended_curve_data K g n) (M' : ι → extended_curve_data K g n) (D : extended_curve_data O g n) (μ : Kˣ)
  (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g → IsUnit (small g : O) → M.good_hypotheses → M.parametrizes_all M' → D.good_hypotheses →
  M.matroid_isomorphism (D.map (algebraMap O K)) μ Φ → ∃ (a : ι) (D' : extended_curve_data O g n) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.good_hypotheses ∧
    (M' a).scale_constraints μ (D'.map (algebraMap O K)) ∧ D.matroid_isomorphism D' 1 Ψ

def bounded_degree_witness_property : Prop := inductive_predicate_scheme_integral_covering_and_lifting fun g {N} S co => ∃ E : Fin (tower_exponential_bound_integral_covering_and_lifting g) → MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ,
  (∀ i, bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (C : step_function_structure_matrix_step_filtration_foundations L g) (v : Fin (4 * g + 2) → L),
    C.period_matrix_structure S → ((∀ i, aeval (Sum.elim (C.pad_with_one co) v) (E i) = 0) ↔ ∃ p, is_cone_point C p ∧ ∀ j, p j.1 = v j)

def transcendence_height_bounds : Prop := inductive_predicate_scheme_integral_covering_and_lifting fun g {N} S co => ∃ (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin N ⊕ Fin (2 * g)) ℤ),
  small g ^ e ≤ 2 ^ tower_exponential_bound_integral_covering_and_lifting g ∧ (∀ l j, bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) (T l j)) ∧ ∀ (L R : Type) [Field L] [CharZero L] [CommRing R]
    (ρ : L →+* R) (C : step_function_structure_matrix_step_filtration_foundations L g) (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), C.period_matrix_structure S → graded_automorphism 1 Φ →
    Φ ((C.map ρ).snd_via_image b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ l ≤ 4 * g + 1, ∀ j,
      aeval (Sum.elim (ρ ∘ C.pad_with_one co) b) (T l j) = small g ^ e * (Φ ((C.map ρ).f l)).coeff (-(j : ℤ))

def iterated_exponential_bound_resolution_approximation_system (g n : ℕ) : ℕ := ex^[3] (tower_exponential_bound_integral_covering_and_lifting (g + n))

def uniform_polynomial_property_scheme (P : ∀ (g n : ℕ) {N : ℕ}, Finset ℕ → (Fin N → index_type_resolution_approximation_system n) → Prop) : Prop :=
  ∀ (g n N : ℕ) (S : Finset ℕ) (co : Fin N → index_type_resolution_approximation_system n), 0 < g → schwarz_condition g S → Function.Injective co →
    Set.range co = full_index_range g n → P g n S co

def existence_of_defining_polynomials : Prop := uniform_polynomial_property_scheme fun g n {N} S co => ∃ E : Fin (iterated_exponential_bound_resolution_approximation_system g n) → MvPolynomial (Fin N) ℤ,
  (∀ i, bounded_height_number_field_structure (iterated_exponential_bound_resolution_approximation_system g n) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ M : extended_curve_data L g n, M.period_matrix_structure S ∧ M.indicator_map ∘ co = x

def existence_of_integral_defining_polynomials : Prop := uniform_polynomial_property_scheme fun g n {N} S co => ∃ δ : Fin (iterated_exponential_bound_resolution_approximation_system g n) → MvPolynomial (Fin N) ℤ,
  (∀ l, bounded_height_number_field_structure (iterated_exponential_bound_resolution_approximation_system g n) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : extended_curve_data R g n), IsUnit (small g : R) → D.good_hypotheses →
    D.sub_equiv_mapped_inductive → D.cardinality_delta_norm_bounds = S → D.discriminant_divisibility_discriminant_fiber_algebra fun l => aeval (D.indicator_map ∘ co) (δ l)

def uniform_extension_with_uniqueness : Prop := uniform_polynomial_property_scheme fun g n {N} S₀ co => ∀ S, schwarz_condition g S →
  ∃ P : Fin (iterated_exponential_bound_resolution_approximation_system g n) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, bounded_height_number_field_structure (iterated_exponential_bound_resolution_approximation_system g n) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : extended_curve_data L g n), M.period_matrix_structure S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (M.map ρ).valid_transition S b D ∧ D.indicator_map ∘ co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.indicator_map ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.indicator_map ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

def pairing_pattern_structure : Prop := ∀ g n S₀ Q co cell, 0 < g → system_compatibility g n S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ M : extended_curve_data L g n, M.period_matrix_structure S₀ → (Q.is_cone_point (M.indicator_map ∘ co) ↔ M.degree_preservation_with_transcendental) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, M.indicator_map (co p) ∈ S) →
      ∃ M₀ : extended_curve_data S g n, M₀.period_matrix_structure S₀ ∧ M₀.map S.subtype = M) ∧
    (Q.bounded_orbit_point (M.indicator_map ∘ co) → ∃ (r : ℕ) (M' : Fin r → extended_curve_data L g n), M.parametrizes_all M')) ∧
  (∀ M M' : extended_curve_data L g n, M.good_hypotheses → M'.good_hypotheses → M.sub_equiv_mapped_inductive → M'.sub_equiv_mapped_inductive → M.cardinality_delta_norm_bounds = M'.cardinality_delta_norm_bounds →
    M.indicator_map ∘ co = M'.indicator_map ∘ co → M = M') ∧
  ∀ (O : ValuationSubring L) (D : extended_curve_data L g n) S, IsUnit (small g : O) → D.good_hypotheses → D.sub_equiv_mapped_inductive → D.cardinality_delta_norm_bounds = cell S →
    (∀ p, D.indicator_map (co p) ∈ O) → ∃ D₀ : extended_curve_data O g n, D₀.good_hypotheses ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (aeval (D.indicator_map ∘ co) (Q.δ S l)) = 1) ↔ D₀.degree_preservation_with_transcendental)

def system_conjunction_implies_box_twist_len : Prop := holds_for_all_encodings System.entropy_admissibility

def good_at_finite_place {F : Type} [Field F] [NumberField F] {g n : ℕ} (M : extended_curve_data F g n) (w : FinitePlace F) : Prop :=
  ∃ (O : Subring F) (D : extended_curve_data O g n) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.good_hypotheses ∧ D.degree_preservation_with_transcendental ∧
    M.matroid_isomorphism (D.map O.subtype) μ Ψ

def good_outside_finite_set_resolution_approximation_system : Prop := ∀ g n S₀ Q co cell, 0 < g → system_compatibility g n S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (M : extended_curve_data F g n) (S : Set (FinitePlace F)), M.period_matrix_structure S₀ → (∀ w ∉ S, good_at_finite_place M w) → Q.cover_condition (M.indicator_map ∘ co) S

def existence_with_height_bound_resolution_approximation_system : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F),
  0 < g → smooth_subalgebra_with_pole_count g A → Function.Injective χ → ∃ M : extended_curve_data F g n, M.period_matrix_structure M.cardinality_delta_norm_bounds ∧ M.degree_preservation_with_transcendental ∧
    (∀ w : FinitePlace F, good_reduction_property g χ w.1 → good_at_finite_place M w) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (D : extended_curve_data E g n) Ψ (μ : E) (v : AbsoluteValue E ℝ), D.good_hypotheses →
      (M.map (algebraMap F E)).matroid_isomorphism D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, approximation_property_height_bound_conjectures_3 g χ v ι μ

structure core_hypotheses_bundle : Prop where
  f_is_additive : entropy_admissibility
  curve_decomposition_on_zero_set : admissible_axioms
  tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture
  cells : coefficient_bundle.pair_with_step_bound
  derivation_existence_weierstrass : normal_form_local
  norm : main_representation_property
  build_step_result : seminorm_closure_properties
  def_X : universal_object_existence_with_universality
  root : automorphism_norm_transfer
  point : curve_defining_equations_existence
  discr : curve_defining_polynomials_nonvanishing
  form : curve_extension_with_unique_solutions
  maximal : discriminant_isomorphism_transfer
  scale : integral_covering_and_lifting.coherent_pair_property
  quotient_formally_unramified_five_adic_dvr_construction : derivation_integral_closure
  bounded : chart_valuation_bound_transfer

def reduced_arithmetic_data : Prop := embedding_structure_sieve_bilinear_intersection_axioms ∧ matrix_completeness_property ∧ integral_schmidt_main ∧ pairing_pattern_structure ∧ existence_of_encoding_system ∧ system_conjunction_implies_box_twist_len ∧ epsilon_bound_propagation ∧
  system_property_transfer_prop ∧ main_implication_chain_resolution_approximation_system ∧ zero_shift_bound

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
