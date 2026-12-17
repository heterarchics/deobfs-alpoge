import Proofs.computable_height_bound_7
import Proofs.hilbert_irreducibility_valuation
import Proofs.effective_nullstellensatz_induction
import Proofs.valuation_subalgebra_property

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B ideal_saturation_main_theorems.C ideal_saturation_main_theorems.K.field_data

namespace ideal_saturation_main_theorems.L

def specialization_height_bound_specialization_height_bounds : Prop := prime_ideal_containment_set fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → exponential_map_posdef N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p ≤ σ → 1 ≤ B → existence_good_point_of_degree_n n d G →
  nonvanishing_wronskian_condition n k (span_2 φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) →
    bounded_degree_extension_effective_nullstellensatz_framework n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * B) (saturation_2 (gen G))

def specialization_discriminant_bound_specialization_height_bounds : Prop := prime_ideal_containment_set fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → exponential_map_posdef N K),
  N + d + s ≤ σ → 0 < M → entropy_axioms_full n d 0 0 (saturation_2 (gen G)) → existence_good_point_of_degree_n n d G → (exists_nonvanishing_homogeneous M fun O => exists_lift_with_bounded_coeff (N - (n + 1)) O G) →
    bounded_degree_extension_effective_nullstellensatz_framework n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (saturation_2 (gen G))

def universal_quantifier_over_spectrum (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := prime_ideal_containment_set fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d ≤ σ → Q c N n d K S

def ideal_height_one_spectrum_bound : Prop := universal_quantifier_over_spectrum fun c N n d K _ _ S => ∀ I : Ideal (exponential_map_posdef N K), bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
  bounded_degree_extension_effective_nullstellensatz_framework n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * derivation_frame_existence.computable_ideal_enumeration.computable_cond S) I

def finite_set_of_ideals_over_algebraic_closure : Prop := universal_quantifier_over_spectrum fun c N n d K _ _ S => ∃ T : Finset (Ideal (exponential_map_posdef N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * derivation_frame_existence.computable_ideal_enumeration.computable_cond S) ∧ ∀ I, bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
    ∃ J ∈ T, bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S J ∧ bounded_degree_ideal_equigenericity.equigeneric_ideals (AlgebraicClosure K) I J

def automorphism_cardinality_bound : Prop := universal_quantifier_over_spectrum fun c N n d K _ _ S => ∀ (I : Ideal (exponential_map_posdef N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
  bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def discriminant_galois_extension_bound : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (M : ℕ),
  0 < M → (∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, galois_ramification_condition O σ → σ = 1) →
    (discr L).natAbs ≤ (discr K).natAbs ^ finrank K L * (finrank K L * M) ^ finrank ℚ L

def finite_intermediate_fields_bound_specialization_height_bounds : Prop := prime_ideal_containment_set fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), 0 < M → ∃ T : Finset (IntermediateField K Ω),
    (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ (2 * finrank ℚ K) ^ c ∧
      ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, definable_by_approx_fixed {(M : K)⁻¹} y) → L ∈ T

def finite_set_of_ideals_over_base_field : Prop := universal_quantifier_over_spectrum fun c N n d K _ _ S => ∃ T : Finset (Ideal (exponential_map_posdef N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * derivation_frame_existence.computable_ideal_enumeration.computable_cond S) ∧ ∀ I, bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
    ∃ J ∈ T, bounded_degree_ideal_equigenericity.equigeneric_ideals K I J

structure specialization_implication_chain_structure : Prop where
  spec_height_bound_fn : structure_gauge_data → specialization_height_bound_specialization_height_bounds
  h_chain : structure_gauge_data → inductive_step_statement_effective_nullstellensatz_framework → prime_generation_criterion → primitive_recursive_height_discriminant → specialization_height_bound_specialization_height_bounds → ideal_generation_and_covering → representable_via polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds → specialization_discriminant_bound_specialization_height_bounds
  ideal_height_spectrum_bound : structure_gauge_data → specialization_discriminant_bound_specialization_height_bounds → ideal_transformation_bound → ideal_height_one_spectrum_bound
  finite_ideals : structure_gauge_data → ideal_height_one_spectrum_bound → finite_set_of_ideals_over_algebraic_closure
  gauge_to_cardinality : structure_gauge_data → automorphism_cardinality_bound
  galois_bound : structure_gauge_data → discriminant_galois_extension_bound
  spec_implication_chain : structure_gauge_data → discriminant_galois_extension_bound → finite_intermediate_fields_bound_specialization_height_bounds
  countP : structure_gauge_data → finite_set_of_ideals_over_algebraic_closure → automorphism_cardinality_bound → finite_intermediate_fields_bound_specialization_height_bounds → intermediate_field_family_bound → finite_set_of_ideals_over_base_field
  holds : structure_gauge_data → ideal_height_one_spectrum_bound → finite_set_of_ideals_over_base_field → F.poly_ring_map_commutes → G.valuation_ring_inclusion_valuation_subalgebra_implications → G.valuation_ring_inclusion_dim2 → G.ideal_property_implication → G.finite_ideal_selection → computable_height_bound.effective_bounded_finiteness

theorem main_implication_theorem (o : structure_gauge_data) (f : structure_extended_data) (c : structure_full_framework) (q : specialization_implication_chain_structure) (pointwise_eq_of_set_family : E.computable_fin_encoding) (fb : transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer) (fin_measurable : K.finite_set_valuation_frame_property)
    (fourier_coefficient : height_bound_adjoin_top) (ch : primitive_recursive_height_discriminant) : F.poly_ring_map_commutes → G.valuation_ring_inclusion_valuation_subalgebra_implications → G.valuation_ring_inclusion_dim2 → G.ideal_property_implication → G.finite_ideal_selection → computable_height_bound.effective_bounded_finiteness :=
  have ga := c.gauge o
  have sz := q.ideal_height_spectrum_bound o (q.h_chain o (c.inductive_step_framework o ga (c.counting_function_def o)) (c.prime_gen_criterion o) ch (q.spec_height_bound_fn o) (c.ideal_generation o)
    (pointwise_eq_of_set_family _ (predicate_pullback_morphism f (c.galois_descent_prop f) (c.prop_taylor_approximation_2 f)) (all o fb (c.galois_descent o ga) (c.prime_gen_criterion o) fin_measurable fourier_coefficient (c.gauge_implies o) (c.ideal_generation o))))
    (c.gauge_to_transformation_bound o)
  q.holds o sz (q.countP o (q.finite_ideals o sz) (q.gauge_to_cardinality o) (q.spec_implication_chain o (q.galois_bound o)) (c.gauge_data_bound o))

end ideal_saturation_main_theorems.L
