import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

noncomputable def neg_val_definition (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    divisor_data k F :=
  divisor_data.witt_vector_curry fun P : valuation_subring_data_reduced_basis_valuation k F => max 0 (-(P.to_fin_conversion x))

noncomputable def finite_support_valuations_span (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (valuation_subring_data_reduced_basis_valuation k F → F) :=
  Submodule.span k {α | {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 (α P)}.Finite}

noncomputable def bounded_by_divisor_span {k F : Type} [Field k] [Field F] [Algebra k F] (E : divisor_data k F) :
    Submodule k (valuation_subring_data_reduced_basis_valuation k F → F) :=
  Submodule.span k {α | ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(E P)) (α P)}

noncomputable def const_map_witt_vector_valuation_filtration_2 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (valuation_subring_data_reduced_basis_valuation k F → F) :=
  LinearMap.range (LinearMap.pi fun _ : valuation_subring_data_reduced_basis_valuation k F => (LinearMap.id : F →ₗ[k] F))

abbrev principal_divisor_class_type (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : divisor_data k F) : Type :=
  ↥(finite_support_valuations_span k F) ⧸ Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F)

noncomputable def principal_divisor_class_rank (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : divisor_data k F) : ℕ :=
  Module.finrank k (principal_divisor_class_type k E)

def eventually_finite_rank_endomorphism {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : Prop :=
  ∃ n : ℕ, FiniteDimensional k (LinearMap.range (φ ^ n))

noncomputable def stable_trace {k V : Type} [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V) : k :=
  if h : eventually_finite_rank_endomorphism φ then
    LinearMap.trace k _ (φ.restrict (p := LinearMap.range (φ ^ Nat.find h))
      (q := LinearMap.range (φ ^ Nat.find h)) (fun x hx => by
        obtain ⟨y, rfl⟩ := hx
        exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩))
  else 0

noncomputable def stable_trace_commutator {k V : Type} [Field k] [AddCommGroup V] [Module k V] (π f g : V →ₗ[k] V) : k :=
  stable_trace (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f)

def transcendental_finite_adjoin : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) →
    Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

def discrete_valuation_rings : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F),
  IsDiscreteValuationRing P.R

def nonconstant_has_positive_valuation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ P : valuation_subring_data_reduced_basis_valuation k F, 0 < P.to_fin_conversion x

def independent_valuations : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P Q : valuation_subring_data_reduced_basis_valuation k F),
  P ≠ Q → ∃ z : F, z ≠ 0 ∧ 0 < P.to_fin_conversion z ∧ Q.to_fin_conversion z ≤ 0

def strongly_independent_valuations : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (P : valuation_subring_data_reduced_basis_valuation k F), P ∈ S →
    ∃ u : F, u ≠ 0 ∧ 0 < P.to_fin_conversion u ∧ ∀ Q ∈ S, Q ≠ P → Q.to_fin_conversion u < 0

def valuation_sum_bounded_by_degree : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (x : F)
  (S : Finset (valuation_subring_data_reduced_basis_valuation k F)), (∀ c : k, x ≠ algebraMap k F c) →
    ∑ P ∈ S, max 0 (P.to_fin_conversion x) ≤ (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def divisor_rank_inequality : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (A B : divisor_data k F), A ≤ B →
    (Module.finrank k (bounded_element_submodule k B) : ℤ) ≤ Module.finrank k (bounded_element_submodule k A) + (B - A).degree_2

def linear_growth_of_divisor_rank : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (x : F),
  (∀ c : k, x ≠ algebraMap k F c) → ∃ c : ℤ, ∀ r : ℕ,
    (r : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F - c ≤
      Module.finrank k (bounded_element_submodule k ((r : ℤ) • neg_val_definition k x))

def bounded_finrank_below : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F],
  ∃ γ : ℤ, ∀ E : divisor_data k F, E.degree_2 + 1 - γ ≤ Module.finrank k (bounded_element_submodule k E)

def valuation_degree_subtraction_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (A B : divisor_data k F), A ≤ B → FiniteDimensional k (principal_divisor_class_type k A) →
    FiniteDimensional k (principal_divisor_class_type k B) ∧ (principal_divisor_class_rank k A : ℤ) - principal_divisor_class_rank k B =
      (B - A).degree_2 - ((Module.finrank k (bounded_element_submodule k B) : ℤ) - Module.finrank k (bounded_element_submodule k A))

def uniform_finrank_degree_relation : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F],
  ∃ γ : ℤ, ∀ E : divisor_data k F, FiniteDimensional k (principal_divisor_class_type k E) ∧
    (Module.finrank k (bounded_element_submodule k E) : ℤ) - principal_divisor_class_rank k E = E.degree_2 + 1 - γ

def linear_map_extension_via_frame : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (lam mu : (valuation_subring_data_reduced_basis_valuation k F → F) →ₗ[k] k) (E E' : divisor_data k F),
    (∀ α ∈ bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F, lam α = 0) → (∀ α ∈ bounded_by_divisor_span E' ⊔ const_map_witt_vector_valuation_filtration_2 k F, mu α = 0) →
    (∃ α ∈ finite_support_valuations_span k F, lam α ≠ 0) → ∃ f : F, ∀ α ∈ finite_support_valuations_span k F, mu α = lam (fun P => f * α P)

def frame_linear_form_existence : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (Φ : Frame k F),
  ∃ lam : (valuation_subring_data_reduced_basis_valuation k F → F) →ₗ[k] k,
    (∀ α ∈ finite_support_valuations_span k F, ∀ S : Finset (valuation_subring_data_reduced_basis_valuation k F), (∀ P ∉ S, P.upper_tail_sup (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.residue_map_abbrev P (α P)) ∧ ∀ α ∈ const_map_witt_vector_valuation_filtration_2 k F, lam α = 0

def frame_degree_complement_identity : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (E : divisor_data k F), principal_divisor_class_rank k E = Module.finrank k (bounded_element_submodule k (Φ.K - E))

def frame_finrank_equality : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F), Module.finrank k (kaehler_submodule k F) = Module.finrank k (bounded_element_submodule k Φ.K)

def frame_support_finiteness : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (Φ : Frame k F),
  (Function.support fun P : valuation_subring_data_reduced_basis_valuation k F => -(P.to_fin_conversion (Φ.D P.frame_K_of_other_place))).Finite

def derivation_compatibility_bound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (P : valuation_subring_data_reduced_basis_valuation k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ∃ c : ℤ, ∀ f : F, P.upper_tail_sup 0 f → P.upper_tail_sup (-c) (a f)

def alg_closed_char_zero_rational_function_condition : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], alg_closed_char_zero_with_transcendental_ext k (RatFunc k)

def invariant_submodule_trace_decomposition : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (φ : V →ₗ[k] V)
  (W : Submodule k V) (n : ℕ) (h : ∀ v ∈ W, φ v ∈ W), FiniteDimensional k W →
    (∀ v, (φ ^ n) v ∈ W) → eventually_finite_rank_endomorphism φ ∧ stable_trace φ = LinearMap.trace k W (φ.restrict h)

def commutator_trace_vanishing : Prop := ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
  (A B : Submodule k V) (π f g : V →ₗ[k] V), (∀ v, π v ∈ A) → (∀ v ∈ A, π v = v) →
    FiniteDimensional k ↥(A ⊓ B) → FiniteDimensional k (V ⧸ (A ⊔ B)) →
    (∀ v ∈ B, f v ∈ B) → (∀ v ∈ B, g v ∈ B) → f ∘ₗ g = g ∘ₗ f →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, f a ∈ A ⊔ W) →
    (∃ W : Submodule k V, FiniteDimensional k W ∧ ∀ a ∈ A, g a ∈ A ⊔ W) →
    eventually_finite_rank_endomorphism (π ∘ₗ f ∘ₗ π ∘ₗ g - π ∘ₗ g ∘ₗ π ∘ₗ f) ∧ stable_trace_commutator π f g = 0

def frame_multiplication_commutator_formula : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
  (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (f g : F) (π : F →ₗ[k] F), (∀ v, π v ∈ P.R) → (∀ v ∈ P.R, π v = v) →
    eventually_finite_rank_endomorphism (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) ∧
    stable_trace_commutator π (LinearMap.mulLeft k f) (LinearMap.mulLeft k g) = Φ.residue_map_abbrev P (f * Φ.D g)

def transcendental_finite_adjoin_alias : Prop := transcendental_finite_adjoin

def unique_derivation_extension_char_zero_alias : Prop := unique_derivation_extension_char_zero

def derivation_extension_transcendental_alias : Prop := derivation_extension_transcendental_reduced_basis_valuation

def alg_closed_char_zero_rational_function_condition_alias : Prop := alg_closed_char_zero_rational_function_condition

def transcendental_finite_adjoin_implies_dvr_alias : Prop := transcendental_finite_adjoin → discrete_valuation_rings

def dvr_implies_valuation_properties_alias : Prop := discrete_valuation_rings → valuation_multiplicative_reduced_basis_valuation ∧ valuation_additive_reduced_basis_valuation ∧ valuation_trivial_on_base_reduced_basis_valuation ∧ valuation_ring_characterization_reduced_basis_valuation ∧ valuation_surjective_reduced_basis_valuation

def seven_hypotheses_to_valuation_residue_approximation : Prop := discrete_valuation_rings → transcendental_finite_adjoin → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation

def four_hypotheses_to_nonconstant_positive_valuation : Prop := discrete_valuation_rings → transcendental_finite_adjoin → valuation_multiplicative_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → nonconstant_has_positive_valuation

def five_hypotheses_to_infinitely_many_valuations : Prop := nonconstant_has_positive_valuation → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → infinitely_many_valuations

def three_hypotheses_to_independent_valuations : Prop := discrete_valuation_rings → valuation_multiplicative_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → independent_valuations

def five_hypotheses_to_strongly_independent_valuations : Prop := independent_valuations → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → strongly_independent_valuations

def six_hypotheses_to_weak_approximation_existence : Prop := strongly_independent_valuations → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → weak_approximation_existence

def eight_hypotheses_to_valuation_sum_bounded_by_degree : Prop := weak_approximation_existence → transcendental_finite_adjoin → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → valuation_residue_approximation →
  valuation_sum_bounded_by_degree

def three_hypotheses_to_valuation_finite_support : Prop := valuation_sum_bounded_by_degree → valuation_multiplicative_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_finite_support

def five_hypotheses_imply_valuation_ring_characterization : Prop := nonconstant_has_positive_valuation → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_ring_implies_base

def three_hypotheses_imply_valuation_ring_membership : Prop := valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_membership_char

def eight_hypotheses_imply_finite_dimensional_and_rank_inequality : Prop := valuation_ring_membership_char → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → valuation_residue_approximation → valuation_ring_implies_base →
  valuation_ring_finite_dimensional ∧ divisor_rank_inequality

def eleven_hypotheses_imply_weak_approximation : Prop := transcendental_finite_adjoin → valuation_ring_membership_char → valuation_ring_finite_dimensional → divisor_rank_inequality → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_finite_support →
  weak_approximation_existence → linear_growth_of_divisor_rank

def eight_hypotheses_imply_valuation_degree_formula : Prop := linear_growth_of_divisor_rank → valuation_sum_bounded_by_degree → valuation_ring_finite_dimensional → divisor_rank_inequality → transcendental_finite_adjoin → valuation_finite_support → valuation_multiplicative_reduced_basis_valuation → valuation_degree_formula_reduced_basis_valuation

def prop_implication_chain_1 : Prop := valuation_degree_formula_reduced_basis_valuation → valuation_finite_support → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_separation

def prop_implication_chain_2 : Prop := linear_growth_of_divisor_rank → valuation_degree_formula_reduced_basis_valuation → valuation_separation → valuation_ring_finite_dimensional → divisor_rank_inequality → valuation_ring_membership_char → valuation_finite_support → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation →
  valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → weak_approximation_existence → bounded_finrank_below

def prop_implication_chain_3 : Prop := weak_approximation_existence → valuation_ring_finite_dimensional → divisor_rank_inequality → valuation_ring_membership_char → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation →
  valuation_surjective_reduced_basis_valuation → valuation_residue_approximation → valuation_degree_subtraction_formula

def implication_chain_thirteen_props : Prop := valuation_degree_subtraction_formula → bounded_finrank_below → valuation_ring_finite_dimensional → divisor_rank_inequality → valuation_separation → valuation_ring_membership_char → weak_approximation_existence → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation →
  valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation → valuation_surjective_reduced_basis_valuation → uniform_finrank_degree_relation

def implication_chain_ten_props : Prop := uniform_finrank_degree_relation → valuation_ring_finite_dimensional → divisor_rank_inequality → valuation_ring_membership_char → valuation_separation → valuation_finite_support → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation →
  valuation_ring_characterization_reduced_basis_valuation → linear_map_extension_via_frame

def implication_conjunction_two_props : Prop := valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation → valuation_surjective_reduced_basis_valuation → coefficient_nonvanishing_at_order ∧ partial_sum_coefficient_recovery

def implication_chain_eight_props : Prop := coefficient_nonvanishing_at_order → partial_sum_coefficient_recovery → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation → uniformizer_embedding_laurent

def implication_chain_seven_props : Prop := discrete_valuation_rings → independent_valuations → nonconstant_has_positive_valuation → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → transcendental_finite_adjoin → integral_closure_membership_via_valuations_reduced_basis_valuation

def implication_chain_four_props : Prop := transcendental_finite_adjoin → unique_derivation_extension_char_zero → derivation_extension_transcendental_reduced_basis_valuation → exists_derivation_unit_value

def implication_chain_three_props_reduced_basis_valuation : Prop := transcendental_finite_adjoin → unique_derivation_extension_char_zero → derivation_scaling_by_unit_value

def implication_chain_ten_props_integral_closure : Prop := integral_closure_membership_via_valuations_reduced_basis_valuation → transcendental_finite_adjoin → exists_derivation_unit_value → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation →
  independent_valuations → derivation_compatibility_bound

def implication_chain_12_prop : Prop := derivation_compatibility_bound → coefficient_nonvanishing_at_order → partial_sum_coefficient_recovery → uniformizer_embedding_laurent → exists_derivation_unit_value → derivation_scaling_by_unit_value → valuation_multiplicative_reduced_basis_valuation →
  valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation → derivation_coefficient_formula_reduced_basis_valuation

def implication_chain_11_prop_a : Prop := valuation_finite_support → valuation_degree_formula_reduced_basis_valuation → derivation_coefficient_formula_reduced_basis_valuation → uniformizer_embedding_laurent → derivation_scaling_by_unit_value → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation →
  valuation_surjective_reduced_basis_valuation → frame_support_finiteness

def implication_chain_11_prop_b : Prop := derivation_coefficient_formula_reduced_basis_valuation → uniformizer_embedding_laurent → derivation_scaling_by_unit_value → valuation_multiplicative_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → frame_support_finiteness → exists_derivation_unit_value → valuation_additive_reduced_basis_valuation →
  valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → frame_K_formula

def implication_chain_11_prop_c : Prop := uniformizer_embedding_laurent → partial_sum_coefficient_recovery → coefficient_nonvanishing_at_order → derivation_coefficient_formula_reduced_basis_valuation → derivation_scaling_by_unit_value → exists_derivation_unit_value → valuation_multiplicative_reduced_basis_valuation →
  valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation → residue_independence_of_uniformizer

def implication_pair_prop : Prop := derivation_scaling_by_unit_value → frame_residue_transformation

def conj_prop_a_hypotheses : Prop := uniformizer_embedding_laurent → coefficient_nonvanishing_at_order → partial_sum_coefficient_recovery → residue_independence_of_uniformizer → frame_K_formula → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation →
  valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation → valuation_surjective_reduced_basis_valuation → frame_map_linearity ∧ frame_vanishing ∧ frame_evaluation_formula

def conj_prop_b_hypotheses : Prop := uniformizer_embedding_laurent → coefficient_nonvanishing_at_order → derivation_coefficient_formula_reduced_basis_valuation → residue_independence_of_uniformizer → derivation_scaling_by_unit_value → valuation_multiplicative_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → valuation_additive_reduced_basis_valuation →
  valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → residue_logarithmic_derivative

def order_prop_12_reduced_basis_valuation : Prop := invariant_submodule_trace_decomposition

def conj_prop_a : Prop := invariant_submodule_trace_decomposition → commutator_trace_vanishing

def conj_prop_b : Prop := invariant_submodule_trace_decomposition → uniformizer_embedding_laurent → coefficient_nonvanishing_at_order → partial_sum_coefficient_recovery → derivation_coefficient_formula_reduced_basis_valuation → derivation_scaling_by_unit_value → valuation_multiplicative_reduced_basis_valuation →
  valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation → valuation_surjective_reduced_basis_valuation → frame_multiplication_commutator_formula

def conj_prop_c : Prop := commutator_trace_vanishing → frame_multiplication_commutator_formula → invariant_submodule_trace_decomposition → uniform_finrank_degree_relation → valuation_ring_implies_base → valuation_ring_membership_char → valuation_ring_finite_dimensional → valuation_multiplicative_reduced_basis_valuation →
  valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → weak_approximation_existence → frame_residue_transformation → residue_sum_zero

def conj_prop_d : Prop := residue_sum_zero → frame_map_linearity → frame_vanishing → frame_support_finiteness → frame_K_formula → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation →
  frame_linear_form_existence

def conj_prop_e : Prop := linear_map_extension_via_frame → frame_linear_form_existence → uniform_finrank_degree_relation → frame_map_linearity → frame_vanishing → frame_evaluation_formula → frame_K_formula → valuation_ring_membership_char →
  weak_approximation_existence → coefficient_nonvanishing_at_order → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → valuation_residue_approximation → valuation_implication_chain

def conj_prop_f : Prop := valuation_implication_chain → uniform_finrank_degree_relation → frame_linear_form_existence → valuation_ring_membership_char → valuation_ring_finite_dimensional → frame_map_linearity → frame_vanishing → frame_evaluation_formula → frame_K_formula →
  weak_approximation_existence → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → frame_degree_complement_identity

def conj_prop_g : Prop := exists_derivation_unit_value → derivation_scaling_by_unit_value → frame_K_formula → valuation_ring_membership_char → frame_support_finiteness → derivation_coefficient_formula_reduced_basis_valuation → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation →
  valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → frame_finrank_equality

def conj_prop_h : Prop := uniform_finrank_degree_relation → frame_degree_complement_identity → frame_finrank_equality → valuation_ring_implies_base → valuation_ring_membership_char → valuation_ring_finite_dimensional → valuation_trivial_on_base_reduced_basis_valuation →
  linear_dimension_growth

def conj_prop_j_implication_chain : Prop := linear_dimension_growth → valuation_ring_implies_base → valuation_ring_membership_char → valuation_ring_finite_dimensional → valuation_trivial_on_base_reduced_basis_valuation → frame_canonical_rank_formula

def conj_prop_k_implication_chain : Prop := valuation_separation → valuation_finite_support → valuation_ring_membership_char → valuation_multiplicative_reduced_basis_valuation → negative_degree_trivial_module

def conj_prop_l_conjunction_under_hypotheses : Prop := linear_dimension_growth → frame_canonical_rank_formula → negative_degree_trivial_module → valuation_ring_finite_dimensional → divisor_rank_inequality → valuation_ring_membership_char → valuation_separation → valuation_finite_support → valuation_multiplicative_reduced_basis_valuation →
  exists_derivation_unit_value → infinitely_many_valuations → finrank_degree_formula ∧ rank_decrease_by_one ∧ rank_upper_bound

def conj_prop_m_implication_chain : Prop := linear_dimension_growth → finrank_degree_formula → weak_approximation_existence → valuation_ring_membership_char → negative_degree_trivial_module → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation →
  valuation_ring_characterization_reduced_basis_valuation → exists_derivation_unit_value → approximation_with_one_extra_regular

def conj_prop_n_implication_chain : Prop := linear_dimension_growth → frame_canonical_rank_formula → finrank_degree_formula → valuation_degree_formula_reduced_basis_valuation → valuation_ring_membership_char → valuation_separation → valuation_finite_support → valuation_multiplicative_reduced_basis_valuation → exists_derivation_unit_value →
  valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → separating_element_exists_reduced_basis_valuation

def prop_a_implication_chain : Prop := valuation_ring_membership_char → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → frame_data_structure_transcendence_main_implications

def prop_b_implication_chain_reduced_basis_valuation : Prop := frame_data_structure_transcendence_main_implications → linear_dimension_growth → finrank_degree_formula → negative_degree_trivial_module → valuation_ring_membership_char → valuation_ring_finite_dimensional → valuation_multiplicative_reduced_basis_valuation → exists_derivation_unit_value →
  module_generation_property_reduced_basis_valuation

def prop_c_implication_chain_reduced_basis_valuation : Prop := alg_closed_char_zero_rational_function_condition → discrete_valuation_rings → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → rational_function_place_structure

def prop_m_main_implication_chain : Prop := alg_closed_char_zero_rational_function_condition → rational_function_place_structure → frame_canonical_rank_formula → frame_K_formula → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation →
  exists_derivation_unit_value → rational_function_frame_genus_zero

def prop_e_transcendental_to_scalar_tower : Prop := transcendental_finite_adjoin → scalar_tower_preserves_structure

def prop_f_transcendental_to_intermediate_field : Prop := transcendental_finite_adjoin → intermediate_field_structure

def prop_g_valuation_axioms_to_ring_characterization : Prop := valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → valuation_compatibility_with_extension

def prop_h_valuation_degree_to_finite_support : Prop := valuation_compatibility_with_extension → valuation_degree_formula_reduced_basis_valuation → approximation_with_one_extra_regular → valuation_finite_support → valuation_ring_implies_base → nonconstant_has_positive_valuation → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation →
  valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → place_splitting_sum_equals_degree

def prop_i_splitting_to_valuation_ring_membership : Prop := valuation_compatibility_with_extension → place_splitting_sum_equals_degree → valuation_ring_membership_char → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → derivation_extension_compatibility_reduced_basis_valuation

def prop_j_integral_closure_via_valuations : Prop := place_splitting_sum_equals_degree → valuation_compatibility_with_extension → integral_closure_membership_via_valuations_reduced_basis_valuation → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → valuation_residue_approximation →
  weak_approximation_existence → norm_decomposes_as_sum_of_valuations

def prop_k_norm_decomposition_integral_closure : Prop := place_splitting_sum_equals_degree → valuation_compatibility_with_extension → norm_decomposes_as_sum_of_valuations → integral_closure_membership_via_valuations_reduced_basis_valuation → valuation_residue_approximation → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation →
  weak_approximation_existence → charpoly_factors_as_product_over_extended_places

def prop_l_sixteen_hypothesis_implication_chain : Prop := place_splitting_sum_equals_degree → valuation_compatibility_with_extension → frame_canonical_rank_formula → frame_K_formula → exists_derivation_unit_value → unique_derivation_extension_char_zero → frame_support_finiteness → derivation_coefficient_formula_reduced_basis_valuation →
  uniformizer_embedding_laurent → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → valuation_finite_support → limit_closure_of_admissible

def prop_m_ten_hypothesis_implication_chain : Prop := place_splitting_sum_equals_degree → valuation_compatibility_with_extension → weak_approximation_existence → frame_place_compatibility → norm_decomposes_as_sum_of_valuations → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation →
  valuation_ring_characterization_reduced_basis_valuation → galois_transitivity_on_places

def prop_n_thirteen_hypothesis_implication_chain : Prop := galois_transitivity_on_places → place_splitting_sum_equals_degree → valuation_compatibility_with_extension → frame_place_compatibility → uniformizer_embedding_laurent → partial_sum_coefficient_recovery → coefficient_nonvanishing_at_order →
  valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_residue_approximation → galois_stabilizer_cardinality_and_ratio_uniqueness

def prop_o_sixteen_hypothesis_implication_chain : Prop := linear_dimension_growth → frame_canonical_rank_formula → finrank_degree_formula → rank_decrease_by_one → intermediate_field_structure → place_splitting_sum_equals_degree → valuation_compatibility_with_extension → limit_closure_of_admissible →
  valuation_degree_formula_reduced_basis_valuation → valuation_ring_membership_char → valuation_finite_support → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → ratio_of_frame_elements_generates_full_field

def prop_p_transcendental_adjoin_implies_tensor_domain : Prop := transcendental_finite_adjoin → tensor_product_self_is_domain

def prop_a_transcendental_adjoin_implies_compatible_alg_closed_extension : Prop := transcendental_finite_adjoin → existence_of_compatible_extension_to_alg_closed

def prop_implication_chain_long_discrete_valuation_rings : Prop := discrete_valuation_rings → valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → valuation_surjective_reduced_basis_valuation → integral_closure_membership_via_valuations_reduced_basis_valuation → nonconstant_has_positive_valuation →
  valuation_compatibility_with_extension → place_correspondence

def prop_implication_b_unique_derivation_extension_chain : Prop := unique_derivation_extension_char_zero → derivation_extension_transcendental_reduced_basis_valuation → derivation_extension_reduced_basis_valuation

def implication_chain_a_reduced_basis_valuation : Prop := place_correspondence → valuation_ring_membership_char → valuation_ring_finite_dimensional → linear_dimension_growth → frame_canonical_rank_formula → finrank_degree_formula → divisor_rank_inequality →
  exists_derivation_unit_value → finrank_preservation

def implication_chain_d_reduced_basis_valuation : Prop := finrank_preservation → derivation_extension_reduced_basis_valuation → place_correspondence → frame_K_formula → linear_dimension_growth → frame_support_finiteness →
  exists_derivation_unit_value → base_field_invariance

def implication_chain_e_reduced_basis_valuation : Prop := valuation_multiplicative_reduced_basis_valuation → valuation_additive_reduced_basis_valuation → valuation_trivial_on_base_reduced_basis_valuation → valuation_ring_characterization_reduced_basis_valuation → frame_place_compatibility

def implication_chain_f_reduced_basis_valuation : Prop := frame_place_compatibility → transcendental_finite_adjoin → frame_preserves_structure

end bounded_height_framework.reduced_basis_valuation
