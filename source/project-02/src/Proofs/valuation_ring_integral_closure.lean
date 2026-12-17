import Proofs.integral_submodule_height
import Proofs.subalgebra_extension_existence
import Proofs.discriminant_conductor_bound

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)
open adelic_structure (conductor_properties_conjecture)

def field_membership_via_valuation_subring {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) : Prop :=
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P

def holds_for_all_nontrivial_derivations (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], ℕ → (K →ₐ[k] k⸨X⸩) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩), transcendental_growth_condition k K g →
    (∃ t, (j t).order = 1) → P g j

def frame_element_transcendence : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin k {φ}) K) ∧
    (∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f)) ∧
    (∀ m f, f ∈ integral_submodule_height_bound_conjectures_3 k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {φ}) f → ∀ᶠ m in atTop, f ∈ integral_submodule_height_bound_conjectures_3 k φ m

def main_hypotheses_bundle_main_approximation_theorem : Prop := holds_for_all_nontrivial_derivations fun {k K} _ _ _ _ j => (∀ y, y ∈ valuation_adjoin_subalgebra j ↔ ∃ f, field_membership_via_valuation_subring j f ∧ j f = y) ∧
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P

def has_negative_order_element : Prop := holds_for_all_nontrivial_derivations fun _ j => ∃ y, field_membership_via_valuation_subring j y ∧ (j y).order < 0

def is_integrally_closed_with_division : Prop := holds_for_all_nontrivial_derivations fun g j => order_gap_property g (valuation_adjoin_subalgebra j) ∧ IsIntegrallyClosed (valuation_adjoin_subalgebra j) ∧
  ∀ f, ∃ c ≠ 0, field_membership_via_valuation_subring j c ∧ field_membership_via_valuation_subring j (c * f)

def geometric_structure_bundle : Prop := ∀ (k : Type) [Field k] [PerfectField k] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations k g), C.good_hypotheses →
  IsIntegrallyClosed C.ring → C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1

structure extension_data_valuation_ring_integral_closure (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) : Type 1 where
  w : FinitePlace F
  O : Subring F
  V : ValuationSubring K
  κ : Type
  L : Type
  [small : Field κ]
  [cubic_growth_dominance : Field L]
  [algebra : Algebra κ L]
  ρ : V →+* L
  φ : V
  mem : ∀ a, (a ∈ O ↔ w a ≤ 1) ∧ (algebraMap F K a ∈ V ↔ w a ≤ 1)
  surjective_cover : Function.Surjective ρ
  constants : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range
  genus_2 : transcendental_growth_condition F K g ∧ transcendental_growth_condition κ L g
  regular : ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K

attribute [instance] extension_data_valuation_ring_integral_closure.small extension_data_valuation_ring_integral_closure.cubic_growth_dominance extension_data_valuation_ring_integral_closure.algebra

def holds_for_all_extensions (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}, extension_data_valuation_ring_integral_closure F K g → Prop) :
    Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (D : extension_data_valuation_ring_integral_closure F K g), P D

def analytic_extension_into_cone : Prop := holds_for_all_extensions fun {F K} _ _ _ _ _ D => Finite D.κ ∧ (∀ f, D.ρ f = 0 ↔ D.V.valuation f.1 < 1) ∧
  (∀ f : K, ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a)) ∧ ∀ ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K),
    Module.Finite (Algebra.adjoin D.O {ψ}) (integralClosure (Algebra.adjoin D.O {ψ}) K) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin D.O {ψ}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {ψ}) f

def quotient_trdeg_lemmas : Prop := holds_for_all_extensions fun {F K} _ _ _ _ _ D => ∀ W : Submodule F K, FiniteDimensional F W →
  ∃ W' : Submodule D.κ D.L, (W' : Set D.L) = D.ρ '' {f | f.1 ∈ W} ∧ finrank D.κ W' = finrank F W

def surjective_pair_condition : Prop := holds_for_all_extensions fun D => ∀ y : D.L, IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y ↔
  ∃ f : D.V, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1 ∧ D.ρ f = y

def extension_data_valuation_ring_integral_closure.finite_generation_condition {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : extension_data_valuation_ring_integral_closure F K g)
    (j : K →ₐ[F] F⸨X⸩) : Prop := (∃ t, (j t).order = 1) ∧ 0 ≤ (j D.φ.1).order ∧ (j D.φ.1).coeff 0 ∈ D.O

def bivariate_poly_equivalence : Prop := holds_for_all_extensions fun {_ K} _ _ _ _ _ D => ∀ j, D.finite_generation_condition j → ∃ s u : K,
  IsIntegral (Algebra.adjoin D.O {D.φ.1}) s ∧ IsIntegral (Algebra.adjoin D.O {D.φ.1}) u ∧ (j s).order = 1 ∧
    D.V.valuation s = 1 ∧ D.w ((j u).coeff 0) = 1 ∧ ∀ f : K, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f →
      0 ≤ (j f).order ∧ (j f).coeff 0 ∈ D.O ∧ ((j f).coeff 0 = 0 → IsIntegral (Algebra.adjoin D.O {D.φ.1}) (u * f / s))

def hasse_deriv_factorization : Prop := holds_for_all_extensions fun {F _} _ _ _ _ _ D => ∀ j, D.finite_generation_condition j → ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩)
  (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩), graded_automorphism μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
    ∀ f : D.V, field_membership_via_valuation_subring j f.1 → field_membership_via_valuation_subring j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

def auxiliary_polynomial_system_height_bound_transcendence : Prop := holds_for_all_extensions fun {F _} _ _ _ _ {g} D => ∀ j, 0 < g → D.finite_generation_condition j → ∃ (C : step_function_structure_matrix_step_filtration_foundations D.O g) (μ : Fˣ)
  (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.good_hypotheses ∧ (C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) ∧ graded_automorphism μ Φ ∧
    (valuation_adjoin_subalgebra j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map D.O.subtype).ring

def genus_classification : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  transcendental_growth_condition F K g → (∃ t, (j t).order = 1) → order_gap_property g (valuation_adjoin_subalgebra j) ∧
    (∃ C : step_function_structure_matrix_step_filtration_foundations F g, C.good_hypotheses ∧ (C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) ∧ C.ring = valuation_adjoin_subalgebra j) ∧
    ∀ w : FinitePlace F, local_growth_realization K g w.1 → ∃ (O : Subring F) (C : step_function_structure_matrix_step_filtration_foundations O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩),
      (∀ a, a ∈ O ↔ w a ≤ 1) ∧ C.good_hypotheses ∧ (C.discriminant_divisibility_discriminant_fiber_algebra fun _ : Unit => 1) ∧ graded_automorphism μ Φ ∧
        (valuation_adjoin_subalgebra j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map O.subtype).ring

def extended_scheme_height_properties : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  transcendental_growth_condition F K g → (∃ t, (j t).order = 1) → smooth_subalgebra_with_pole_count g (valuation_adjoin_subalgebra j) ∧
    ∀ w : FinitePlace F, w (small g) = 1 → local_growth_realization K g w.1 → height_bounds_product_formula g (valuation_adjoin_subalgebra j) w.1

def subalgebra_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ),
  height_bound_for_derivative_data m A h → height_bound_property_height_bound_conjectures_3_2 m A h

def field_extension_bound_valuation_ring_integral_closure : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → derivative_height_conjecture_statement g r ε B →
  main_height_bound_statement_height_bound_conjectures_3 g r ε (B + 2 * r * small g)

def field_implication_to_valuation_ring_integral_closure_2 : Prop := extended_scheme_height_properties → field_extension_bound_valuation_ring_integral_closure

def field_implication_to_valuation_ring_integral_closure_3 : Prop := frame_element_transcendence → main_hypotheses_bundle_main_approximation_theorem

def field_implication_to_valuation_ring_integral_closure_4 : Prop := frame_element_transcendence → main_hypotheses_bundle_main_approximation_theorem → has_negative_order_element

def field_implication_four_hypotheses_to_valuation_ring_integral_closure_2 : Prop := pair_with_step_bound → frame_element_transcendence → main_hypotheses_bundle_main_approximation_theorem → has_negative_order_element → is_integrally_closed_with_division

def prop_f_tensor_product_domain_implication : Prop := pair_with_step_bound → geometric_structure_bundle

def prop_k_field_extension_valuation : Prop := frame_element_transcendence → analytic_extension_into_cone → quotient_trdeg_lemmas

def is_additive_surjective_map_prop : Prop := frame_element_transcendence → analytic_extension_into_cone → quotient_trdeg_lemmas → surjective_pair_condition

def height_subadditivity_bounds : Prop := frame_element_transcendence → analytic_extension_into_cone → surjective_pair_condition → bivariate_poly_equivalence

def field_implication_six_hypotheses_to : Prop := pair_with_step_bound → frame_element_transcendence → main_hypotheses_bundle_main_approximation_theorem → analytic_extension_into_cone → surjective_pair_condition → bivariate_poly_equivalence → hasse_deriv_factorization

def field_implication_seven_hypotheses_to : Prop := pair_with_step_bound → main_hypotheses_bundle_main_approximation_theorem → is_integrally_closed_with_division → geometric_structure_bundle → analytic_extension_into_cone → quotient_trdeg_lemmas → hasse_deriv_factorization → auxiliary_polynomial_system_height_bound_transcendence

def field_implication_four_hypotheses_to_valuation_ring_integral_closure_3 : Prop := pair_with_step_bound → is_integrally_closed_with_division → geometric_structure_bundle → auxiliary_polynomial_system_height_bound_transcendence → genus_classification

def field_implication_to_valuation_ring_integral_closure_7 : Prop := conductor_properties_conjecture → subalgebra_height_bound → field_implication_to_valuation_ring_integral_closure_2

structure valuation_subring_axioms : Prop where
  closure : frame_element_transcendence
  regular : analytic_extension_into_cone
  subalgebra_height_bound_2 : subalgebra_height_bound
  main_hypotheses_bundle : field_implication_to_valuation_ring_integral_closure_3
  has_neg_order_element : field_implication_to_valuation_ring_integral_closure_4
  cardinality_delta_norm_bounds : field_implication_four_hypotheses_to_valuation_ring_integral_closure_2
  tensor_product_is_integral_domain_scheme_height_bounds : prop_f_tensor_product_domain_implication
  dimension : prop_k_field_extension_valuation
  surjective_cover : is_additive_surjective_map_prop
  parameter : height_subadditivity_bounds
  expansion : field_implication_six_hypotheses_to
  model : field_implication_seven_hypotheses_to
  valuation_scaling_existence_valuation_ring_core : field_implication_four_hypotheses_to_valuation_ring_integral_closure_3
  valuation_ring_implication_3 : field_implication_to_valuation_ring_integral_closure_7

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (c : pair_with_step_bound) (p : conductor_properties_conjecture) :
    genus_classification ∧ field_implication_to_valuation_ring_integral_closure_2 := by
  have main_hypotheses_bundle := s.main_hypotheses_bundle s.closure
  have has_neg_order_element := s.has_neg_order_element s.closure main_hypotheses_bundle
  have cardinality_delta_norm_bounds := s.cardinality_delta_norm_bounds c s.closure main_hypotheses_bundle has_neg_order_element
  have tensor_product_is_integral_domain_scheme_height_bounds := s.tensor_product_is_integral_domain_scheme_height_bounds c
  have dimension := s.dimension s.closure s.regular
  have surjective_cover := s.surjective_cover s.closure s.regular dimension
  have parameter := s.parameter s.closure s.regular surjective_cover
  have expansion := s.expansion c s.closure main_hypotheses_bundle s.regular surjective_cover parameter
  have model := s.model c main_hypotheses_bundle cardinality_delta_norm_bounds tensor_product_is_integral_domain_scheme_height_bounds s.regular dimension expansion
  have valuation_scaling_existence_valuation_ring_core := s.valuation_scaling_existence_valuation_ring_core c cardinality_delta_norm_bounds tensor_product_is_integral_domain_scheme_height_bounds model
  have valuation_ring_implication_3 := s.valuation_ring_implication_3 p s.subalgebra_height_bound_2
  exact ⟨valuation_scaling_existence_valuation_ring_core, valuation_ring_implication_3⟩

end bounded_height_framework.height_bound_conjectures_2.Field
