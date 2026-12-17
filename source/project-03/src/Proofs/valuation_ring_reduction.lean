module
public import Proofs.separable_char_p_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module

structure extension_data_valuation_ring_integral_closure (k L index_degree sum_type_with_bool_pair : Type) [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair]
    [Algebra index_degree sum_type_with_bool_pair] where
  W : ValuationSubring L
  mod_q_linear_map_from_integer_function : W →+* sum_type_with_bool_pair
  valuation_ring_hom_valuation_power_series_derivations : W.comap (algebraMap k L) →+* index_degree
  additive_map_mod_q_surjective : Function.Surjective mod_q_linear_map_from_integer_function
  mod_q_map_zero_iff : ∀ f : W, mod_q_linear_map_from_integer_function f = 0 ↔ W.valuation (f : L) < 1
  h_surjective_3 : Function.Surjective valuation_ring_hom_valuation_power_series_derivations
  comap_condition : ∀ a : W.comap (algebraMap k L),
    mod_q_linear_map_from_integer_function ⟨algebraMap k L a, a.2⟩ = algebraMap index_degree sum_type_with_bool_pair (valuation_ring_hom_valuation_power_series_derivations a)

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  (R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair)

abbrev base_valuation_subring : ValuationSubring k := R.W.comap (algebraMap k L)

abbrev valuation_map_derivation_preserves_valuation_lt_one_group : Valuation L R.W.ValueGroup := R.W.valuation

open Classical in
def reduce_element (f : L) : sum_type_with_bool_pair := if h : f ∈ R.W then R.mod_q_linear_map_from_integer_function ⟨f, h⟩ else 0

open Classical in
def reduce_base_element (a : k) : index_degree := if h : a ∈ R.base_valuation_subring then R.valuation_ring_hom_valuation_power_series_derivations ⟨a, h⟩ else 0

def span_of_reduced_submodule (E : Submodule k L) : Submodule index_degree sum_type_with_bool_pair := Submodule.span index_degree (R.reduce_element '' (E : Set L))

structure transcendental_reduction_element (x : L) : Prop where
  mem : x ∈ R.W
  transcendental : Transcendental index_degree (R.reduce_element x)
  finrank_eq : finrank index_degree⟮R.reduce_element x⟯ sum_type_with_bool_pair = finrank k⟮x⟯ L

structure degree_preservation_with_transcendental : Prop where
  h_trans_reduction : ∃ x, R.transcendental_reduction_element x
  different_exponent_formula : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair

structure full_degree_preservation_over_subfield (K : Type) [Field K] [Algebra K L] : Prop where
  h_trans_reduction : ∃ x : K, R.transcendental_reduction_element (algebraMap K L x)
  different_exponent_formula : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair
  adjoin_conjugate_ranges_is_top : adjoin index_degree (Set.range fun f : K => R.reduce_element (algebraMap K L f)) = ⊤

def place_compatible {F : Type} [Field F] [NumberField F] [Algebra F L]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∀ a : F, algebraMap F L a ∈ R.W ↔ l.valuation F a ≤ 1

structure linear_independent_reductions {ι : Type} (u : ι → L) : Prop where
  mem : ∀ i, u i ∈ R.W
  linearIndependent : LinearIndependent index_degree fun i => R.reduce_element (u i)

structure base_change_fiber_data {ι : Type} (x : L) (y : ι → L) : Prop where
  transcendental_element : R.transcendental_reduction_element x
  mem : ∀ j, y j ∈ R.W
  linearIndependent : LinearIndependent index_degree⟮R.reduce_element x⟯ fun j => R.reduce_element (y j)
  span_eq_top : Submodule.span index_degree⟮R.reduce_element x⟯ (Set.range fun j => R.reduce_element (y j)) = ⊤

structure separating_element_data (z : L) : Prop where
  mem : z ∈ R.W
  isSeparating : dual_separation_condition k z
  frobenius_coeffs : dual_separation_condition index_degree (R.reduce_element z)
  h_derivative_in_w : ∀ f ∈ R.W, dual_derivation k z f ∈ R.W
  witte_deriv_comm : ∀ f ∈ R.W, R.reduce_element (dual_derivation k z f) = dual_derivation index_degree (R.reduce_element z) (R.reduce_element f)

def preserves_divisor_support (sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair) : Prop :=
  ∀ D : derivation_structure_standard_etale_charts k L, ∀ f ∈ bounded_element_submodule D, R.reduce_element f ∈ bounded_element_submodule (D.mapDomain sp)

end extension_data_valuation_ring_integral_closure

def exists_good_base_change {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∃ (index_degree sum_type_with_bool_pair : Type) (_ : Field index_degree) (_ : Field sum_type_with_bool_pair) (_ : Algebra index_degree sum_type_with_bool_pair) (_ : IsAlgClosed index_degree) (_ : transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair)
    (R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair), R.place_compatible l ∧ R.full_degree_preservation_over_subfield K

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
