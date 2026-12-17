import Proofs.power_bound_divisibility
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.galois_valuation_matrix_polynomial
open Matrix NumberField Finset
open W (integrality_conditions_main theta_functoriality)
open lie_adjugation_intertwining (covering_by_dependence)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {i : monotone_predicate_le D D'} {c q c₁ C C' q₁ : ℕ} {s : braid_structure i c q} {τ : auxiliary_data_weight_decomposition_proximity s}
set_option maxHeartbeats 800000 in
def extract_witness_from_existential_bounded_field_degree_framework {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def norm_power_decay_bound {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
def tower_condition_S [fast_growing_bounds_algebraic.T.Sc] [fast_growing_bounds_algebraic.T.has_bound_predicate data_bundle_almost_complex_lattice_automorphic] (S : zeta_measure_structure) : Prop := ∀ D D' : data_bundle_almost_complex_lattice_automorphic, matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D → fast_growing_bounds_algebraic.T.root_system_parameters ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.tower_10_pow_100 8) fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds fun c₁ : ℕ =>
  ∀ matrix_to_complex r z, norm_power_decay_bound (fun h : matrix_determinant_diophantine_approximation.parametric_transfer_property S ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D h.2 c₁) matrix_to_complex r z → fast_growing_bounds_algebraic.T.root_system_parameters ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.tower_10_pow_100 8) fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds fun n : ℕ =>
    ∀ j : ℕ, fast_growing_bounds_algebraic.T.root_system_parameters ((((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds matrix_to_complex)).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds j)) (fast_growing_bounds_algebraic.T.tower_10_pow_100 8) fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds
      (extract_witness_from_existential_bounded_field_degree_framework fun h : extract_witness_from_existential_bounded_field_degree_framework (fun h : lie_adjugation_intertwining.reduction_and_galois_descent ∧ matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D => h.1 D D' h.2) n => h j)
theorem hypotheses_imply_tower_condition [fast_growing_bounds_algebraic.T.Sc] [fast_growing_bounds_algebraic.T.has_bound_predicate data_bundle_almost_complex_lattice_automorphic] [h_structure] : ∀ S, T.existence_of_main_setup → T.N_bound_property → T.approximation_existence_weight_decomposition_proximity → main_covering_bound_weight_decomposition_proximity → T.specialized_covering_bound → counting_bound_condition_weight_decomposition_proximity → T.index_bound_condition_weight_decomposition_proximity_3 → T.global_approximation_bound → T.universal_equivalence_and_implication_subgroup_valuation_equivalence → T.divisor_function_power_bound → tower_condition_S S := by
  intro S trace_zero_sl2_subalgebra term_jmwnfk idempotent_extension_to_smaller_motive_main eq_on_X_from_aeq single_element_orbit_bound_from_trivial_and_special set homomorphism_unit_property_rational_embedding_idempotent opaque_main_interpolation_result transfer_prop_b instance_algebraic_integer_cardinality_4 D D' cr
  have h_remaining_16 : W.irreducibility_and_nonzero D := let ⟨_, _, _, _, _, _, _, _, h⟩ := cr; h.cut.exists_decomposition.1
  obtain ⟨a₁, trace_zero_sl2_subalgebra⟩ := trace_zero_sl2_subalgebra D D' h_remaining_16
  obtain ⟨a₂, term_jmwnfk⟩ := term_jmwnfk D D'
  obtain ⟨a₃, homomorphism_unit_property_rational_embedding_idempotent⟩ := homomorphism_unit_property_rational_embedding_idempotent D D'
  obtain ⟨c, hc⟩ : ∃ c, c = a₁ + a₂ + a₃ := ⟨_, rfl⟩
  have shift_le_monotone := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level hc.le
  obtain ⟨n, algebraic_element, trace_zero_sl2_subalgebra⟩ := trace_zero_sl2_subalgebra c (by omega) (20 * c ^ 6)
  obtain ⟨partition_data, term_jmwnfk⟩ := term_jmwnfk c (by omega)
  obtain ⟨C₃, homomorphism_unit_property_rational_embedding_idempotent⟩ := homomorphism_unit_property_rational_embedding_idempotent c (by omega)
  obtain ⟨c₁, b₁, idempotent_extension_to_smaller_motive_main⟩ := idempotent_extension_to_smaller_motive_main D D' c n
  obtain ⟨b₂, opaque_main_interpolation_result⟩ := opaque_main_interpolation_result C₃ c c₁
  obtain ⟨b₃, transfer_prop_b⟩ := transfer_prop_b c c₁
  obtain ⟨C', idempotent_extension_to_smaller_motive_main⟩ := idempotent_extension_to_smaller_motive_main (b₁ + b₂ + b₃) (by omega)
  obtain ⟨k₁, opaque_main_interpolation_result⟩ := opaque_main_interpolation_result (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨k₂, transfer_prop_b⟩ := transfer_prop_b (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨action_preserves_C, single_element_orbit_bound_from_trivial_and_special⟩ := single_element_orbit_bound_from_trivial_and_special c₁
  have h_shift_le_7 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds c) (Nat.mul (Nat.pow 1000 1) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_15 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds n) (Nat.mul (Nat.pow 1000 2) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have shift_le_instance_5 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds algebraic_element) (Nat.mul (Nat.pow 1000 3) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have shift_le_instance_2 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds partition_data) (Nat.mul (Nat.pow 1000 4) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_5 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds C₃) (Nat.mul (Nat.pow 1000 5) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_10 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds c₁) (Nat.mul (Nat.pow 1000 6) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have shift_le_instance : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds b₁) (Nat.mul (Nat.pow 1000 7) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_13 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds b₂) (Nat.mul (Nat.pow 1000 8) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have shift_le_instance_4 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds b₃) (Nat.mul (Nat.pow 1000 9) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_bound_12 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds C') (Nat.mul (Nat.pow 1000 10) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_9 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds k₁) (Nat.mul (Nat.pow 1000 11) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have shift_le_cost_bound : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds k₂) (Nat.mul (Nat.pow 1000 12) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have shift_le_instance_3 : fast_growing_bounds_algebraic.T.shift_le_x ((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds action_preserves_C) (Nat.mul (Nat.pow 1000 13) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  refine ⟨c₁, fun matrix_to_complex r z coefficient_true_branch => ?_⟩
  refine ⟨n + c₁, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + k₂ + 9 * c₁ ^ 2 + 4 := ⟨_, rfl⟩
  have shift_le_relation_2 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level hk.le
  obtain ⟨e₃, h₃⟩ : ∃ e, e = (7 * matrix_to_complex + 1 + 1) * action_preserves_C := ⟨_, rfl⟩
  have h_shift_monotone := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level h₃.le
  obtain ⟨e₄, h₄⟩ : ∃ e, e = 1 + e₃ + C' + k * j + k := ⟨_, rfl⟩
  have h_shift_le_mono := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level h₄.le
  obtain ⟨e₅, h₅⟩ : ∃ e, e = (algebraic_element + (C' + e₄)) * partition_data * 3 := ⟨_, rfl⟩
  have h_shift_le_mono_2 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level h₅.le
  obtain ⟨cd, instance_algebraic_integer_cardinality_4⟩ := instance_algebraic_integer_cardinality_4 e₅
  obtain ⟨e₆, h₆⟩ : ∃ e, e = ((algebraic_element + 1 + 1) * C' + 1 + 1) * e₅ + cd * cd := ⟨_, rfl⟩
  have h_shift_le_8 := fast_growing_bounds_algebraic.T.shift_le_x.relation_monotone_zero_level h₆.le
  have h_shift_le_16 : fast_growing_bounds_algebraic.T.shift_le_x ((((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds matrix_to_complex)).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds j)) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds k) (Nat.mul (Nat.pow 1000 15) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_14 : fast_growing_bounds_algebraic.T.shift_le_x ((((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds matrix_to_complex)).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds j)) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds e₃) (Nat.mul (Nat.pow 1000 16) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_4 : fast_growing_bounds_algebraic.T.shift_le_x ((((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds matrix_to_complex)).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds j)) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds e₄) (Nat.mul (Nat.pow 1000 17) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have shift_le_bound : fast_growing_bounds_algebraic.T.shift_le_x ((((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds matrix_to_complex)).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds j)) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds e₅) (Nat.mul (Nat.pow 1000 18) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_3 : fast_growing_bounds_algebraic.T.shift_le_x ((((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds matrix_to_complex)).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds j)) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds cd) (Nat.mul (Nat.pow 1000 19) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  have h_shift_le_6 : fast_growing_bounds_algebraic.T.shift_le_x ((((fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds D')).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds matrix_to_complex)).tower_le_prod (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds j)) (fast_growing_bounds_algebraic.T.theta_function_properties_trace_identities_and_valuation_bounds e₆) (Nat.mul (Nat.pow 1000 20) (fast_growing_bounds_algebraic.T.tower_10_pow_100 7)) := inferInstance
  refine ⟨e₆ + algebraic_element + algebraic_element * partition_data + 3, fun y y' U U' t B β e e' ψ P gp ex bounded_of_succ iterated_power_tower_bounded_height_finiteness => ?_⟩
  obtain ⟨K, abs_norm_prod_eq_one, matrix_right_inverse, matrix_left_inverse, trace_zero_sl2_subalgebra⟩ := trace_zero_sl2_subalgebra P
  refine ⟨K, abs_norm_prod_eq_one, by omega, fun p E x 𝔱 δ pp hP tor to_onnf_abbrev => ?_⟩
  obtain ⟨iterated_shift_composition, trace_zero_sl2_subalgebra⟩ := trace_zero_sl2_subalgebra y U t E x 𝔱 δ hP tor
  refine ⟨iterated_shift_composition.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun p' x' hecke_witness δ' N h_idempotent_5 _ abs_le_one_cases galois_product_formula full_step_window_eq ir hN => ?_⟩
  obtain ⟨q, hq, ⟨s⟩⟩ := trace_zero_sl2_subalgebra y' U' B β e e' ψ p p' x' hecke_witness δ' N gp ex bounded_of_succ iterated_power_tower_bounded_height_finiteness pp h_idempotent_5 abs_le_one_cases to_onnf_abbrev galois_product_formula full_step_window_eq ir hN
  have triangular_action_conditions : 0 < N := hN.1.1
  obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
  rw [← hW] at hq ⊢
  have matrix_determinant_diophantine_approximation : 2 ≤ W := by omega
  rcases term_jmwnfk _ q s with h | ⟨τ₀, h⟩
  · exact Or.inl (h.trans ((two_pow_q_leq_C hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨τ, q₁, hq₁, h', ⟨κ⟩⟩ := idempotent_extension_to_smaller_motive_main _ q s τ₀ matrix_right_inverse
  replace h : N ≤ _ := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hq h') _)
  have topologically_generates : τ.N ≤ N := Nat.le_of_dvd triangular_action_conditions (finset_prod_dvd_of_each_dvd _ _ fun l m => (τ.pl l m).2.2.1)
  have spec_condition_a : 0 < N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 triangular_action_conditions.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (q₁ + W) * N.divisors.card * (Nat.log 2 N + 1) := ⟨_, rfl⟩
  have u1 : (q₁ + W) * N.divisors.card ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have double_submodule_via_product : q₁ + W ≤ u := (Nat.le_mul_of_pos_right _ spec_condition_a).trans u1
  have u0 : 0 < u := by omega
  have up : ∀ {a b x}, x ≤ u → a ≤ b → x ^ a ≤ u ^ b := fun h l => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right u0 l)
  by_cases tower_one_lower_bound : τ.N ≤ u ^ e₄
  · left
    have h1 : N ^ 3 ≤ u ^ e₅ := h₅ ▸ two_pow_q_leq_C (h.trans (two_pow_q_leq_C (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (up (by omega) le_rfl) (Nat.mul_le_mul (up (by omega) le_rfl) tower_one_lower_bound)) _)) 3
    have h2 := (instance_algebraic_integer_cardinality_4 (2 ^ Nat.log 2 N) (by positivity)).1
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (two_pow_q_leq_C (sum_bounded_by_pow matrix_determinant_diophantine_approximation (hq₁.trans (two_pow_q_leq_C (sum_bounded_by_pow matrix_determinant_diophantine_approximation hq
      (matrix_determinant_diophantine_approximation.trans_eq (pow_one W).symm)) _)) (pow_one W).ge) e₅) (instance_algebraic_integer_cardinality_4 N triangular_action_conditions).1)
      (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 triangular_action_conditions.ne')))
    rw [← mul_pow, ← mul_pow, ← hu] at h3
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : e₆ ≤ _))
    rw [h₆, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (le_A_V_K matrix_determinant_diophantine_approximation _))
    refine Nat.le_of_mul_le_mul_right (c := N * N) ?_ (by positivity)
    linarith
  right
  replace tower_one_lower_bound := not_le.1 tower_one_lower_bound
  obtain ⟨lv, matrix_fderiv, R, R', r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table, etale_lifting_2, invariant_poly_extension⟩ := eq_on_X_from_aeq _ _ _ _ κ.g
  obtain ⟨𝒢, g1, g2⟩ := opaque_main_interpolation_result _ _ _ _ s τ q₁ κ
  obtain ⟨combined_index_type_admissible_pair_data_bundle, combined_gauge_map⟩ := power_param κ
  have n1 : κ.D₁.n ≤ c₁ := le_trans (Nat.le_add_right _ _) κ.num.2.1
  have block_matrix_type : κ.M ≤ N ^ 3 := (Nat.le_of_dvd (mul_pos (pow_pos κ.b.quarter_min.2.1 _) (pow_pos (by omega) _)) κ.num.2.2.2.2).trans (by
    rw [pow_succ' N 2]
    exact Nat.mul_le_mul ((up (by omega) (by omega)).trans (tower_one_lower_bound.le.trans topologically_generates)) (Nat.pow_le_pow_left topologically_generates 2))
  have quarter_min := κ.b.quarter_min.2.2.1
  obtain ⟨⟨w, emb, -⟩, -⟩ := coefficient_true_branch κ.D₁ (matrix_int_cast ℚ κ.b.ι) (q₁ + 3) 3 κ.b.quarter_min.1 n1 ⟨let ⟨a, a0, a1, a2⟩ := quarter_min.1; ⟨a, a0, by omega, a2⟩,
    quarter_min.2.1, quarter_min.2.2.1, quarter_min.2.2.2.1, quarter_min.2.2.2.2.1.trans (by push_cast; omega), quarter_min.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)
  have eigenvalue_condition_pullback : u ≤ u ^ k := (pow_one u).ge.trans (up le_rfl (by omega))
  have theta_log_map : ∀ m : ℕ, m ≤ 2 * N ^ (9 * c₁ ^ 2 + 3) → Real.log m ≤ (u ^ k : ℕ) := fun m h => hu ▸
    log_m_bounded_by_power (le_trans (by omega) (Nat.le_mul_of_pos_right _ spec_condition_a)) (by omega) h
  have := Nat.pow_le_pow_left n1 2
  refine ⟨κ.D₁, κ.g.Γ, κ.M, κ.b.transpose_2 R, 𝒢, u ^ k, (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃, _, set _ _ _ _ _ κ.b s.determinant_nat_abs.1.fa.2.2.1 _ _ _ _ _
    (by omega) lv (fun a m => ⟨(r2 m).1, matrix_fderiv a (r2 m)⟩) (by exact_mod_cast (by omega : 2 ≤ u ^ k)) (Nat.cast_le.2 (by omega))
    (theta_log_map _ (block_matrix_type.trans ((Nat.pow_le_pow_right triangular_action_conditions (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos))))
    (theta_log_map _ (minimum_exponential_sum_implies_zero_derivative.trans (Nat.mul_le_mul_left 2 ((two_pow_q_leq_C block_matrix_type _).trans (Nat.pow_le_pow_right triangular_action_conditions (by omega)))))), g1 R r2 fin24_to_fin4_integer_table,
    κ.num.2.2.2.1, block_matrix_type.trans (Nat.pow_le_pow_right triangular_action_conditions (by omega)), by omega, Nat.lt_succ_self _, dim_monotone_subset
      (single_element_orbit_bound_from_trivial_and_special _ _ _ _ _ q₁ _ _ _ κ.g n1 emb κ.downward_map.1 _ (quarter_min.2.2.2.1 x s.scaling_factor_existence.1.pt.1.1) κ.downward_map.2.2) ?_ (Nat.mul_le_mul_left _ ?_),
    transfer_prop_b _ _ _ _ s τ q₁ κ matrix_left_inverse E _ _ R R' r1 etale_lifting_2 ((up (by omega) (by omega)).trans_lt tower_one_lower_bound) (up (by omega) (by omega)) ?_,
    fun G _ ρ ρ' ad_scaling_real_extended h => ?_⟩
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, m', rfl⟩ := mem_image.1 m
    exact ⟨a, r2 m', (congrArg (· *ᵥ x) (L.rat_det_mul _ _)).trans (mulVec_mulVec _ _ _).symm⟩
  · have h_snd_unpair : 2 ≤ u := by omega
    rw [h₃, add_assoc]
    exact two_pow_q_leq_C (sum_bounded_by_pow      h_snd_unpair (two_pow_q_leq_C (sum_bounded_by_pow h_snd_unpair (le_trans (by omega) (pow_one u).ge : q₁ ≤ _) (le_A_V_K h_snd_unpair 5)) matrix_to_complex)
      (le_trans (by omega) (pow_one u).ge)) action_preserves_C
  · rw [invariant_poly_extension]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((Nat.mul_le_mul_left _ tower_one_lower_bound.le).trans combined_gauge_map)) (pow_pos κ.b.quarter_min.2.1 C')
    have h1 : ((q₁ + E) * N.divisors.card) ^ k₂ ≤ u ^ k := up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)
    have h2 : q₁ ^ C' ≤ u ^ C' := up (by omega) le_rfl
    have h3 : 0 < (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j := by positivity
    calc _ ≤ u ^ C' * (u * ((∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j) * u ^ k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul (succ_le_mul_of_ge_two (by omega) h3) h1)
      _ = _ := by rw [h₄]; ring
  · obtain ⟨G₁, a, b, d⟩ := g2 G ρ ad_scaling_real_extended fun l m ϱ li => homomorphism_unit_property_rational_embedding_idempotent _ q s τ l m G ρ ρ' ϱ ⟨ad_scaling_real_extended, h⟩ li
    exact ⟨G₁, a, b.trans (up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)), d⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.galois_valuation_matrix_polynomial
