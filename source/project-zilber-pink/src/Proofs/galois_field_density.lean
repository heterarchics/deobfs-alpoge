module
public import Proofs.unbounded_heights_field
public import Proofs.galois_approximation_props
public import Proofs.galois_field_approximation_3
public import Proofs.field_condition_implication
public import Proofs.galois_approximation_2
public import Proofs.sqrt_reciprocal_galois
public import Proofs.height_bound_transfer_2
public import Proofs.galois_field_nonempty
public import Proofs.field_properties_combine
public import Proofs.galois_ideal_product_bound
public import Proofs.galois_field_approximation
public import Proofs.log_bound_field_property
public import Proofs.galois_group_card
public import Proofs.sieve_density_implication
public import Proofs.galois_case_reduction
public import Proofs.splitting_density_formula

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation

theorem galois_field_density_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : unbounded_heights_exist L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → sieve_inequality_with_initial_segment (arith_frob_density L) (totally_split_primes_set L) δ := by
  have h_extra_50 : main_prop_existence L := field_condition_implies_another (galois_number_field_property_field_galois_approximation_5 (L := L))
  have h_extra_34 : prime_detection_prop L := implies_field_galois_approximation h_extra_50
  have h_sieve_bound_7 : uniform_nonempty_property L := h_implies_main_hypothesis (galois_number_field_property_field_galois_approximation_3 L h_extra_34)
  have intro_g_2 : galois_field_decomposition_property L := field_properties_combine h_extra_34 (galois_number_field_property_transfer L h_extra_50) h_extra_50
  intro δ h_delta_nonneg_3 hδ
  exact galois_is_galois_instance (L := L) hw h_sieve_bound_7 intro_g_2 (galois_number_field_property_field_galois_approximation_6 (L := L) h_sieve_bound_7) (galois_number_field_property_alt (L := L) h_sieve_bound_7)
    (main_existence_theorem.field_has_property (L := L) h_sieve_bound_7) δ h_delta_nonneg_3 hδ

theorem trivial_implication_field_galois_approximation (h : field_arithmetic_degree_condition) : generalized_rh_at_half :=
  galois_case_implies_main fun L _ _ _ δ h_delta_nonneg_3 hδ =>
    sieve_density_implication (galois_sum_multiplicative L) h_delta_nonneg_3 hδ.le
      (galois_field_density_bound L (field_condition_implies_unbounded_heights h L) δ h_delta_nonneg_3 hδ)

end additive_combinatorics_sieve.Field.field_galois_approximation
