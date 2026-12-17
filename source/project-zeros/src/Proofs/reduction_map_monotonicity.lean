module
public import Proofs.matroid_field_bridge
import Proofs.lattice_eval_orthogonal
import Proofs.lattice_valuation_step

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
open entropy_decomposition_determinant normed_smul_metric_space
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

@[simp] theorem red_step_commutes (y : M.F) (a : ℝ) : (Z.field_map y).step a = Z.red (y.step a) :=
  step_function_structure_entropy_decomposition_determinant.map_step_eq_apply _ _ _ y a

theorem restriction_preserves_invariants (y : M.F) : (Z.field_map y).step_mean = y.step_mean ∧ norm_from_origin (Z.field_map y) = norm_from_origin y := by
  have hn : norm_from_origin (Z.field_map y) = norm_from_origin y :=
    (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved (Z.red (κ := Unit)) (fun S => Z.preserves_lattice_configuration_box_element S) Z.red_preserves_top_additive_combinatorics_sieve y y).2
  refine ⟨?_, hn⟩
  have hip : inner_product_form (Z.field_map y) (Z.field_map y) ≤ inner_product_form y y := by
    unfold inner_product_form
    rw [dist_self, dist_self, hn]
  have hl : step_function_structure_entropy_decomposition_determinant.joint_step_measure (Z.field_map y) (Z.field_map y) = step_function_structure_entropy_decomposition_determinant.joint_step_measure y y :=
    step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.norm_le_implies_eq (Z.red (κ := Unit)) (fun S => Z.preserves_lattice_configuration_box_element S) Z.red_preserves_top_additive_combinatorics_sieve hip
  simp only [step_function_structure_entropy_decomposition_determinant.step_mean, step_function_structure_entropy_decomposition_determinant.pushforward_measure, hl]

theorem integral_monotone_in_distance (x y : M.F) : inner_product_form x y ≤ inner_product_form (Z.field_map x) (Z.field_map y) :=
  (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved (Z.red (κ := Unit)) (fun S => Z.preserves_lattice_configuration_box_element S) Z.red_preserves_top_additive_combinatorics_sieve x y).1

theorem dist_nonexpanding_under (y y' : M.F) : dist (Z.field_map y) (Z.field_map y') ≤ dist y y' := by
  have h := (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (Z.red (κ := Unit)) (fun S => Z.preserves_lattice_configuration_box_element S) Z.red_preserves_top_additive_combinatorics_sieve).dist_le_mul y y'
  rw [NNReal.coe_one, one_mul] at h
  exact h

end additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
