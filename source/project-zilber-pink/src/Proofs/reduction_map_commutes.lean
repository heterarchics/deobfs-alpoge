module
public import Proofs.matroid_field_bridge
public import Proofs.reduction_map_monotonicity

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
open entropy_decomposition_determinant normed_smul_metric_space
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem proj_dilation (A : ℝ≥0) (y : M.F) : Z.field_map (y.is_rat_trunc A) = (Z.field_map y).is_rat_trunc A :=
  step_function_structure_entropy_decomposition_determinant.f_commutes_with _ _ _ A y

theorem proj_smul_x (t : ℝ≥0) (y : M.F) : Z.field_map (t • y) = t • Z.field_map y :=
  step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ t y

theorem lift_proj_commutes (y : M.F) : Z.field_map y.is_rat_of = (Z.field_map y).is_rat_of := by
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [(Z.map_preserves_lattice_configuration_box_element_3 y).1]
  exact step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun a _ => by simp only [field_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]

end additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
