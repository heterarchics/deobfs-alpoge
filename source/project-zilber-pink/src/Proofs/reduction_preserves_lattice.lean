module
public import Proofs.matroid_field_bridge
public import Proofs.rel_map_sup_adjunction
public import Proofs.scaled_power_increment_density
public import Proofs.relation_modular_law
public import Proofs.indicator_matrix_lattice

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}

theorem matrix_map_from_cols_identity {O K : Type} [CommRing O] [CommRing K] (f : O →+* K) (κ : Type) [DecidableEq κ] :
    (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ)) : Matrix κ (κ ⊕ κ) O).map f =
      Matrix.fromCols (1 : Matrix κ κ K) (1 : Matrix κ κ K) := by
  ext i j
  rcases j with j | j <;> simp [Matrix.one_apply]

theorem red_preserves_join (Z : reduction_data_field_valuation_galois B ι R) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : M.Sub κ) :
    finite_strict_complete_distance.theta_log_map (M := R) (Z.red S ⊔ Z.red S') = B.T.rank_in_subset (B.conjugate_tau S ⊔ B.conjugate_tau S') := by
  have h := Z.matrix_sub_property_3 (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (Matrix.fromCols (1 : Matrix κ κ ℤ) (1 : Matrix κ κ ℤ))) (S.sum_submodule S')
  rw [Z.dual_map_preserves_submodule_join, B.sub_module_cond, B.to_map_sub, matrix_map_from_cols_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup,
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at h
  exact h

theorem red_preserves_meet (Z : reduction_data_field_valuation_galois B ι R) {κ : Type} [Fintype κ] (S S' : M.Sub κ) :
    B.T.rank_in_subset (B.T.holds_for_small_eta 1 (B.conjugate_tau S) ⊓ B.T.holds_for_small_eta 1 (B.conjugate_tau S')) = finite_strict_complete_distance.theta_log_map (M := R) (Z.red S ⊓ Z.red S') := by
  classical
  have hX := B.approx_dual_basis S
  have hY := B.approx_dual_basis S'
  have h_subset_orbit : B.conjugate_tau S ≤ B.T.o.pow κ := hX.1.2.1
  have y_in_orbit : B.conjugate_tau S' ≤ B.T.o.pow κ := hY.1.2.1
  have var_in_poly_filtration := scaled_increment_density.rel_finite_for_pow_element h_subset_orbit zero_le_one
  have threshold_bound_height_bound_thue_siegel := scaled_increment_density.rel_finite_for_pow_element y_in_orbit zero_le_one
  have h_finite_density := scaled_increment_density.rel_finite_for_pow_element (sup_le h_subset_orbit y_in_orbit) zero_le_one
  have hm := B.T.rel_modular_identity_submodule_relation_properties (A := B.T.holds_for_small_eta 1 (B.conjugate_tau S)) (a := B.T.nat_poly_bound_growth_bound_predicates 1 (B.T.o.pow κ))
    (B := B.T.holds_for_small_eta 1 (B.conjugate_tau S')) (b := B.T.nat_poly_bound_growth_bound_predicates 1 (B.T.o.pow κ)) le_sup_right le_sup_right
  have hj : B.T.holds_for_small_eta 1 (B.conjugate_tau S) ⊔ B.T.holds_for_small_eta 1 (B.conjugate_tau S') =
      (B.conjugate_tau S ⊔ B.conjugate_tau S') ⊔ B.T.nat_poly_bound_growth_bound_predicates 1 (B.T.o.pow κ) := by
    simp only [ring_like_structure_on_relation.holds_for_small_eta]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [ring_like_structure_on_relation.holds_for_small_eta, distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties] at hm
  have quadratic_form_expr : B.T.rel (B.T.holds_for_small_eta 1 (B.conjugate_tau S) ⊓ B.T.holds_for_small_eta 1 (B.conjugate_tau S')) (B.T.nat_poly_bound_growth_bound_predicates 1 (B.T.o.pow κ)) ≠ ⊤ := by
    intro htop
    simp only [ring_like_structure_on_relation.holds_for_small_eta] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨var_in_poly_filtration, threshold_bound_height_bound_thue_siegel⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add var_in_poly_filtration threshold_bound_height_bound_thue_siegel, ENNReal.toReal_add h_finite_density (by simpa only [ring_like_structure_on_relation.holds_for_small_eta] using quadratic_form_expr)] at hr
  have hl := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (M := R) (Z.red S) (Z.red S')
  rw [red_preserves_join Z S S', Z.preserves_lattice_configuration_box_element, Z.preserves_lattice_configuration_box_element] at hl
  simp only [ring_like_structure_on_relation.rank_in_subset, ring_like_structure_on_relation.holds_for_small_eta] at hX hY hl ⊢
  linarith [hX.2, hY.2]

end additive_combinatorics_sieve.Field.field_bridge_data
