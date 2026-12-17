module

public import Proofs.lattice_sublattice_norm
public import Proofs.sieve_measure_bounds
public import Proofs.scaled_power_increment_density
public import Proofs.relation_modular_law
public import Proofs.indicator_matrix_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

theorem fromCols_identity_int_to_field (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    matrix_map_int_to_ring K (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols (1 : Matrix ι ι K) (1 : Matrix ι ι K) := by
  ext i j
  rcases j with j | j <;> simp [matrix_map_int_to_ring, Matrix.one_apply] <;> split_ifs <;> simp

theorem red_preserves_join (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (S S' : A.M.Sub ι) :
    finite_strict_complete_distance.theta_log_map (M := (A.res P).M) (A.red P S ⊔ A.red P S') = (A.pl P).T.rank_in_subset (A.conjugate_tau P S ⊔ A.conjugate_tau P S') := by
  have h := red_eq_pl P (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (S.sum_submodule S')
  rw [A.dual_map_preserves_submodule_join, A.sub_module_cond, fromCols_identity_int_to_field, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup,
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at h
  exact h

theorem red_preserves_meet (A : matroid_structure_entropy_decomposition_determinant_3) : prime_reduction_compatibility A := by
  classical
  intro P ι _ S S'
  have hX := A.approx_dual_basis P S
  have hY := A.approx_dual_basis P S'
  have h_subset_orbit : A.conjugate_tau P S ≤ (A.pl P).T.o.pow ι := hX.1.2.1
  have y_in_orbit : A.conjugate_tau P S' ≤ (A.pl P).T.o.pow ι := hY.1.2.1
  have var_in_poly_filtration := scaled_increment_density.rel_finite_for_pow_element h_subset_orbit zero_le_one
  have threshold_bound_height_bound_thue_siegel := scaled_increment_density.rel_finite_for_pow_element y_in_orbit zero_le_one
  have h_finite_density := scaled_increment_density.rel_finite_for_pow_element (sup_le h_subset_orbit y_in_orbit) zero_le_one
  have hm := (A.pl P).T.rel_modular_identity_submodule_relation_properties (A := (A.pl P).T.holds_for_small_eta 1 (A.conjugate_tau P S))
    (a := (A.pl P).T.nat_poly_bound_growth_bound_predicates 1 ((A.pl P).T.o.pow ι)) (B := (A.pl P).T.holds_for_small_eta 1 (A.conjugate_tau P S'))
    (b := (A.pl P).T.nat_poly_bound_growth_bound_predicates 1 ((A.pl P).T.o.pow ι)) le_sup_right le_sup_right
  have hj : (A.pl P).T.holds_for_small_eta 1 (A.conjugate_tau P S) ⊔ (A.pl P).T.holds_for_small_eta 1 (A.conjugate_tau P S') =
      (A.conjugate_tau P S ⊔ A.conjugate_tau P S') ⊔ (A.pl P).T.nat_poly_bound_growth_bound_predicates 1 ((A.pl P).T.o.pow ι) := by
    simp only [ring_like_structure_on_relation.holds_for_small_eta]
    rw [sup_sup_sup_comm, sup_idem]
  rw [sup_idem, inf_idem, hj] at hm
  simp only [ring_like_structure_on_relation.holds_for_small_eta, distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties] at hm
  have quadratic_form_expr : (A.pl P).T.rel ((A.pl P).T.holds_for_small_eta 1 (A.conjugate_tau P S) ⊓ (A.pl P).T.holds_for_small_eta 1 (A.conjugate_tau P S'))
      ((A.pl P).T.nat_poly_bound_growth_bound_predicates 1 ((A.pl P).T.o.pow ι)) ≠ ⊤ := by
    intro htop
    simp only [ring_like_structure_on_relation.holds_for_small_eta] at htop
    rw [htop, add_top] at hm
    exact ENNReal.add_ne_top.2 ⟨var_in_poly_filtration, threshold_bound_height_bound_thue_siegel⟩ hm
  have hr := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add var_in_poly_filtration threshold_bound_height_bound_thue_siegel, ENNReal.toReal_add h_finite_density (by simpa only [ring_like_structure_on_relation.holds_for_small_eta] using quadratic_form_expr)] at hr
  have hl := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (M := (A.res P).M) (A.red P S) (A.red P S')
  rw [red_preserves_join A P S S', A.preserves_lattice_configuration_box_element, A.preserves_lattice_configuration_box_element] at hl
  simp only [ring_like_structure_on_relation.rank_in_subset, ring_like_structure_on_relation.holds_for_small_eta] at hX hY hl ⊢
  linarith [hX.2, hY.2]

theorem property_holds_additive_combinatorics_sieve_3 (A : matroid_structure_entropy_decomposition_determinant_3) : step_function_bound_prop A :=
  property_holds_additive_combinatorics_sieve_4 (red_preserves_meet A)

end additive_combinatorics_sieve
