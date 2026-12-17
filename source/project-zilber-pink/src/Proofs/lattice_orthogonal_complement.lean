module

public import Proofs.gaussian_step_distance_bounds
import Proofs.permutation_matrix_submodule_eval

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace bounded_height_framework.E.relation_path_of_length
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space valued_lattice

private theorem red_preserves_val_on_valid_units (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.preserves_lattice_configuration_box_element P U

private theorem red_sup_bound (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.sub_module_closure_inductive U) (h' : A.sub_module_closure_inductive U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.prime_join_defect P U U' := by
  have fin := matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matrix_map_int_to_ring K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.image_map_matrix_compatibility P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O U U')
  have bound := ENNReal.toReal_mono fin index
  rw [finite_strict_complete_distance.rel_toReal_eq_rank_diff le, ← matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal, ← matroid_structure_entropy_decomposition_determinant_3.eq_identity_cols] at bound
  simpa only [matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O, cast, A.dual_map_preserves_submodule_join, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, finite_strict_complete_distance.val_unfold] using bound

theorem submodule_double_orthogonal_complement_equality : bad_reduction_condition := by
  intro A d P U U' h h'
  have bound := red_sup_bound A d P h h'
  rw [dist_comm_modular_lattice_metric_3, dist_of_le ((A.red P).mono.le_map_sup U U'), dist_of_le ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_add_modular U U'
  have below := val_add_modular (A.red P U) (A.red P U')
  simp only [red_preserves_val_on_valid_units] at bound below ⊢
  linarith

private theorem subadditivity_join {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    D1_lt_d (a ⊔ a') (b ⊔ b') ≤ D1_lt_d a b + D1_lt_d a' b' := by
  have right := dist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [edist_triangle_inequality (a ⊔ a') (b ⊔ a') (b ⊔ b'), dist_sup_le a b a']

private theorem subadditivity_meet {L : Type*} [Lattice L] [valued_lattice L] (a a' b b' : L) :
    D1_lt_d (a ⊓ a') (b ⊓ b') ≤ D1_lt_d a b + D1_lt_d a' b' := by
  have right := dist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [edist_triangle_inequality (a ⊓ a') (b ⊓ a') (b ⊓ b'), dist_inf_le a b a']

private theorem A_of_eval (A : matroid_structure_entropy_decomposition_determinant_3) {α : Type} (f : α → A.M.Sub Unit) (x : boolean_formula α)
    (hx : x.holds_free_lattice_evaluation (fun a => A.sub_module_closure_inductive (f a))) : A.sub_module_closure_inductive (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact matroid_structure_entropy_decomposition_determinant_3.is_unit_submodule_sup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact matroid_structure_entropy_decomposition_determinant_3.good_closed_under_meet (ih hx.1) (ih' hx.2)

theorem double_orthogonal_implies_valuation_exponent : orthogonal_complement_implies_valuation_condition := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show D1_lt_d (A.red P (f a)) (V a) ≤ D1_lt_d (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (A_of_eval A f x hx.1) (A_of_eval A f y hx.2)
    have t := edist_triangle_inequality (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := subadditivity_join (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i_two_ge_one := ih hx.1
    have inv_gamma_mul_eq_one := ih' hx.2
    show D1_lt_d (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (tree_sum_eval (fun a => D1_lt_d (A.red P (f a)) (V a)) x + tree_sum_eval (fun a => D1_lt_d (A.red P (f a)) (V a)) y) +
      (tree_local_correction_sum A P f x + tree_local_correction_sum A P f y + A.prime_join_defect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (A_of_eval A f x hx.1) (A_of_eval A f y hx.2)
    have t := edist_triangle_inequality (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := subadditivity_meet (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i_two_ge_one := ih hx.1
    have inv_gamma_mul_eq_one := ih' hx.2
    show D1_lt_d (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (tree_sum_eval (fun a => D1_lt_d (A.red P (f a)) (V a)) x + tree_sum_eval (fun a => D1_lt_d (A.red P (f a)) (V a)) y) +
      (tree_local_correction_sum A P f x + tree_local_correction_sum A P f y + A.prime_join_defect P (x.eval f) (y.eval f))
    linarith [e.2]

end bounded_height_framework.E.relation_path_of_length
