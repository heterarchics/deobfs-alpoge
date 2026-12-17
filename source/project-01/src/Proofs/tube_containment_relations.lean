module

public import Proofs.tangent_cover_integrability
import Proofs.gaussian_truncated_expectation
import Proofs.artin_hasse_coefficients

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open katet_metric_space

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_2 N → Prop} {f : functional_on_states_type N}

theorem ring_like_structure_on_relation.rel_symmetry_via_negation (T : ring_like_structure_on_relation) (F G : T.X) (r : ℝ) :
    chain_of_boxes.cross_rel F G r = (T.rel F.pt.1 (T.power_sum_product_bound (-r) G.pt.1)).toReal := by
  rw [ring_like_structure_on_relation.rel_toReal F.pt.2 (ring_like_structure_on_relation.eval_of_le_member_in_le _ G.pt.2), chain_of_boxes.cross_rel, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, T.h_power_shift, neg_neg]
  rfl

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f) (hQ : closed_property Q) (hf : entropy_admissibility Q f) (hp : additive_on_segments Q f) {x x' : path_2 N} {I : Finset N}
include hf hp

theorem rel_eq_for_related_points (hx : Q x) (hx' : Q x') (h : path_2.comparable_admissible_path_inner_product I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.power_sum_product_bound (-ϑ) (R.U x'))).toReal = gaussian_truncated_expectation (path_2.distance_x I x x') ϑ := by
  rw [R.rel_toReal_equals_f_minus_theta hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem lift_dist_eq_dist (hx : Q x) (hx' : Q x') (h : path_2.comparable_admissible_path_inner_product I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = path_2.distance_x I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussian_truncated_expectation 1 r) := by
  have comm : path_2.distance_x I x' x = path_2.distance_x I x x' := by simp only [path_2.distance_x, sub_sq_comm]
  have hd : 0 ≤ path_2.distance_x I x x' := Real.sqrt_nonneg _
  simp only [chain_of_boxes.dist_integral_formula, ring_like_structure_on_relation.rel_symmetry_via_negation, e, e', R.rel_eq_for_related_points hf hp hx hx' h, R.rel_eq_for_related_points hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, integral_scaling_quadratic hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem rel_norm_angle_difference (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.power_sum_product_bound c (R.U x)) (R.T.power_sum_product_bound φ R.T.o)).toReal = gaussian_truncated_expectation x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.norm_eq_of_orthogonal_basis, ← R.rel_eq_for_related_points hf hp hx hQ.zero hI.relation_to_default_element,
    ← ring_like_structure_on_relation.rel_scaled_by_t c (R.mem x hx) (R.T.power_in_span _ _ ho), ← ring_like_structure_on_relation.sum_le_exp_ge_two _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem point_scaling_relation (hx : Q x) {ξ index_map_x : ℝ} (h₀ : 0 < index_map_x) (le : index_map_x ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.loc_scale ξ)) (e' : n'.pt.1 = R.U (x.loc_scale index_map_x)) : n' = holds_commutation_under_algebra_map chain_of_boxes.o n (index_map_x / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have shift_odd_indexed_linear_map : (chain_of_boxes.o : R.T.X).pt.1 = R.U path_2.zero_2 := (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.loc_scale η)),
      dist chain_of_boxes.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussian_truncated_expectation 1 r) := fun hη _ em => by
    rw [dist_comm, R.lift_dist_eq_dist hf hp (hQ.scale hx hη) hQ.zero (hI.loc_scale hη).relation_to_default_element em shift_odd_indexed_linear_map,
      (hI.loc_scale hη).norm_eq_of_orthogonal_basis, (hQ.plus hx).norm_smul_admissible_path_inner_product_2 hη]
  refine geodesic_uniqueness ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.lift_dist_eq_dist hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.scaling_preserves_relation_admissible_path_inner_product h₀ hξ) e' e, hI.inner_smul_same_element h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem monotone_tube_containment (hx : Q x) {ξ index_map_x : ℝ} (h₀ : 0 < index_map_x) (le : index_map_x ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.power_sum_product_bound (ξ * β) (R.U (x.loc_scale ξ)) ≤ R.T.power_sum_product_bound (index_map_x * β) (R.U (x.loc_scale index_map_x)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.existence_of_zero_tangent_under_bound hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (chain_of_boxes.inter_is_lub_of_shifts chain_of_boxes.o n (τ := index_map_x / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.point_scaling_relation hQ hf hp hx h₀ le e e'] at term
  have prepend_relation := (shifted_valued_lattice.shift (-(index_map_x * β))).monotone term
  rw [OrderIso.map_inf, ← shifted_valued_lattice.shift_add, ← shifted_valued_lattice.shift_add,
    show -(index_map_x * β) + index_map_x / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(index_map_x * β) + -(1 - index_map_x / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, shifted_valued_lattice.shift_zero_is_id] at prepend_relation
  rw [← e, ← e', R.T.h_power_shift, R.T.h_power_shift, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id R.T.o]
  exact prepend_relation

theorem tube_difference_identity (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.cross_rel (R.T.o ⊓ R.T.power_sum_product_bound c (R.U x)) φ = gaussian_truncated_expectation x.norm (c - φ) - gaussian_truncated_expectation x.norm c := by
  have e := ring_like_structure_on_relation.artin_hasse_coeff_meet_difference (R.T.power_in_span c _ (R.mem x hx)) hφ
  have e₀ := R.rel_norm_angle_difference hQ hf hp hx c 0
  rw [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, R.rel_norm_angle_difference hQ hf hp hx, e₀] at e
end valuation_data_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
