module
public import Proofs.entropy_shift_valuation
import Proofs.gaussian_expectation_scaling
import Proofs.measure_convergence_supremum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open katet_metric_space

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_x N → Prop} {f : functional_on_states_type N}

theorem ring_like_structure_on_relation.cross_rel_distance_via_shifted_points (T : ring_like_structure_on_relation) (F G : T.X) (r : ℝ) :
    chain_of_boxes.cross_rel F G r = (T.rel F.pt.1 (T.nat_poly_bound_growth_bound_predicates (-r) G.pt.1)).toReal := by
  rw [T.h_power_shift, neg_neg, admissible_lattice_structure_entropy_decomposition_determinant_3.rel_eq_ofReal_rel]
  exact (ENNReal.toReal_ofReal (sub_nonneg.2 (valued_lattice.strict.monotone inf_le_left))).symm

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f) (hQ : closed_property Q) (hf : entropy_admissibility Q f) (hp : additive_on_segments Q f) {x x' : path_x N} {I
    : Finset N}
include hf hp

theorem rel_eq_for_related_points (hx : Q x) (hx' : Q x') (h : path_x.comparable_admissible_path_inner_product I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.nat_poly_bound_growth_bound_predicates (-ϑ) (R.U x'))).toReal = gaussian_truncated_expectation (path_x.distance_x I x x') ϑ := by
  rw [R.rel_toReal_shifted hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem dist_low_eq_up (hx : Q x) (hx' : Q x') (h : path_x.comparable_admissible_path_inner_product I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = path_x.distance_x I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussian_truncated_expectation 1 r) := by
  have d0 : 0 ≤ path_x.distance_x I x x' := Real.sqrt_nonneg _
  have hd : path_x.distance_x I x' x = path_x.distance_x I x x' := by
    unfold path_x.distance_x; congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
  have cross_rel : ∀ r, n.cross_rel n' r + n'.cross_rel n r = 2 * gaussian_truncated_expectation (path_x.distance_x I x x') r := fun r => by
    rw [R.T.cross_rel_distance_via_shifted_points, R.T.cross_rel_distance_via_shifted_points, e, e', R.rel_eq_for_related_points hf hp hx hx' h, R.rel_eq_for_related_points hf hp hx'
        hx h.symm,
      hd, two_mul]
  rw [← Real.sqrt_sq d0, ← Real.sqrt_mul (sq_nonneg _)]
  change √(2 * ∫ r in Set.Ioi (0 : ℝ), (n.cross_rel n' r + n'.cross_rel n r)) = _
  simp_rw [cross_rel]
  rw [MeasureTheory.integral_const_mul, expected_positive_part_integral_scaling d0]
  congr 1
  ring

include hQ
theorem relation_to_real_equals_gaussian_truncated_expectation (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.nat_poly_bound_growth_bound_predicates c (R.U x)) (R.T.nat_poly_bound_growth_bound_predicates φ R.T.o)).toReal = gaussian_truncated_expectation x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.nat_poly_bound_growth_bound_predicates φ R.T.o = R.T.nat_poly_bound_growth_bound_predicates c (R.T.nat_poly_bound_growth_bound_predicates (-(c - φ)) (R.U path_x.integrable_zero_2)) := by
    rw [← ring_like_structure_on_relation.add_apply_2 _ _ o, R.U_zero]; congr 1; ring
  rw [e, ring_like_structure_on_relation.rel_scaled_by_t _ (R.mem x hx) (R.T.power_in_span _ _ o), R.rel_eq_for_related_points hf hp hx hQ.zero
      hI.is_admissible_implies_is_equivalent,
    hI.inner_self_zero]

private theorem geodesic_interpolation_convex_geometry_busemann_3 (hx : Q x) {ξ index_map_2 : ℝ} (h₀ : 0 < index_map_2) (le : index_map_2 ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.scaling ξ)) (e' : n'.pt.1 = R.U (x.scaling index_map_2)) : n' = to_transfer_data chain_of_boxes.o n (index_map_2 / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have o : (chain_of_boxes.o : R.T.X).pt.1 = R.U path_x.integrable_zero_2 := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id _).trans R.U_zero.symm
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.scaling y) →
      dist chain_of_boxes.o m = y * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussian_truncated_expectation 1
          r) := fun hy em => by
    rw [dist_comm, R.dist_low_eq_up hf hp (hQ.scale hx hy) hQ.zero (hI.scaling hy).is_admissible_implies_is_equivalent em o,
      (hI.scaling hy).inner_self_zero, (hQ.plus hx).norm_smul_admissible_path_inner_product_3 hy]
  refine katet_metric_space.geodesic_uniqueness ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩ ?_ ?_
  · rw [d h₀ e', d hξ e]; field_simp; rfl
  · rw [R.dist_low_eq_up hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.of_positive_scalars h₀ hξ) e' e,
      hI.inner_smul_smul_admissible_path_inner_product h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
    field_simp; ring_nf; rfl

theorem infimum_monotonicity (hx : Q x) {ξ index_map_2 : ℝ} (h₀ : 0 < index_map_2) (le : index_map_2 ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.nat_poly_bound_growth_bound_predicates (ξ * β) (R.U (x.scaling ξ)) ≤ R.T.nat_poly_bound_growth_bound_predicates (index_map_2 * β) (R.U (x.scaling index_map_2)) := by
  have hξ := h₀.trans_le le
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have mU := R.mem _ (hQ.scale hx hξ)
  have pt := fun {y} (hy : Q y) =>
    R.existence_zero_point hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have lub :=
    (chain_of_boxes.convex_combination_is_lub chain_of_boxes.o n ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.geodesic_interpolation_convex_geometry_busemann_3 hQ hf hp hx h₀ le e e'] at lub
  have c : ∀ a (A : R.T.L Unit), ((shifted_valued_lattice.shift a A : R.T.L Unit) : R.T.Sub
      Unit) = R.T.nat_poly_bound_growth_bound_predicates (-a) A :=
    fun a A => by rw [R.T.h_power_shift, neg_neg]; rfl
  dsimp only at lub
  have key := Subtype.coe_le_coe.2 lub
  rw [Sublattice.coe_inf, c, c, e, e', show (chain_of_boxes.o : R.T.X).pt.1 = R.T.o from matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id _,
    show index_map_2 / ξ * (ξ * β) = index_map_2 * β by field_simp,
    show -(-(1 - index_map_2 / ξ) * (ξ * β)) = (ξ - index_map_2) * β by field_simp] at key
  have o' := R.T.power_in_span (-(index_map_2 * β)) _ o
  have h_power_in_span := R.T.power_in_span ((ξ - index_map_2) * β) _ mU
  have := (ring_like_structure_on_relation.strict_mono_iff (index_map_2 * β) ((R.T.C Unit).inf_mem o' h_power_in_span) (R.mem _ (hQ.scale hx h₀))).2 key
  rwa [ring_like_structure_on_relation.inf_shift_lift_convexity _ o' h_power_in_span, ← ring_like_structure_on_relation.add_apply_2 _ _ o, ← ring_like_structure_on_relation.add_apply_2 _ _ mU, add_neg_cancel,
      ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity o,
    show index_map_2 * β + (ξ - index_map_2) * β = ξ * β by ring] at this

theorem relation_difference_equals_gaussian_truncated_expectation_difference (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.cross_rel (R.T.o ⊓ R.T.nat_poly_bound_growth_bound_predicates c (R.U x)) φ = gaussian_truncated_expectation x.norm (c - φ) - gaussian_truncated_expectation x.norm c := by
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have h0 := R.relation_to_real_equals_gaussian_truncated_expectation hQ hf hp hx c 0
  rw [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity o, sub_zero] at h0
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id R.T.o, ring_like_structure_on_relation.measure_pow_inf_sub_rel_diff (R.T.power_in_span _ _ (R.mem x hx)) hφ, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id,
    R.relation_to_real_equals_gaussian_truncated_expectation hQ hf hp hx, h0]
end valuation_data_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
