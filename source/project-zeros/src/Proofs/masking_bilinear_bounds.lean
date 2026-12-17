module

public import Proofs.height_function_structure
public import Proofs.zero_locus_retraction
public import Proofs.cone_group_actions
public import Proofs.lattice_lift_preimage
public import Proofs.ext_galois_module_lifting
public import Proofs.permutation_renaming_unpair
import Proofs.rat_integral_functional

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.masking_structure_bilinear_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem F_map_idempotent (h : masking_structure L) {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) : (h.W.F x).is_rat_of = h.W.F x := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, (h.W.F_d_vanishes hx).1, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]

private theorem bilinear_form_dist_bound_masking_structure_bilinear_bounds (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product)
    (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.W.F x) (h.W.F x')) (n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hn : (h.pair_equiv_fin_mul p).lub_value n = 0)
    (ξ : ℝ≥0) (hξ : ξ ≠ 0) :
    (ξ : ℝ) * ((h.pair_equiv_fin_mul p).b (h.W.F x) n + (h.pair_equiv_fin_mul p).b (h.W.F x') n) ≤ dist n filtration_data_field_galois_approximation.o ^ 2 := by
  set y := h.W.F x with hy
  set y' := h.W.F x' with hy'
  have xi_ne_zero : (0 : ℝ) < ξ := lt_of_le_of_ne ξ.2 (fun e => hξ (NNReal.coe_eq_zero.mp e.symm))
  obtain ⟨hr, -, hd⟩ := antipodal_properties (show y ⊞₂ y' = 0 from h_le_two_s_minus_t)
  have hxs : (x.scaling ξ).is_admissible_path_admissible_path_inner_product := is_entropy_decomposition_determinant_3.scale hx xi_ne_zero
  have hxs' : (x'.scaling ξ).is_admissible_path_admissible_path_inner_product := is_entropy_decomposition_determinant_3.scale hx' xi_ne_zero
  have hs : h.W.F (x.scaling ξ) = ξ • y := h.W.scale ξ x hξ hx
  have hs' : h.W.F (x'.scaling ξ) = ξ • y' := h.W.scale ξ x' hξ hx'
  have iso := h.pl_preserves_distance p hxs hxs'
  rw [F_map_idempotent h hxs, F_map_idempotent h hxs', hs, hs', normed_smul_metric_space.dist_smul_nnreal, hd] at iso
  have hc : (ξ • y).is_rat_of = ξ • y := by rw [← hs]; exact F_map_idempotent h hxs
  have hc' : (ξ • y').is_rat_of = ξ • y' := by rw [← hs']; exact F_map_idempotent h hxs'
  have B := ((h.pair_equiv_fin_mul p).inner_product_and_distance_inequality (ξ • y) (ξ • y)).2 n hn
  have B' := ((h.pair_equiv_fin_mul p).inner_product_and_distance_inequality (ξ • y') (ξ • y')).2 n hn
  rw [hc, norm_smul_nnreal] at B
  rw [hc', norm_smul_nnreal, hr] at B'
  have e := (h.pair_equiv_fin_mul p).b_scales_linearly ξ 0 y n
  have e' := (h.pair_equiv_fin_mul p).b_scales_linearly ξ 0 y' n
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at e e'
  rw [e] at B
  rw [e'] at B'
  have partial_unit_update := dist_triangle_left ((h.pair_equiv_fin_mul p).base_point (ξ • y)) ((h.pair_equiv_fin_mul p).base_point (ξ • y')) n
  rw [iso] at partial_unit_update
  have hr0 : 0 ≤ norm_from_origin y := norm_nonneg_normed_cone_structure_3 y
  have ha := dist_nonneg (x := n) (y := (h.pair_equiv_fin_mul p).base_point (ξ • y))
  have hb := dist_nonneg (x := n) (y := (h.pair_equiv_fin_mul p).base_point (ξ • y'))
  nlinarith [sq_nonneg (dist n ((h.pair_equiv_fin_mul p).base_point (ξ • y)) - dist n ((h.pair_equiv_fin_mul p).base_point (ξ • y'))),
    mul_nonneg xi_ne_zero.le hr0, mul_le_mul partial_unit_update partial_unit_update (by positivity) (by positivity)]

theorem bilinear_form_sum_nonpositive_masking_structure_bilinear_bounds (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product)
    (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.W.F x) (h.W.F x')) (n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (hn : (h.pair_equiv_fin_mul p).lub_value n = 0) :
    (h.pair_equiv_fin_mul p).b (h.W.F x) n + (h.pair_equiv_fin_mul p).b (h.W.F x') n ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  set s := (h.pair_equiv_fin_mul p).b (h.W.F x) n + (h.pair_equiv_fin_mul p).b (h.W.F x') n with h_sigma_over_sqrt_m
  set N := dist n filtration_data_field_galois_approximation.o ^ 2 with hN
  have valuation_bound_submodule_2 : 0 ≤ N := sq_nonneg _
  set ξ : ℝ≥0 := ⟨(N + 1) / s, by positivity⟩ with h_xi_def
  have hξ : ξ ≠ 0 := by
    intro e
    have : ((N + 1) / s : ℝ) = 0 := congrArg NNReal.toReal e
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1 <;> linarith
  have key := bilinear_form_dist_bound_masking_structure_bilinear_bounds h p hx hx' h_le_two_s_minus_t n hn ξ hξ
  have : (ξ : ℝ) * s = N + 1 := by
    show (N + 1) / s * s = N + 1
    field_simp
  linarith

end spectral_character_approximation.matroid_extension.masking_structure_bilinear_bounds
