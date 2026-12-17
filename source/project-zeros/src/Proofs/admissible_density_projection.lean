module
public import Proofs.ball_truncation_lattice
public import Proofs.empty_module_13
import Proofs.probabilistic_independence_bounds_4
import Proofs.projection_orth_decomp
import Proofs.riemann_sum_norm_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3}

abbrev good_curve_structure (d : entropy_structure A) (C : ℝ) : Prop := d.good_curve_structure C

structure IsRat (d : entropy_structure A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.finite_step_range_condition y
  mean : y.step_mean = 0
  range : step_function_threshold_probabilistic_independence_bounds y R
  ht : d.D y ≤ B

theorem admissible_representation_dense (A : matroid_structure_entropy_decomposition_determinant_3) : A.toadmissible_structure_entropy_decomposition_determinant.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall fun S ε hε => A.dense ι S ε hε,
    ⟨2, by norm_num, by norm_num⟩⟩

instance : A.toadmissible_structure_entropy_decomposition_determinant.IsDense := admissible_representation_dense A

theorem submodule_index_one (A : matroid_structure_entropy_decomposition_determinant_3) : top_val (A.M.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans A.mass

theorem projection_commutes_with_smul_probabilistic_independence_bounds_3 (P) (g : equiv_relabeling_as_monodromy_matrix) (y : A.M.F) : A.field_map P (g • y) = g • A.field_map P y :=
  matroid_structure_entropy_decomposition_determinant_3.restriction_commutes_with_map P g y

theorem restriction_preserves_invariants (P) (y : A.M.F) : (A.field_map P y).step_mean = y.step_mean ∧ norm_from_origin (A.field_map P y) = norm_from_origin y :=
  ⟨matroid_structure_entropy_decomposition_determinant_3.restriction_preserves_invariants P y, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P y⟩

theorem restriction_is_contraction (P) (y z : A.M.F) : dist (A.field_map P y) (A.field_map P z) ≤ dist y z := by
  simpa using (matroid_structure_entropy_decomposition_determinant_3.restriction_is_contraction P).dist_le_mul y z

theorem field_ext_map_preserves_and (P) {y : A.M.F} {δ R : ℝ} :
    (step_function_threshold_probabilistic_independence_bounds y R → step_function_threshold_probabilistic_independence_bounds (A.field_map P y) R) ∧ (step_function_periodic_bounded y δ R → step_function_periodic_bounded (A.field_map P y) δ R) :=
  order_iso_preserves_truncation_and (A.red P) (A.preserves_lattice_configuration_box_element P) (A.red_preserves_top_submodule_elimination_and_entropy_4 P)

theorem projection_commutes_with_local_section (P) {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) :
    A.field_map P (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) = kernel_quotient_path_construction (A.res P) Z :=
  matroid_structure_entropy_decomposition_determinant_3.commutes_with_F P (kernel_quotient_valid h)

theorem projection_commutes_with_finset_section (P) (I : Finset pair_index_type_entropy_decomposition_determinant) : A.field_map P (indexed_module_construction A.toadmissible_structure_entropy_decomposition_determinant I) = indexed_module_construction (A.res P) I :=
  matroid_structure_entropy_decomposition_determinant_3.commutes_with_F P (top_level_finset_satisfies_property I)

theorem exists_finite_support_decomposition {y : A.M.F} (h : A.finite_step_range_condition y) : ∃ I, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y := by
  obtain ⟨I, hI⟩ := h.exists_index_set
  refine ⟨I, fun g I' hg hd => step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)⟩
  exact matroid_structure_entropy_decomposition_determinant_4.Hom.hom_eq_of_agree_on_spanning_set _ (ψ := matroid_structure_entropy_decomposition_determinant_4.Hom.pred_dom_toNNReal _)
    (fun U hU => act_fixes_disjoint_membership hg hd.symm hU) (hI I le_rfl a)

theorem zero_norm_implies_special_property {y : A.M.F} (h : y.step_mean = 0) : is_nonpositive_on_special_set y := fun p hp => by
  have e := step_function_structure_entropy_decomposition_determinant.proj_mul_sub (submodule_index_one A) y p
  rw [A.invariant_element_is_zero p hp, inner_zero_right_normed_cone_structure_3, h, zero_mul] at e
  linarith

variable {d : entropy_structure A} {C : ℝ}
private theorem d_invariant_under (y : A.M.F) (c : ℝ) : d.D (y.translate_step c) = d.D y := by
  simpa using d.degree_smul_scaling_height_and_prime_bounds_3 1 c y

private theorem norm_bound_by_distance_to_zero_norm (w y : A.M.F) (hy : y.step_mean = 0) : |w.step_mean| ≤ dist w y := by
  have e := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps (submodule_index_one A) w y
  rw [hy, sub_zero] at e
  exact abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist w.is_rat_of y.is_rat_of)]) dist_nonneg)

namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩

theorem zero_2 (hA : good_curve_structure d C) : IsRat d 0 0 0 := by
  have e := step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous 0 (0 : A.M.F)
  rw [normed_smul_metric_space.zero_smul'] at e
  refine ⟨matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.zero_2, by simpa using e, ⟨?_, fun a ha => ?_⟩, d.diameter_of_zero_is_zero.le⟩ <;>
    simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, *]

theorem g (hA : good_curve_structure d C) (h : IsRat d y R B) (g : equiv_relabeling_as_monodromy_matrix) : IsRat d (g • y) R B :=
  ⟨h.fin.cyclic_permutation g, (A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2 g y).trans h.mean,
    (smul_preserves_truncation_and (δ := 0) g).1 h.range, (d.degree_invariant_under_torsor g h.fin).trans_le h.ht⟩

theorem smul (hA : good_curve_structure d C) (h : IsRat d y R B) (c : ℝ≥0) :
    IsRat d (c • y) (c * R) (c * B) := by
  refine ⟨h.fin.smul c, by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h.mean, mul_zero], h.range.smul c, ?_⟩
  simpa using mul_le_mul_of_nonneg_left h.ht c.2 |>.trans_eq' (d.degree_smul_scaling_height_and_prime_bounds_3 c 0 y).symm

theorem is_rat_of (hA : good_curve_structure d C) (h : A.finite_step_range_condition y) (hR : step_function_threshold_probabilistic_independence_bounds y R) :
    IsRat d y.is_rat_of (R + |y.step_mean|) (d.D y) :=
  ⟨h.translate_step _, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_index_one A) y,
    by have e := hR.translate_step (-y.step_mean); rwa [abs_neg] at e, (d_invariant_under y _).le⟩

theorem is_rat_trunc (hA : good_curve_structure d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.is_rat_trunc a).is_rat_of (a + |(y.is_rat_trunc a).step_mean|) B :=
  ⟨(h.fin.is_rat_trunc a).translate_step _, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_index_one A) _,
    by have e := (trunc_satisfies_truncation_predicate a y).translate_step (-(y.is_rat_trunc a).step_mean); rwa [abs_neg] at e,
    (d_invariant_under _ _).trans_le ((d.degree_truncation_bound_height_and_prime_bounds_3 h.fin a).trans h.ht)⟩

theorem quantize_step (hA : good_curve_structure d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ)
    (hR : R + 2 * δ ≤ R') :
    ∃ w, A.finite_step_range_condition w ∧ step_function_periodic_bounded w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧
      |w.step_mean| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_depth_n_exact_extension h.fin hδ
  have hm := submodule_index_one A
  have st : ∀ a, ((y.quantize_step δ θ hδ).translate_step (-θ)).step a =
    y.step (θ + δ * ⌈a / δ⌉) := by simp
  have hl := Int.ceil_lt_add_one (-R' / δ)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at hl
  have d₁ := step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_3 hm (y.quantize_step δ θ hδ) (-θ)
  have d₂ := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (θ := θ) hδ y
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at d₂
  rw [abs_neg, abs_of_nonneg hθ.1] at d₁
  have Z_satisfies_relation := (dist_triangle _ _ y).trans (add_le_add d₁.le d₂)
  refine ⟨_, (h.fin.quantize_step θ hδ).translate_step _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    (d_invariant_under _ _).trans_le (hD.trans h.ht), by linarith [hθ.2],
    (norm_bound_by_distance_to_zero_norm _ y h.mean).trans (by linarith [hθ.2])⟩
  · rw [st, st, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · exact (st _).trans (top_unique (h.range.1 ▸ y.anti (by linarith [hθ.2])))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (st a).trans (h.range.2 _ (by linarith [hθ.1]))

end IsRat
theorem step_decomposition_degree_sum (hA : good_curve_structure d C) {z : A.M.F} (h : A.finite_step_range_condition z) {ϑ : ℝ} (h_threshold_pos : 0 < ϑ) {r : ℕ}
    (hz : step_function_periodic_bounded z ϑ (r * ϑ)) :
    (∀ a, A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.of_submodule (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (step_function_structure_entropy_decomposition_determinant.of_submodule (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.of_submodule (h.2 a), ?_⟩
  simp only [entropy_structure.degree_of_dual_neg, Finset.sum_neg_distrib, mul_neg]
  rw [entropy_structure.D, (show step_function_is_staircase z ϑ (r * ϑ) from ⟨hz.1, hz.2⟩).integral_equals_finite_sum h_threshold_pos d.deg d.degree_bot_eq_zero_height_and_prime_bounds_2
    d.degree_top_eq_zero_height_and_prime_bounds_2 le_rfl, neg_inj]
  congr 1
  refine Finset.sum_bij (fun v _ => ((v : ℕ) : ℤ) + 1 - r) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) (fun v _ => by push_cast; ring_nf) <;> (try simp only [Finset.mem_Ioc] at *)
  · omega
  · exact Fin.ext (by omega)
  · exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩

theorem product_approximation_with_prime_weights (hA : good_curve_structure d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B)
    (hz : IsRat d z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.finite_step_range_condition (y' ⊞₂ z') ∧
      step_function_threshold_probabilistic_independence_bounds (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes,
        ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.field_map P (y' ⊞₂ z')) (A.field_map P y' ⊞₂ A.field_map P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.field_map P y') (A.field_map P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', successor_x, my, dyadic_divisibility, vanishing_on_invertible_R_matrices, -⟩ := hy.quantize_step hA hδ le_rfl
  obtain ⟨z', cubic_polynomial_log_height_main_inequality, substitution_preserves_property, h_structure, decode_integer_from_nat, -⟩ := hz.quantize_step hA hδ le_rfl
  have h_step_staircase : step_function_is_staircase y' δ S := ⟨my.1, my.2.mono hR⟩
  have height_bound_with_degree_condition : step_function_is_staircase z' δ S := ⟨substitution_preserves_property.1, substitution_preserves_property.2.mono hR'⟩
  have r_nonneg := hy.range.ball_radius_nonneg_probabilistic_independence_bounds_3 (submodule_index_one A)
  have box := hA.box y' z' δ S hδ (by linarith) successor_x cubic_polynomial_log_height_main_inequality h_step_staircase height_bound_with_degree_condition
  have hS : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have nonvanishing_log_representation := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hS).trans
    (sub_le_self _ one_pos.le)) (mul_nonneg hA.nonneg (by linarith : 0 ≤ S))
  have col := fun ℓ : Nat.Primes =>
    mul_nonneg (Real.log_natCast_nonneg ℓ) (matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 ℓ y' z')
  have hT := fun T => (d.log_weighted_summable hδ successor_x cubic_polynomial_log_height_main_inequality h_step_staircase height_bound_with_degree_condition).sum_le_tsum T fun ℓ _ => col ℓ
  have h0 := hT ∅
  rw [Finset.sum_empty] at h0
  simp only [entropy_structure.joint_deficiency] at box
  refine ⟨y', z', fun P => A.Sub_scaled P y' z', vanishing_on_invertible_R_matrices, decode_integer_from_nat, successor_x.box cubic_polynomial_log_height_main_inequality, (my.2.box substitution_preserves_property.2).mono (by linarith),
    by linarith, fun P => matroid_structure_entropy_decomposition_determinant_3.nonneg_three_step_matrix_construction_2 P _ _, fun T => ?_, fun P => ?_⟩
  · simp only [mul_comm (A.Sub_scaled _ y' z')]
    linarith [hT T, d.nonneg_D_when_N_zero (successor_x.box cubic_polynomial_log_height_main_inequality)]
  · obtain ⟨h₁, h₂⟩ := d.projection_distance_and_join_bound hδ successor_x cubic_polynomial_log_height_main_inequality h_step_staircase height_bound_with_degree_condition P
    refine ⟨h₁, ?_⟩
    rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
