module

public import Proofs.bounded_admissible_set
public import Proofs.norm_group_action_props
public import Proofs.potential_path_integral
public import Proofs.step_threshold_bounds
public import Proofs.support_decomposition_orth

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace mirror_pair_structure

theorem single_step (U : mirror_pair_structure h p ℓ A ρ o) (hρ : 1 ≤ ρ) {γ : ℝ}
    (hγ : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ perturbed_pair_set h.toExt ℓ o → ∀ z w : h.W.M.F, choice_admissibility h.toExt ρ z →
      choice_admissibility h.toExt ρ w → approximable_by_cones h.toExt {y} {z, w} → ∀ o' : ℝ, 0 ≤ o' → approximable_within_error h.toExt ρ o' w →
        inner_product_form (U.s.constructed_extension_data.residual_map (y ⊞₂ z)) (U.s.constructed_extension_data.residual_map w) ≤ inner_product_form (U.s.constructed_extension_data.residual_map z) (U.s.constructed_extension_data.residual_map w) + γ + 3 * ρ * o' := by
  intro y u h_y_le_u_sq z w hz hw hap o' ho' place_log_norm_eq
  have h_initial := h_y_le_u_sq
  obtain ⟨h_valued_nonzero, -, i, g, h_extract, -⟩ := h_initial
  have hy0 : y.step_mean = 0 := h_valued_nonzero
  have hyg : dist y (g • (ℓ i).1) ≤ o := h_extract
  have hθ : 0 < U.θ := U.h_theta_pos
  have hmM : top_val (h.W.M.Sub Unit) = 1 := U.s.constructed_extension_data.pair_equiv_fin_mul.sub_unit_trivial
  have hΛ : U.s.def_height_bounds_and_constructions_3 ∈ (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).reachable_set_iterate (bounded_admissible_set h.toExt U.r') U.s.def_height_bounds_and_constructions_3 2 := by
    simp [retraction_structure.reachable_set_iterate]
  have he : 0 ≤ U.e := by
    have := U.u_range_countable.degree_difference_bound _ hΛ _ (U.mem i).1
    simpa only [retraction_structure.defect_term, sub_self] using this
  have hε : 0 ≤ U.ε := (abs_nonneg _).trans (U.u_range_countable.b_shift_bound _ hΛ _ (U.mem i).2.2.2)
  have hr : 0 ≤ U.r := (norm_nonneg_normed_cone_structure_3 _).trans (U.tree_weight_function.1 _ (U.mem i).1).2
  have hκ := U.kappa_nonneg
  have ht : (0 : ℝ) < U.t := by exact_mod_cast U.good_regime_t_positive
  have hpos : 0 < ρ + U.θ := by linarith
  have kernel_nonzero_2 : ρ + U.θ ≠ 0 := hpos.ne'
  set B : ℝ := (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) with hB
  have hB0 : 0 ≤ B := by
    have t1 : 0 ≤ (ρ + U.θ + U.r) ^ 2 / (2 * U.t) := by positivity
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : 0 ≤ 5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by linarith) _)
    have height_decrease_and_nor_bound_conclusion : 0 ≤ (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hB]; linarith
  have h_sub_ne_zero : 0 ≤ 9 * U.θ * (ρ + U.θ + 1) := mul_nonneg (mul_nonneg (by norm_num) hθ.le) (by linarith)
  set c : ℝ := B + 9 * U.θ * (ρ + U.θ + 1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  try rw [← hB] at hγ
  clear_value c B
  have hny : norm_from_origin y ≤ ρ + U.θ := by
    have h1 : norm_from_origin y ≤ dist y (g • (ℓ i).1) + norm_from_origin (g • (ℓ i).1) := by unfold norm_from_origin; exact dist_triangle _ _ _
    have h2 : norm_from_origin (g • (ℓ i).1) = norm_from_origin (ℓ i).1 := spectral_character_approximation.dense_embedding_data.support_decomposition_orthogonality.group_action_preserves_norm_group_action_properties_3 (h := h.toExt) g _
    have h3 : norm_from_origin (ℓ i).1 ≤ dist (ℓ i).1 (U.mirror_pair_fn i).1 + norm_from_origin (U.mirror_pair_fn i).1 := by
      unfold norm_from_origin; exact dist_triangle _ _ _
    have h4 := (U.Z_satisfies_relation i).1
    have h5 := (U.norm_le i).1
    rw [dist_comm] at h4
    linarith
  set t : ℝ≥0 := ⟨ρ / (ρ + U.θ), div_nonneg (by linarith) hpos.le⟩ with t_def
  set s : ℝ≥0 := ⟨U.θ / (ρ + U.θ), div_nonneg hθ.le hpos.le⟩ with h_sigma_over_sqrt_m
  have height_one_spectrum_of_maximal : t + s = 1 := by
    apply NNReal.eq
    show ρ / (ρ + U.θ) + U.θ / (ρ + U.θ) = (1 : ℝ)
    rw [← add_div, div_self kernel_nonzero_2]
  set y' : h.W.M.F := t • y with hy'
  have h_eval_pair : y' ⊞₂ s • y = y := by rw [hy', op_smul_add, height_one_spectrum_of_maximal, one_smul]
  have hdy : dist y y' ≤ U.θ := by
    have e := dist_op_right y' (s • y)
    rw [h_eval_pair, norm_smul_nnreal] at e
    rw [dist_comm, e]
    show U.θ / (ρ + U.θ) * norm_from_origin y ≤ U.θ
    calc U.θ / (ρ + U.θ) * norm_from_origin y ≤ U.θ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg hθ.le hpos.le)
      _ = U.θ := by field_simp
  have h_pow_le_iff : norm_from_origin y' ≤ ρ := by
    rw [hy', norm_smul_nnreal]
    show ρ / (ρ + U.θ) * norm_from_origin y ≤ ρ
    calc ρ / (ρ + U.θ) * norm_from_origin y ≤ ρ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg (by linarith) hpos.le)
      _ = ρ := by field_simp
  set A' : ℝ≥0 := ρ.toNNReal with hA'
  have hA : (A' : ℝ) = ρ := Real.coe_toNNReal _ (by linarith)
  set bound_n_H : h.W.M.F := w.is_rat_trunc A' with h_unit_dilation
  have hwb : step_function_structure_entropy_decomposition_determinant.bounded_support_step bound_n_H ρ := by have := step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps w A'; rwa [hA] at this
  obtain ⟨z', h_z_prime, h_z_prime_2⟩ := place_log_norm_eq
  have diagonal_neg_x : dist w bound_n_H ≤ o' := (gaussian_quantile_distance_bound A' w z' (by rwa [hA])).trans h_z_prime_2
  have norm_bound_rho : norm_from_origin bound_n_H ≤ ρ := hwb.ball_bounds (by linarith) hmM.le
  have h_sieve_weight_2 : (y ⊞₂ z).step_mean = z.step_mean := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy0, hz.1, zero_add]
  have h_integral_eq_4 := potential_path_bilinear_bound.potential_path_bound U.s.constructed_extension_data (x := y ⊞₂ z) (z := z) (w := bound_n_H) (by linarith) hwb h_sieve_weight_2 hc0
    (fun a => by
      have e : bound_n_H.step a = if a ≤ -(A' : ℝ) then ⊤ else if a ≤ (A' : ℝ) then w.step a else ⊥ := rfl
      rw [e]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (potential_path_bilinear_bound.nat_cast_shift U hρ (le_of_eq (by rw [hc, hB])) y u h_y_le_u_sq z w hz hap a))
      · exact Or.inr (Or.inl rfl))
  have norm_preserved_2 : ∀ x, norm_from_origin (U.s.constructed_extension_data.residual_map x) = norm_from_origin x := fun x => (U.s.constructed_extension_data.res.restriction_preserves_invariants x).2
  have transfer_map_lipschitz : ∀ x x', dist (U.s.constructed_extension_data.residual_map x) (U.s.constructed_extension_data.residual_map x') ≤ dist x x' :=
    fun x x' => U.s.constructed_extension_data.res.dist_nonexpanding_under x x'
  have moller_column_decomposition : dist (U.s.constructed_extension_data.residual_map (y ⊞₂ z)) (U.s.constructed_extension_data.residual_map (y' ⊞₂ z)) ≤ U.θ := by
    refine (transfer_map_lipschitz _ _).trans ((op_lipschitz _ _ _ _).trans ?_)
    rw [dist_self, add_zero]; exact hdy
  have total_degree_le_n : dist (U.s.constructed_extension_data.residual_map w) (U.s.constructed_extension_data.residual_map bound_n_H) ≤ o' := (transfer_map_lipschitz _ _).trans diagonal_neg_x
  have h_norm_bound_28 : norm_from_origin (y' ⊞₂ z) ≤ 2 * ρ := by
    have hb : norm_from_origin (y' ⊞₂ z) ≤ norm_from_origin y' + norm_from_origin z := by
      have := op_lipschitz y' z 0 0
      rwa [op_zero_right] at this
    linarith [hz.2]
  have l1 := additive_combinatorics_sieve.inner_lipschitz_in_second_arg (U.s.constructed_extension_data.residual_map (y ⊞₂ z)) (U.s.constructed_extension_data.residual_map (y' ⊞₂ z)) (U.s.constructed_extension_data.residual_map w)
  have choice_q_H_pi_bound := additive_combinatorics_sieve.inner_lipschitz_in_second_arg (U.s.constructed_extension_data.residual_map w) (U.s.constructed_extension_data.residual_map bound_n_H) (U.s.constructed_extension_data.residual_map (y' ⊞₂ z))
  have choice_H_pi_plus_terms_le_2T := additive_combinatorics_sieve.inner_lipschitz_in_second_arg (U.s.constructed_extension_data.residual_map (y' ⊞₂ z)) (U.s.constructed_extension_data.residual_map (y ⊞₂ z)) (U.s.constructed_extension_data.residual_map bound_n_H)
  have le_H_plus_one_times_pi := additive_combinatorics_sieve.inner_lipschitz_in_second_arg (U.s.constructed_extension_data.residual_map bound_n_H) (U.s.constructed_extension_data.residual_map w) (U.s.constructed_extension_data.residual_map z)
  rw [norm_preserved_2] at l1 choice_q_H_pi_bound choice_H_pi_plus_terms_le_2T le_H_plus_one_times_pi
  rw [inner_symm_normed_cone_structure (U.s.constructed_extension_data.residual_map w) (U.s.constructed_extension_data.residual_map (y' ⊞₂ z)),
    inner_symm_normed_cone_structure (U.s.constructed_extension_data.residual_map bound_n_H) (U.s.constructed_extension_data.residual_map (y' ⊞₂ z))] at choice_q_H_pi_bound
  rw [inner_symm_normed_cone_structure (U.s.constructed_extension_data.residual_map bound_n_H) (U.s.constructed_extension_data.residual_map z), inner_symm_normed_cone_structure (U.s.constructed_extension_data.residual_map w) (U.s.constructed_extension_data.residual_map z)] at le_H_plus_one_times_pi
  have p1 : dist (U.s.constructed_extension_data.residual_map (y ⊞₂ z)) (U.s.constructed_extension_data.residual_map (y' ⊞₂ z)) * norm_from_origin w ≤ U.θ * ρ :=
    mul_le_mul moller_column_decomposition hw.2 (norm_nonneg_normed_cone_structure_3 _) hθ.le
  have p2 : dist (U.s.constructed_extension_data.residual_map w) (U.s.constructed_extension_data.residual_map bound_n_H) * norm_from_origin (y' ⊞₂ z) ≤ o' * (2 * ρ) :=
    mul_le_mul total_degree_le_n h_norm_bound_28 (norm_nonneg_normed_cone_structure_3 _) ho'
  have two_pow_le_ack_three : dist (U.s.constructed_extension_data.residual_map (y' ⊞₂ z)) (U.s.constructed_extension_data.residual_map (y ⊞₂ z)) * norm_from_origin bound_n_H ≤ U.θ * ρ := by
    rw [dist_comm]; exact mul_le_mul moller_column_decomposition norm_bound_rho (norm_nonneg_normed_cone_structure_3 _) hθ.le
  have primrec2_const_second : dist (U.s.constructed_extension_data.residual_map bound_n_H) (U.s.constructed_extension_data.residual_map w) * norm_from_origin z ≤ o' * ρ := by
    rw [dist_comm]; exact mul_le_mul total_degree_le_n hz.2 (norm_nonneg_normed_cone_structure_3 _) ho'
  have h_theta_rho_pos : U.θ * ρ ≤ ρ * U.θ * (ρ + U.θ + 1) := by nlinarith
  have hγ' : 2 * ρ * c + 2 * (U.θ * ρ) ≤ γ := by
    have : 2 * ρ * c = 2 * ρ * (B + 10 * U.θ * (ρ + U.θ + 1)) - 2 * (ρ * U.θ * (ρ + U.θ + 1)) := by
      rw [hc]; ring
    linarith only [this, hγ, h_theta_rho_pos]
  linarith only [l1, choice_q_H_pi_bound, choice_H_pi_plus_terms_le_2T, le_H_plus_one_times_pi, p1, p2, two_pow_le_ack_three, primrec2_const_second, h_integral_eq_4, hγ']

end mirror_pair_structure

end spectral_character_approximation.matroid_extension
