module
public import Proofs.residue_sieve_approximation
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.approximation_transfer_2
public import Proofs.tower_transform_y_functional
public import Proofs.isometry_distance_bounds_2
public import Proofs.decomposition_strategy_data
public import Proofs.weight_scaling_preservation
public import Proofs.scaling_distance_bounds
public import Proofs.smoothed_integer_distance
public import Proofs.tower_distance_bound
public import Proofs.sequence_weight_bounds
public import Proofs.convolution_distance_bound
public import Proofs.sequence_property_closure
public import Proofs.truncated_sequence_sieve
public import Proofs.log_power_y_bound
public import Proofs.mean_zero_projection
public import Proofs.diameter_width_bounds
import Proofs.normed_cone_structure


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

open spectral_character_approximation.pairing_pattern_structure.diameter_width_bounds

theorem main_distance_bound_cross_modular_distance (is_homogeneous : lam ≤ 1) (hT : zmod_equidistribution_main.sieve_condition sc)
    (sieve_card_bound : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hst : additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n p ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n g ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n g' ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n top)
    (bound_second : to_onnf_abbrev.consistent_weighting p ∧ to_onnf_abbrev.consistent_weighting g ∧ to_onnf_abbrev.consistent_weighting g' ∧ to_onnf_abbrev.consistent_weighting top)
    (hg : ∀ j μ, g j μ = 0 ∨ g j μ = 1) (hg' : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1)
    (h_adjoin_eq_top : ∀ j μ, top j μ = 0 ∨ top j μ = 1)
    (hgg' : ∀ j μ, g j μ ≤ g' j μ) (hp : ∀ j μ, p j μ ≤ lam) (h_p_dvd_g : ∀ j μ, g' j μ ≠ 0 → p j μ = lam)
    (htop : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ)
    (hsup : ∀ (a : ℕ → ℝ → ℝ≥0), additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n a → to_onnf_abbrev.consistent_weighting a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.field_sieve_data sc Q a)) ∧
      (∃ ζ : structure_with_cell_distance_bound w sc q a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧ (∃ ζ : structure_with_cell_distance_bound w sc q' a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ))
    (h_eq_q : (q' : ℝ) * sc.T ^ 10 ≤ q) (h_q_exists_3 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ))
    {ζ₁ : structure_with_cell_distance_bound w sc q (p + (1 - lam) • g')} {ζ₂ : structure_with_cell_distance_bound w sc q' g} {ζ : structure_with_cell_distance_bound w sc q (p + (1 - lam) • g)}
    (hζ₁ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ₁) (hζ₂ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ₂) (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
    {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (preserves_truncation Z ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂
      lam • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X')) (ζ.Y Z) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have H : distance_entropy_approximation.mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam :=
    ⟨is_homogeneous, hT, sieve_card_bound, hst, bound_second, hg, hg', h_adjoin_eq_top, hgg', hp, h_p_dvd_g, htop, hsup, h_eq_q, h_q_exists_3⟩
  obtain ⟨⟨h_height_fn, h_rank_bound_2⟩, ⟨special_elem, special_elements⟩, ⟨h_cell_distance_bound, hbound_2⟩, ⟨h_special_elem, last_pair⟩, ⟨h_special_elements, h_last_pair⟩⟩ := distance_entropy_approximation.existence_of_special_elements_distance_entropy_approximation H
  have hU : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V →
      uniform_random_variable fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) :=
    composition_preserves_property_predicate_height_bounds (surjective_projection_zmod_product q q')
  have hF : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (V o).1 :=
    composition_preserves_property_predicate_height_bounds prod_fst_is_valid
  have hS : ∀ V : product_finite_type → ZMod q × ZMod q', uniform_random_variable V → uniform_random_variable fun o => (V o).2 :=
    composition_preserves_property_predicate_height_bounds prod_snd_is_valid
  let sh : ZMod q × ZMod q' → ZMod q := fun a => a.1 - ((a.2.val : ℕ) : ZMod q)
  let y₀ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') :=
    perturbed_element_construction lam Prod.snd (add (ζ₁.toapproximation_data_field_sieve_construction.preimage_2 sh hU) ((ζ₂.toapproximation_data_field_sieve_construction.preimage_2 Prod.snd hS).smul (1 - lam)))
  let y₁ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction lam Prod.snd (h_height_fn.toapproximation_data_field_sieve_construction.preimage_2 sh hU)
  let y₂ : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := add (special_elem.toapproximation_data_field_sieve_construction.preimage_2 sh hU) (h_cell_distance_bound.toapproximation_data_field_sieve_construction.preimage_2 Prod.snd hS)
  let tensor_compat_var : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := perturbed_element_construction lam Prod.snd (h_height_fn.toapproximation_data_field_sieve_construction.preimage_2 Prod.fst hF)
  let y₂' : approximation_data_field_sieve_construction w (ZMod q × ZMod q') := add (h_special_elem.toapproximation_data_field_sieve_construction.preimage_2 Prod.snd hS) (h_special_elements.toapproximation_data_field_sieve_construction.preimage_2 Prod.fst hF)
  have hsum : corner_distance_structure y₀ (add y₁ y₂) (3 * zmod_equidistribution_main.sieve_decay_power sc 2) := fun W hW =>
    distance_entropy_approximation.distance_bound_three_times (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hζ₁ hζ₂ h_rank_bound_2 special_elements hbound_2 hW
  have hg₁ : corner_distance_structure (single_step 2 Prod.fst Prod.snd y₁) tensor_compat_var (zmod_equidistribution_main.sieve_decay_power sc 2) := fun W hW =>
    distance_entropy_approximation.distance_bound_combined_map (Z := fun o => (W o).1) (X' := fun o => (W o).2) H h_rank_bound_2 hW
  have hg₂ : corner_distance_structure (single_step 2 Prod.fst Prod.snd y₂) y₂' (zmod_equidistribution_main.sieve_decay_power sc 3) := fun W hW =>
    distance_entropy_approximation.tower_distance_bound (Z := fun o => (W o).1) (X' := fun o => (W o).2) H special_elements hbound_2 last_pair h_last_pair hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (tensor_compat_var.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2 :=
    distance_entropy_approximation.dist_squared_bound_with_error H h_rank_bound_2 special_elements hbound_2 last_pair h_last_pair h_subset_4
  have log_height_upper_bound_height_bounds_and_monotonicity : dist (tensor_compat_var.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    distance_entropy_approximation.shifted_convolution_distance_bound_distance_entropy_approximation H h_rank_bound_2 last_pair h_last_pair h_subset_4
  have nilpotent_approx_bound : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_sum_bound_3 : ∀ k : ℕ, 0 ≤ zmod_equidistribution_main.sieve_decay_power sc k := fun k => Real.rpow_nonneg nilpotent_approx_bound _
  have h23 : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  set hf : ℝ≥0 := 1 / 2 with hhf
  have rational_in_zmultiples_implies_zero : 0 < hf := by norm_num [hhf]
  have hfr : (hf : ℝ) = 1 / 2 := by norm_num [hhf]
  have half_r_s_eq : ∀ {y y' : approximation_data_field_sieve_construction w (ZMod q × ZMod q')} {e : ℝ}, corner_distance_structure (single_step 2 Prod.fst Prod.snd y) y' e →
      corner_distance_structure (single_step 1 Prod.fst Prod.snd (y.smul hf)) (y'.smul hf) ((hf : ℝ) * e) := by
    intro y y' e h W hW
    have hs := transform_Y_smul_compat 2 hf rational_in_zmultiples_implies_zero Prod.fst Prod.snd y W hW
    rw [show hf * 2 = 1 by norm_num [hhf]] at hs
    rw [hs]
    show dist (hf • _) (hf • y'.Y W) ≤ _
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (h W hW) hf.2
  have hz₁ : corner_distance_structure (single_step 1 Prod.fst Prod.snd (y₁.smul hf)) (tensor_compat_var.smul hf) (zmod_equidistribution_main.sieve_decay_power sc 3) := fun W hW =>
    (half_r_s_eq hg₁ W hW).trans (by rw [hfr]; linarith [h_sum_bound_3 2])
  have hz₂ : corner_distance_structure (single_step 1 Prod.fst Prod.snd (y₂.smul hf)) (y₂'.smul hf) (zmod_equidistribution_main.sieve_decay_power sc 3) := fun W hW =>
    (half_r_s_eq hg₂ W hW).trans (by rw [hfr]; linarith [h_sum_bound_3 3])
  set D' := dist (tensor_compat_var.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) with hD'
  set s := sc.T ^ (1 / 100 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2 with hs
  have hs0 : 0 ≤ s := mul_nonneg (Real.rpow_nonneg nilpotent_approx_bound _) (h_sum_bound_3 2)
  have h_derivative_extension : dist ((tensor_compat_var.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) = 1 / 2 * D' := by
    show dist (hf • _) (hf • _) = _
    rw [normed_smul_metric_space.dist_smul_nnreal, hfr]
  have det_nonzero : dist ((y₁.smul hf).Y fun o => (Z o, X' o)) ((y₂.smul hf).Y fun o => (Z o, X' o)) ^ 2 ≤
      dist ((tensor_compat_var.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) ^ 2 + s / 4 := by
    rw [h_derivative_extension]
    show dist (hf • _) (hf • _) ^ 2 ≤ _
    rw [normed_smul_metric_space.dist_smul_nnreal, hfr]
    nlinarith [hd]
  have hmid := spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps.add_approx_triangle_ineq (h_sum_bound_3 3) (by positivity) hz₁ hz₂ h_subset_4 det_nonzero
  rw [h_derivative_extension] at hmid
  have hsum' : corner_distance_structure (y₀.smul hf) (add (y₁.smul hf) (y₂.smul hf)) ((hf : ℝ) * (3 * zmod_equidistribution_main.sieve_decay_power sc 2)) := fun W hW => by
    show dist (hf • y₀.Y W) (hf • y₁.Y W ⊞₂ hf • y₂.Y W) ≤ _
    rw [← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (hsum W hW) hf.2
  have hA := corner_distance_structure.single_step 2 Prod.fst Prod.snd hsum' _ h_subset_4
  have disc_ne_zero : 0 ≤ D' := dist_nonneg
  have h_dist_bound_10 : dist ((single_step 2 Prod.fst Prod.snd (add (y₁.smul hf) (y₂.smul hf))).Y fun o => (Z o, X' o))
      ((add (tensor_compat_var.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ^ 2 ≤
      s + 4 * zmod_equidistribution_main.sieve_decay_power sc 3 * √(D' ^ 2 + s) + 4 * zmod_equidistribution_main.sieve_decay_power sc 3 ^ 2 := by
    refine hmid.trans ?_
    have e1 : √((1 / 2 * D') ^ 2 + s / 4) ≤ √(D' ^ 2 + s) := Real.sqrt_le_sqrt (by nlinarith)
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [h_sum_bound_3 3] : (0 : ℝ) ≤ 4 * zmod_equidistribution_main.sieve_decay_power sc 3)
    linarith
  have hnum := diameter_bound_sum hT (dA := (hf : ℝ) * (3 * zmod_equidistribution_main.sieve_decay_power sc 2)) (by rw [hfr]; linarith [h_sum_bound_3 2])
    dist_nonneg disc_ne_zero log_height_upper_bound_height_bounds_and_monotonicity h_dist_bound_10
  have h_dist_bound_23 : dist ((single_step 2 Prod.fst Prod.snd (y₀.smul hf)).Y fun o => (Z o, X' o))
      ((add (tensor_compat_var.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 :=
    (dist_triangle _ _ _).trans (le_trans (add_le_add hA le_rfl) hnum)
  have hpr := distance_entropy_approximation.approximate_projection_bound h_subset_4 (y₀ := y₀.smul hf) (y := ζ.toapproximation_data_field_sieve_construction.smul hf) (ε' := (hf : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2)
    (δ := (hf : ℝ) ^ 2 * zmod_equidistribution_main.sieve_decay_power sc 3) h_dist_bound_23
    (fun v boolean_component_weight cons_le_sum_pairs => by
      show inner_product_form (hf • (tensor_compat_var.Y fun o => (Z o, X' o)) ⊞₂ hf • (y₂'.Y fun o => (Z o, X' o))) v ≤
        inner_product_form (hf • ζ.Y Z) v + (hf : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2 * norm_from_origin v
      have h_lift_preserves_pair : inner_product_form ((tensor_compat_var.Y fun o => (Z o, X' o)) ⊞₂ (y₂'.Y fun o => (Z o, X' o))) v ≤
          inner_product_form (ζ.Y Z) v + zmod_equidistribution_main.sieve_decay_power sc 2 * norm_from_origin v := distance_entropy_approximation.main_inequality_estimate_distance_entropy_approximation H h_rank_bound_2 last_pair h_last_pair hζ h_subset_4 v boolean_component_weight cons_le_sum_pairs
      exact scaled_width_bound hf _ _ _ v _ h_lift_preserves_pair)
    (by
      show norm_from_origin (hf • ζ.Y Z) ^ 2 - (hf : ℝ) ^ 2 * zmod_equidistribution_main.sieve_decay_power sc 3 ≤
        inner_product_form (hf • (y₀.Y fun o => (Z o, X' o))) (hf • ζ.Y Z)
      have ideal_restriction_norm_bound : norm_from_origin (ζ.Y Z) ^ 2 - zmod_equidistribution_main.sieve_decay_power sc 3 ≤ inner_product_form (y₀.Y fun o => (Z o, X' o)) (ζ.Y Z) :=
        distance_entropy_approximation.quadratic_form_lower_bound_distance_entropy_approximation H hζ₁ hζ₂ hζ h_subset_4
      exact scaled_width_squared_bound hf _ _ _ ideal_restriction_norm_bound)
  change dist (preserves_truncation Z (hf • (y₀.Y fun o => (Z o, X' o)))) (hf • ζ.Y Z) ^ 2 ≤
    (zmod_equidistribution_main.sieve_decay_power sc 4 + (hf : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 2) * norm_from_origin (preserves_truncation Z (hf • (y₀.Y fun o => (Z o, X' o)))) +
      (hf : ℝ) ^ 2 * zmod_equidistribution_main.sieve_decay_power sc 3 at hpr
  rw [barycenter_smul_commute, normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.norm_smul_nnreal, hfr] at hpr
  set m := preserves_truncation Z (y₀.Y fun o => (Z o, X' o)) with hm
  have hl := distance_entropy_approximation.Y_bound_by_T_power H hζ (hF _ h_subset_4)
  have hN : norm_from_origin m ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + dist m (ζ.Y Z) := by
    have := dist_triangle m (ζ.Y Z) 0
    show dist m 0 ≤ _
    change norm_from_origin (ζ.Y Z) ≤ _ at hl
    change dist (ζ.Y Z) 0 ≤ _ at hl
    linarith
  have hD : dist m (ζ.Y Z) ^ 2 ≤ (2 * zmod_equidistribution_main.sieve_decay_power sc 4 + zmod_equidistribution_main.sieve_decay_power sc 2) * norm_from_origin m + zmod_equidistribution_main.sieve_decay_power sc 3 := by
    nlinarith [h_sum_bound_3 2, h_sum_bound_3 3, h_sum_bound_3 4]
  exact diameter_bound_via_N hT dist_nonneg hN hD

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance
