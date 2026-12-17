module

public import Proofs.height_volume_scaling
public import Proofs.matrix_one_point_cochain

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

theorem discriminant_increment_inequality (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (norm_from_origin (D'.mk_step_function_data.support_pair p) ^ 2 - norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2) / 2 - norm_from_origin (D'.z (Fin.last k)) ^ 2 ≤
      D.mk_step_function_data.local_energy_density (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let zero_lt_D_one : matrix_step_function_data_structure M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        show is_step_function_matrix_step_filtration_foundations (if v = Fin.last k then 0 else D'.z v) (D'.R v)
        by_cases h : v = Fin.last k
        · rw [if_pos h]
          exact is_step_function_matrix_step_filtration_foundations.zero_2.mono (Nat.zero_le _)
        · rw [if_neg h]
          exact D'.int v }
  have alg_elem_in_bot_over_alg_closed : ∀ v : Fin k, ∃ c : K, zero_lt_D_one.g (Fin.castSuccEmb v) 0 = c • D.g v 0 := fun v =>
    ⟨1, by simp [zero_lt_D_one, hg v]⟩
  have coeff_complex_height_bound : ∀ v : Fin k, zero_lt_D_one.z (Fin.castSuccEmb v) = (D.z v).translate_step (((fun _ : Fin k => (0 : ℤ)) v : ℤ) : ℝ) := by
    intro v
    simp [zero_lt_D_one, hz v]
  have h_taylor_error : ∀ w ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)), zero_lt_D_one.z w = 0 := by
    intro w hw
    have hwl : w = Fin.last k := by
      by_contra kernel_nonzero_2
      exact hw ⟨w.castPred kernel_nonzero_2, by simp⟩
    simp [zero_lt_D_one, hwl]
  have hD0 : zero_lt_D_one.mk_step_function_data = D.mk_step_function_data := by
    apply cochain_determined_by_step
    funext a
    have := step_invariant_under_embedding D zero_lt_D_one Fin.castSuccEmb (fun _ => (0 : ℤ)) alg_elem_in_bot_over_alg_closed coeff_complex_height_bound h_taylor_error a
    simpa using this
  set nd : Fin (k + 1) → OnePoint K := fun v => one_point_zmod_to_int (D'.g v) with hnd
  have hinj : Function.Injective nd := injective_matrix_family D'
  set N : Finset (OnePoint K) := Finset.univ.image nd with card_def_x
  let z' : OnePoint K → M.F := fun s => if h : ∃ v, nd v = s then D'.z h.choose else 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    show D'.z v = if h : ∃ w, nd w = nd v then D'.z h.choose else 0
    rw [dif_pos h, hinj h.choose_spec]
  have norm_nonneg_z : ∀ v, zero_lt_D_one.z v = z0 (nd v) := by
    intro v
    show (if v = Fin.last k then 0 else D'.z v) = (if nd v = nd (Fin.last k) then 0 else z' (nd v))
    by_cases boolean_component_weight : v = Fin.last k
    · rw [if_pos boolean_component_weight, if_pos (by rw [boolean_component_weight])]
    · have kernel_nonzero_2 : nd v ≠ nd (Fin.last k) := fun h => boolean_component_weight (hinj h)
      rw [if_neg boolean_component_weight, if_neg kernel_nonzero_2]
      exact hz' v
  have hN : ∀ s, s ∈ N ↔ s ∈ Set.range nd := by
    intro s
    simp [card_def_x]
  have h_sum_bound : ∀ v, D'.integral_step_def v (def_height_bounds_and_constructions_3 (nd v)) = 0 := fun v => first_row_orthogonality (D'.g v)
  have eval_zero_eq : ∀ v, zero_lt_D_one.integral_step_def v (def_height_bounds_and_constructions_3 (nd v)) = 0 := h_sum_bound
  have H0 := matrix_step_function_data_structure.neg_at_zero zero_lt_D_one (chain_threshold_structure.stab_one K) N z0 nd hN eval_zero_eq norm_nonneg_z
  have H' := matrix_step_function_data_structure.neg_at_zero D' (chain_threshold_structure.stab_one K) N z' nd hN h_sum_bound hz'
  have special_elem_exists := (H0.S_squared_difference_bound H').2
  rw [hD0] at special_elem_exists
  have h_eval_eq_one : nd (Fin.last k) ∈ N := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hx : z' (nd (Fin.last k)) = D'.z (Fin.last k) := (hz' _).symm
  have z0_last_eq_zero : z0 (nd (Fin.last k)) = 0 := if_pos rfl
  have hoff : ∀ s, s ≠ nd (Fin.last k) → z0 s = z' s := fun s hs => if_neg hs
  have hdist : ∑ s ∈ N, dist (z0 s) (z' s) = norm_from_origin (D'.z (Fin.last k)) := by
    rw [Finset.sum_eq_single_of_mem (nd (Fin.last k)) h_eval_eq_one]
    · rw [z0_last_eq_zero, hx]
      have := dist_op_right (0 : M.F) (D'.z (Fin.last k))
      rwa [midpoint_zero_left] at this
    · intro s _ hs
      rw [hoff s hs, dist_self]
  have algebraic_input : martingale_type_via_monotone_linear_growth.divisibility_relation N z' (D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.stab_one K) 0) - martingale_type_via_monotone_linear_growth.divisibility_relation N z0 (D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.stab_one K) 0) =
      martingale_type_via_monotone_linear_growth.lipschitz_extension (nd (Fin.last k)) (D'.z (Fin.last k)) (D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.stab_one K) 0) := by
    unfold martingale_type_via_monotone_linear_growth.divisibility_relation
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (nd (Fin.last k)) h_eval_eq_one]
    · rw [z0_last_eq_zero, hx, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, sub_zero]
    · intro s _ hs
      rw [hoff s hs, sub_self]
  have hcon : martingale_type_via_monotone_linear_growth.lipschitz_extension (nd (Fin.last k)) (D'.z (Fin.last k)) (D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.stab_one K) 0) =
      D.mk_step_function_data.local_energy_density (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
    have bounded_integral_power_and_root : (chain_threshold_structure.stab_one K).tensor_decomposition_full 0 (nd (Fin.last k)) = nd (Fin.last k) := down_zero_is_id _ _
    rw [step_function_structure_matrix_step_filtration_foundations.one_point_map_eval_eq_scaled_div, bounded_integral_power_and_root]
    simp only [chain_threshold_structure.Q_eq_one, one_smul, NNReal.coe_one, div_one]
    show D.mk_step_function_data.lipschitz_extension (matrix_from_fin3 (one_point_zmod_to_int (D'.g (Fin.last k)))) (D'.z (Fin.last k)) = _
    rw [cochain_invariance_under D.mk_step_function_data (D'.det _), step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite (D'.det _) D.mk_step_function_data (D'.int _)]
  have hn1 : norm_from_origin (D'.mk_step_function_data.martingale_from_chain (chain_threshold_structure.stab_one K) 0) ^ 2 = norm_from_origin (D'.mk_step_function_data.support_pair p) ^ 2 := by
    rw [← norm_sq_eq_sq_norm, step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula, step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square _ hp]
  have hn2 : norm_from_origin (D.mk_step_function_data.martingale_from_chain (chain_threshold_structure.stab_one K) 0) ^ 2 = norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2 := by
    rw [← norm_sq_eq_sq_norm, step_function_structure_matrix_step_filtration_foundations.lattice_point_pairing_formula, step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square _ hp]
  rw [algebraic_input, hdist, hcon, hn1, hn2] at special_elem_exists
  linarith

theorem discriminant_bound_quarter_sq (D : matrix_step_function_data_structure M k) {ζ : ℝ} (hζ : ∀ v, norm_from_origin (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.mk_step_function_data.sup_value ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2) / 2 := by
  have total_coeff_degree := D.norm_of_d_eq_total_norm
  unfold matrix_step_function_data_structure.divisibility_relation at total_coeff_degree
  rw [D.mk_step_function_data.self_discriminant_is_square hp] at total_coeff_degree
  have extended_node_to_base : ∀ v, D.mk_step_function_data.local_energy_density (D.g v) (D.z v) (D.R v) ≤ ζ * norm_from_origin (D.mk_step_function_data.support_pair p) := by
    intro v
    have h1 := (height_limit_upper_lower_bounds (D.det v) D.mk_step_function_data (D.z v) (D.R v) (D.int v)).2
    have hp' : ((-(D.g v) 0 1, (D.g v) 0 0) : K × K) ≠ 0 := by
      intro h
      apply D.det v
      have height_zero_one_bound_2 : (D.g v) 0 1 = 0 := by simpa using congrArg Prod.fst h
      have h_val_bound_8 : (D.g v) 0 0 = 0 := by simpa using congrArg Prod.snd h
      rw [Matrix.det_fin_two, height_zero_one_bound_2, h_val_bound_8]
      ring
    have e1 := D.mk_step_function_data.self_discriminant_is_square hp
    have e2 := D.mk_step_function_data.self_discriminant_is_square hp'
    have h2 : norm_from_origin (D.mk_step_function_data.support_pair (-(D.g v) 0 1, (D.g v) 0 0)) ≤ norm_from_origin (D.mk_step_function_data.support_pair p) := by
      nlinarith [norm_nonneg_normed_cone_structure_3 (D.mk_step_function_data.support_pair (-(D.g v) 0 1, (D.g v) 0 0)), norm_nonneg_normed_cone_structure_3 (D.mk_step_function_data.support_pair p)]
    calc D.mk_step_function_data.local_energy_density (D.g v) (D.z v) (D.R v) ≤ inner_product_form (D.z v) (D.mk_step_function_data.support_pair (-(D.g v) 0 1, (D.g v) 0 0)) := h1
      _ ≤ |inner_product_form (D.z v) (D.mk_step_function_data.support_pair (-(D.g v) 0 1, (D.g v) 0 0))| := le_abs_self _
      _ ≤ norm_from_origin (D.z v) * norm_from_origin (D.mk_step_function_data.support_pair (-(D.g v) 0 1, (D.g v) 0 0)) := inner_le_norm_mul_norm_normed_cone_structure_3 _ _
      _ ≤ ζ * norm_from_origin (D.mk_step_function_data.support_pair p) :=
        mul_le_mul (hζ v) h2 (norm_nonneg_normed_cone_structure_3 _) ((norm_nonneg_normed_cone_structure_3 _).trans (hζ v))
  have hsum : ∑ v, D.mk_step_function_data.local_energy_density (D.g v) (D.z v) (D.R v) ≤ k * (ζ * norm_from_origin (D.mk_step_function_data.support_pair p)) := by
    calc ∑ v, D.mk_step_function_data.local_energy_density (D.g v) (D.z v) (D.R v) ≤ ∑ _v : Fin k, ζ * norm_from_origin (D.mk_step_function_data.support_pair p) :=
          Finset.sum_le_sum fun v _ => extended_node_to_base v
      _ = k * (ζ * norm_from_origin (D.mk_step_function_data.support_pair p)) := by simp
  nlinarith [sq_nonneg ((k : ℝ) * ζ - norm_from_origin (D.mk_step_function_data.support_pair p))]

end additive_combinatorics_sieve
