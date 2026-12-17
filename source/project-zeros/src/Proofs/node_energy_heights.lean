module

public import Proofs.truncated_matrix_construction
import Proofs.filtration_step_pairings_2
import Proofs.filtration_step_pairings
import Proofs.step_projection_volume
import Proofs.lattice_discriminant_bounds
import Proofs.step_function_measure_bounds
import Proofs.eisenstein_lattice_prime_factors
import Proofs.joint_measure_shifts
import Proofs.lattice_eval_orthogonal
import Proofs.antitone_valuation_integral
import Proofs.normed_cone_structure
import Proofs.submodule_relation_props
import Proofs.matroid_filtration_valuation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space MeasureTheory

private theorem sum_decomposition_identity_arithmetic_geometry_heights {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : is_step_function_matrix_step_filtration_foundations z R) (h_matrix_eq : 1 ≤ D.total_rank_sum) :
    ∑ e ∈ Finset.range (2 * D.total_rank_sum), (D.make_bound_element (e + 1)).local_energy_density g z R = D.mk_step_function_data.local_energy_density g z R + D.total_rank_sum * z.step_mean := by
  set f : ℝ → ℝ := fun a => (D.mk_step_function_data.step a).local_energy_density g z R - if a < 0 then z.step_mean else 0 with hf
  have hint : Integrable f :=
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 D.mk_step_function_data (fun b => b.local_energy_density g z R)
      (by
        show (integral_element_structure.const (⊥ : M.Sub Unit)).local_energy_density g z R = 0
        rw [filtration_step_bounds_pairings.const_step_matrix_action hg hz]; exact step_integral_minimizer.bottom_valuation_zero _)
      (by
        show (integral_element_structure.const (⊤ : M.Sub Unit)).local_energy_density g z R = z.step_mean
        rw [filtration_step_bounds_pairings.const_step_matrix_action hg hz]; exact step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm _)
  have h_rank_sum_2 : (1 : ℝ) ≤ D.total_rank_sum := by exact_mod_cast h_matrix_eq
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((D.total_rank_sum : ℝ) - j - 1) (D.total_rank_sum - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * D.total_rank_sum)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hidx : ∀ j a, a ∈ s j → D.top_index a = j + 1 := by
    intro j a ha
    simp only [hs, Set.mem_Ioc] at ha
    have hc : ⌈a⌉ = (D.total_rank_sum : ℤ) - j := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.top_index, hc]; omega
  have hae : ∀ᵐ a : ℝ, a ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton 0
  have complex_sign_to_zmod2 : ∀ j, ∫ a in s j, f a = (D.make_bound_element (j + 1)).local_energy_density g z R - if D.total_rank_sum ≤ j then z.step_mean else 0 := by
    intro j
    rw [setIntegral_congr_ae measurableSet_Ioc
      (g := fun _ => (D.make_bound_element (j + 1)).local_energy_density g z R - if D.total_rank_sum ≤ j then z.step_mean else 0) ?_]
    · simp [setIntegral_const, Real.volume_real_Ioc]
    · filter_upwards [hae] with a ha0 ha
      have ha' := ha
      simp only [hs, Set.mem_Ioc] at ha'
      simp only [hf]
      rw [show D.mk_step_function_data.step a = D.make_bound_element (D.top_index a) from rfl, hidx j a ha]
      by_cases hj : D.total_rank_sum ≤ j
      · have : (D.total_rank_sum : ℝ) ≤ j := by exact_mod_cast hj
        rw [if_pos (lt_of_le_of_ne (by    linarith [ha'.2]) ha0), if_pos hj]
      · have : (j : ℝ) + 1 ≤ D.total_rank_sum := by exact_mod_cast (Nat.lt_of_not_le hj)
        rw [if_neg (by linarith [ha'.1]),     if_neg hj]
  have hout : ∀ a, a ∉ ⋃ j ∈ Finset.range (2 * D.total_rank_sum), s j → f a = 0 := by
    intro a ha
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists, not_and] at ha
    simp only [hf]
    rw [show D.mk_step_function_data.step a = D.make_bound_element (D.top_index a) from rfl]
    by_cases hlo : a ≤ -(D.total_rank_sum : ℝ)
    · have hc : ⌈a⌉ ≤ -(D.total_rank_sum : ℤ) := Int.ceil_le.2 (by push_cast; exact hlo)
      have he : 2 * D.total_rank_sum < D.top_index a := by simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.top_index]; omega
      rw [filtration_step_bounds_pairings.large_is_top D he, filtration_step_bounds_pairings.const_step_matrix_action hg hz, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm,
        if_pos (by linarith), sub_self]
    · by_cases hhi : (D.total_rank_sum : ℝ) < a
      · have hc : (D.total_rank_sum : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast hhi)
        have he : D.top_index a = 0 := by simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.top_index]; omega
        rw [he, filtration_step_bounds_pairings.at_zero_is_bot D, filtration_step_bounds_pairings.const_step_matrix_action hg hz, step_integral_minimizer.bottom_valuation_zero,
          if_neg (by linarith), sub_self]
      · exfalso
        rw [not_le] at hlo
        rw [not_lt] at hhi
        have hc1 : -(D.total_rank_sum : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact hlo)
        have norm_inv_two_complex_le_one : ⌈a⌉ ≤ (D.total_rank_sum : ℤ) := Int.ceil_le.2 (by exact_mod_cast hhi)
        have eval2_eq_upper_half : (((D.total_rank_sum : ℤ) - ⌈a⌉).toNat : ℤ) = D.total_rank_sum - ⌈a⌉ := by omega
        have iterated_ratio_eq_g : ((((D.total_rank_sum : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = D.total_rank_sum - ⌈a⌉ := by exact_mod_cast eval2_eq_upper_half
        apply ha (((D.total_rank_sum : ℤ) - ⌈a⌉).toNat) (by omega)
        simp only [hs, Set.mem_Ioc]
        rw [iterated_ratio_eq_g]
        constructor
        · linarith [Int.ceil_lt_add_one a]
        · linarith [Int.le_ceil a]
  have hU : ∫ a in ⋃ j ∈ Finset.range (2 * D.total_rank_sum), s j, f a = ∫ a, f a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  have hsplit : ∫ a in ⋃ j ∈ Finset.range (2 * D.total_rank_sum), s j, f a =
      ∑ j ∈ Finset.range (2 * D.total_rank_sum), ∫ a in s j, f a :=
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn
  have fiber_count_indexed : ∑ j ∈ Finset.range (2 * D.total_rank_sum), (if D.total_rank_sum ≤ j then z.step_mean else 0) = D.total_rank_sum * z.step_mean := by
    rw [two_mul, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)]
    simp
  have log_bound_8 : D.mk_step_function_data.local_energy_density g z R = ∫ a, f a := rfl
  rw [log_bound_8, ← hU, hsplit, Finset.sum_congr rfl fun j _ => complex_sign_to_zmod2 j, Finset.sum_sub_distrib, fiber_count_indexed]
  ring

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def f_i (v : Fin k) (n : ℕ) : ℝ :=
  F.pair_relation_def * (F.E.make_bound_element ((k * (2 * F.pair_relation_def)) - n)).rank_in_subset + (F.E.make_bound_element ((k * (2 * F.pair_relation_def)) - n)).local_energy_density (F.E.g v) (F.E.z v) F.pair_relation_def

private theorem e_equals_k_times_f : F.E.total_rank_sum = k * F.pair_relation_def := by
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, F.r_formula_explicit_invariants, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem node_z_has_rank_R (v : Fin k) : is_step_function_matrix_step_filtration_foundations (F.E.z v) F.pair_relation_def := by
  have h := F.E.int v
  rwa [F.r_formula_explicit_invariants v] at h

private theorem sub_module_dim_one : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.val_eq_M_val]; exact A.mass

private theorem node_pair_nonzero (v : Fin k) : ((F.node v : ℚ), (1 : ℚ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.snd h)

theorem entropy_bound_nonneg (v : Fin k) (n : ℕ) : 0 ≤ F.f_i v n := by
  have h := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (M := A.M)
    ((F.E.make_bound_element ((k * (2 * F.pair_relation_def)) - n)).truncation_submodule (F.E.g v) (2 * F.pair_relation_def) ⊓ reverse_window_sequence (F.E.z v) F.pair_relation_def)
  simp only [f_i, integral_element_structure.local_energy_density]
  linarith

theorem sum_le_height_bound (v : Fin k) :
    ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n ≤ inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) := by
  have h_matrix_eq := e_equals_k_times_f F
  have h_uniform_finrank : 1 ≤ F.E.total_rank_sum := by rw [h_matrix_eq]; have := F.two_le; have := F.h_pair_relation_def; nlinarith
  have hN : k * (2 * F.pair_relation_def) = 2 * F.E.total_rank_sum := by rw [h_matrix_eq]; ring
  have hz := node_z_has_rank_R F v
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  set G : ℕ → ℝ := fun e => (F.pair_relation_def : ℝ) * (F.E.make_bound_element e).rank_in_subset + (F.E.make_bound_element e).local_energy_density (F.E.g v) (F.E.z v) F.pair_relation_def
    with hG
  have hasFDeriv_re_of_hasDerivAt : ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n = ∑ e ∈ Finset.range (2 * F.E.total_rank_sum), G (e + 1) := by
    rw [Fin.sum_univ_eq_sum_range (F.f_i v), ← hN,
      ← Finset.sum_range_reflect (fun e => G (e + 1)) (k * (2 * F.pair_relation_def))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    show F.f_i v j = G (k * (2 * F.pair_relation_def) - 1 - j + 1)
    rw [show k * (2 * F.pair_relation_def) - 1 - j + 1 = k * (2 * F.pair_relation_def) - j by omega]
    rfl
  have hrk : ∑ e ∈ Finset.range (2 * F.E.total_rank_sum), (F.E.make_bound_element (e + 1)).rank_in_subset = F.E.total_rank_sum + ∑ w, (F.E.z w).step_mean := by
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.eq_step_submodule_rank_defects]; exact entropy_decomposition_determinant.padic_matrix_height_bounds.sum_E_formula F.E
  have hcon := sum_decomposition_identity_arithmetic_geometry_heights F.E.tomatrix_step_function_data_structure hg hz h_uniform_finrank
  have existence_special_eigenvector : (-(F.E.g v 0 1), F.E.g v 0 0) = ((F.node v : ℚ), (1 : ℚ)) := by
    rw [F.E.cast v, F.degree_shifted_eq v]; simp [foldr_update, matrix_map_int_to_ring]
  have select_local_pick_structure := (matrix_step_filtration_foundations.height_limit_upper_lower_bounds hg F.E.mk_step_function_data (F.E.z v) F.pair_relation_def hz).2
  rw [existence_special_eigenvector] at select_local_pick_structure
  have h_sieve_weight_2 := matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum F.E.tomatrix_step_function_data_structure (node_pair_nonzero F v)
  rw [hasFDeriv_re_of_hasDerivAt]
  simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum, hrk, hcon]
  unfold node_field_element
  rw [step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, h_sieve_weight_2, sub_module_dim_one]
  linarith

theorem height_double_bound (v : Fin k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) ≤
                        norm_from_origin (F.node_field_element v) * norm_from_origin ((F.E.mk_step_function_data.support_pair p).translate_step F.E.total_rank_sum) ∧
      inner_product_form (F.node_field_element v) ((F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)).translate_step F.E.total_rank_sum) ≤ (2 * F.pair_relation_def : ℕ) * ((k * (2 * F.pair_relation_def)) : ℕ) := by
  have h_matrix_eq := e_equals_k_times_f F
  have hz := node_z_has_rank_R F v
  have hp0 := node_pair_nonzero F v
  have hnn : ∀ x : A.M.F, 0 ≤ norm_from_origin x := fun x => dist_nonneg
  have hsq : ∀ (y : A.M.F) (c : ℝ), norm_from_origin (y.translate_step c) ^ 2 = norm_from_origin y ^ 2 + 2 * c * y.step_mean + c ^ 2 := by
    intro y c
    rw [← normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.norm_sq_eq_sq_norm, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant,
      sub_module_dim_one]
    ring
  have c_le_sq : ∀ x b : ℝ, 0 ≤ x → 0 ≤ b → x ^ 2 ≤ b ^ 2 → x ≤ b := fun x b hx hb h => by nlinarith
  set pair_zero_eq_encode_decode_state := F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1) with rational_in_zmultiples_implies_zero
  have quadratic_form_real_part_nonnegativity : norm_from_origin pair_zero_eq_encode_decode_state ^ 2 = norm_from_origin (F.E.mk_step_function_data.support_pair p) ^ 2 := by
    rw [← F.E.mk_step_function_data.self_discriminant_is_square hp0, ← F.E.mk_step_function_data.self_discriminant_is_square hp]
  have hm0 : pair_zero_eq_encode_decode_state.step_mean = (F.E.mk_step_function_data.support_pair p).step_mean := by
    rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum F.E.tomatrix_step_function_data_structure hp0, matrix_step_filtration_foundations.matrix_step_function_data_structure.equals_sum F.E.tomatrix_step_function_data_structure hp]
  have h_red : norm_from_origin (pair_zero_eq_encode_decode_state.translate_step F.E.total_rank_sum) = norm_from_origin ((F.E.mk_step_function_data.support_pair p).translate_step F.E.total_rank_sum) := by
    rw [← Real.sqrt_sq (hnn (pair_zero_eq_encode_decode_state.translate_step F.E.total_rank_sum)), ← Real.sqrt_sq (hnn ((F.E.mk_step_function_data.support_pair p).translate_step F.E.total_rank_sum)),
      hsq, hsq, quadratic_form_real_part_nonnegativity, hm0]
  have hip : inner_product_form (F.node_field_element v) (pair_zero_eq_encode_decode_state.translate_step F.E.total_rank_sum) ≤ norm_from_origin (F.node_field_element v) * norm_from_origin (pair_zero_eq_encode_decode_state.translate_step F.E.total_rank_sum) :=
    (le_abs_self _).trans (normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_3 _ _)
  refine ⟨by rw [← h_red]; exact hip, ?_⟩
  have r_nonneg : (0 : ℝ) ≤ F.pair_relation_def := Nat.cast_nonneg _
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ F.E.total_rank_sum := Nat.cast_nonneg _
  have coordinate_satisfies_H := eisenstein_lattice_construction.ball_bounds hz
  have hz2 := abs_le.1 (eisenstein_lattice_construction.absolute_value_leq_norm hz)
  have hf := matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity F.E.tomatrix_step_function_data_structure hp0
  rw [← rational_in_zmultiples_implies_zero] at hf
  have hf1 := eisenstein_lattice_construction.ball_bounds hf
  have hf2 := abs_le.1 (eisenstein_lattice_construction.absolute_value_leq_norm hf)
  have hzs : norm_from_origin (F.node_field_element v) ≤ 2 * F.pair_relation_def := by
    refine c_le_sq _ _ (hnn _) (by positivity) ?_
    rw [show F.node_field_element v = (F.E.z v).translate_step F.pair_relation_def from rfl, hsq]
    nlinarith [mul_le_mul coordinate_satisfies_H coordinate_satisfies_H (hnn _) r_nonneg, mul_le_mul_of_nonneg_left hz2.2 r_nonneg]
  have bilinear_form_sub_left : norm_from_origin (pair_zero_eq_encode_decode_state.translate_step F.E.total_rank_sum) ≤ 2 * F.E.total_rank_sum := by
    refine c_le_sq _ _ (hnn _) (by positivity) ?_
    rw [hsq]
    nlinarith [mul_le_mul hf1 hf1 (hnn _) h_rank_sum_ne_zero, mul_le_mul_of_nonneg_left hf2.2 h_rank_sum_ne_zero]
  calc inner_product_form (F.node_field_element v) (pair_zero_eq_encode_decode_state.translate_step F.E.total_rank_sum) ≤ norm_from_origin (F.node_field_element v) * norm_from_origin (pair_zero_eq_encode_decode_state.translate_step F.E.total_rank_sum) := hip
    _ ≤ (2 * F.pair_relation_def) * (2 * F.E.total_rank_sum) := mul_le_mul hzs bilinear_form_sub_left (hnn _) (by positivity)
    _ = ((2 * F.pair_relation_def : ℕ) : ℝ) * ((k * (2 * F.pair_relation_def) : ℕ) : ℝ) := by rw [h_matrix_eq]; push_cast; ring

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
