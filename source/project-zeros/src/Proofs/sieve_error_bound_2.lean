module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.shifted_character_bound
public import Proofs.crt_distance_bound
public import Proofs.norm_associativity_bounds
public import Proofs.uniform_random_extension
import Proofs.probabilistic_independence_bounds_5
import Proofs.convolution_measurable_entropy
import Proofs.probabilistic_independence_bounds_4
import Proofs.vojta_zmod_two_decomposition
import Proofs.equidistribution_independence
import Proofs.finset_sum_pair_ops
import Proofs.approximation_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.sieve_error_lower_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem decay_inequality_v_le_T_neg_half {T v N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (cons_le_sum_pairs : 0 ≤ v) (valuation_bound_submodule_2 : 0 ≤ N)
    (hN : N ^ 2 ≤ T ^ (1 / 1000 : ℝ) + 1 / T)
    (boolean_component_weight : v ^ 2 ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) * (v + T ^ (-((1 / 3 : ℝ) ^ 2))) +
      N * T ^ (-((1 / 3 : ℝ) ^ 2))) :
    v ≤ T ^ (-(1 / 20 : ℝ)) := by
  have h_pow_le_t_3 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have u_pow_pos : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_pow_le_t_3 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear h_pow_le_t_3
  have h_kappa_2 : T ^ (1 / 100 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ T ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have power_bound_12 : T ^ (1 / 100 : ℝ) * (T ^ (1 / 1000 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2))) ≤
      (T ^ (-(1 / 20 : ℝ))) ^ 2 := by
    rw [show (T ^ (-(1 / 20 : ℝ))) ^ 2 = T ^ (-(1 / 10 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num]
    rw [← Real.rpow_add valuation_subring_integral, ← Real.rpow_add valuation_subring_integral]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 1000 : ℝ) with hP
  set κ := T ^ (1 / 100 : ℝ) with hκ
  have he0 : 0 ≤ e := by positivity
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow analytic_approx (by norm_num)
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have t_inv_span_singleton : 1 / T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
  have scalar_point_eq_zero : N ≤ P + 1 := by nlinarith
  have pe_nonneg : 0 ≤ P * e := by positivity
  have h_scaled_bound_16 : 19 * e ≤ t := le_trans (mul_le_mul_of_nonneg_right u_pow_pos he0) h_kappa_2
  have reduction_coordinate_height_dichotomy : 19 * (P * e) ≤ t ^ 2 := le_trans (mul_le_mul_of_nonneg_right u_pow_pos pe_nonneg) power_bound_12
  have hNe : N * e ≤ (P + 1) * e := mul_le_mul_of_nonneg_right scalar_point_eq_zero he0
  have hee : e * e ≤ P * e := mul_le_mul_of_nonneg_right (he1.trans hP1) he0
  have h_e_le_pe : e ≤ P * e := le_mul_of_one_le_left he0 hP1
  have homogeneous_form_eval_diophantine_approximation_main_2 : e * v ≤ t / 19 * v := mul_le_mul_of_nonneg_right (by linarith) cons_le_sum_pairs
  have hv' : v ^ 2 ≤ t / 19 * v + 3 * t ^ 2 / 19 := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (v - t) * (v + 18 * t / 19) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem main_sieve_error_bound_sieve_error_lower_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q']
    [NeZero Q] [NeZero Q₂] {b : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, sieve_condition sc → θ ≤ 1 → (∀ m μ, b m μ ≤ θ) → q' ∣ q →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.field_sieve_data sc Q b) → Nonempty (w.field_sieve_data sc Q₂ b) → (∃ ζ' : structure_with_cell_distance_bound w sc q' b, approximation_structure_zmod_equidistribution_main ζ') →
    ∀ {h_cell_bound_b : structure_with_cell_distance_bound w sc q b}, approximation_structure_zmod_equidistribution_main h_cell_bound_b → ∀ X : product_finite_type → ZMod q, uniform_random_variable X →
      norm_from_origin ((scale_tower θ h_cell_bound_b.toapproximation_data_field_sieve_construction).Y X) ≤ sc.T ^ (-(1 / 20 : ℝ)) := by
  refine ⟨4, ?_⟩
  intro w sc q q' Q Q₂ _ _ _ _ b θ hT hθ h_eval_ne_zero_3 _hdvd hq' hQ pair_second_component hQ₂ h_q2_ne_q ⟨J⟩ ⟨J₂⟩ ⟨ζ', hζ'⟩ h_cell_bound_b h_transitive X hX
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he0 : 0 ≤ sieve_decay_power sc 2 := Real.rpow_nonneg (by linarith) _
  obtain ⟨X', h_property_3⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.extension_of_property (Θ := ZMod q') X hX
  have h_proper_analytic_22 : uniform_random_variable (shifted_pair X X') := h_property_3
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : product_finite_type → ZMod q, Z = fun o => X o - (((X' o).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have h_indep_12 : uniform_random_variable (shifted_pair Z X') := by
    convert uniform_random_variable.add_shift h_proper_analytic_22 (fun d : ZMod q' => -(((d.val : ℕ)) : ZMod q)) using 2
    rw [one_point_weighted_sum_probabilistic_independence_bounds]
    funext o
    simp [sub_eq_add_neg]
  have h_mem_z : uniform_random_variable Z := h_indep_12.fst_2
  have h_comp_data : uniform_random_variable X' := h_indep_12.snd
  have indep_pair_5 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep Z X' := h_indep_12.indep_2
  have indep_pair : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep X X' := h_proper_analytic_22.indep_2
  have hXZ : (fun o => Z o + (((X' o).val : ℕ) : ZMod q)) = X := by
    funext o
    simp [one_point_weighted_sum_probabilistic_independence_bounds]
  have h_approx_cond_14 : shift_label Z ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ X') = X := by
    funext o
    simp [shift_label, one_point_weighted_sum_probabilistic_independence_bounds]
  have approximation_bound_4 : (q' : ℝ) ≤ q :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)).trans hq'
  have h_mem_3 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)).trans hQ
  have q_ne_zero_6 : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos q')
  have hH : H X' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_comp_data.H, ZMod.card]
    exact (Real.log_le_log q_ne_zero_6 (approximation_bound_4.trans h_mem_3)).trans pair_second_component
  have hκ : ∀ d : ZMod q', |(((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) d : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro d
    have hd : (d.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans hq'
  have hfX : stabilizer_of_coloring X (h_cell_bound_b.Y X) := h_cell_bound_b.fix X hX
  have h_linear_indep : stabilizer_of_coloring Z (h_cell_bound_b.Y Z) := h_cell_bound_b.fix Z h_mem_z
  have h_iso_ext : stabilizer_of_coloring X' (θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') := (fixed_set_of_cocycle_nonempty_closed X').1.smul θ _ (W_Z_satisfies_predicate h_comp_data.1)
  have hfst : ∀ {Γ Δ : Type} (E : product_finite_type → Γ) (E' : product_finite_type → Δ), measurable_wrt E (shifted_pair E E') :=
    fun E E' ω ω' h => congrArg Prod.fst h
  have hsnd : ∀ {Γ Δ : Type} (E : product_finite_type → Γ) (E' : product_finite_type → Δ), measurable_wrt E' (shifted_pair E E') :=
    fun E E' ω ω' h => congrArg Prod.snd h
  have h_coloring_independence : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (h_cell_bound_b.Y X ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') :=
    stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ((fixed_set_of_cocycle_nonempty_closed (shifted_pair X X')).1.box _ (hfX.mono (hfst X X')) _ (h_iso_ext.mono (hsnd X X'))) h_proper_analytic_22.1
  have h_stabilizer_bounds_2 : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (h_cell_bound_b.Y Z ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') :=
    stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ((fixed_set_of_cocycle_nonempty_closed (shifted_pair Z X')).1.box _ (h_linear_indep.mono (hfst Z X')) _ (h_iso_ext.mono (hsnd Z X'))) h_indep_12.1
  have h1 := distance_bound_shifted_characters (ζ := h_cell_bound_b) (θ := θ) h_eval_ne_zero_3 hθ hQ pair_second_component hT J hQ₂ h_q2_ne_q J₂ h_transitive h_comp_data.1 h_comp_data hH h_mem_z indep_pair_5
    (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) hκ
  rw [h_approx_cond_14] at h1
  have c_le_x : step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X) := by
    rw [op_commutativity, flow_shift_identity h_comp_data indep_pair.symm hfX le_rfl, tsub_self, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_commutativity, normed_smul_metric_space.op_zero_right]
  have h_intro_13 : step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z) := by
    rw [op_commutativity, flow_shift_identity h_comp_data indep_pair_5.symm h_linear_indep le_rfl, tsub_self, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_commutativity, normed_smul_metric_space.op_zero_right]
  have moller_column_decomposition : dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) ≤ sieve_decay_power sc 2 := by
    have h := flow_is_contraction h_coloring_independence h_stabilizer_bounds_2 θ
    rw [c_le_x, h_intro_13] at h
    exact h.trans h1
  have hfu : stabilizer_of_coloring Z (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) := flow_preserves_measurability h_mem_z.1 h_linear_indep θ
  have hcell := dist_bound_crt (ζ := h_cell_bound_b) (ζ' := ζ') hq' hQ pair_second_component hT J h_transitive hζ' h_indep_12
  rw [hXZ] at hcell
  have hind : inner_product_form (ζ'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) =
      inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) :=
    convex_finset_sum_and_digit_independence.inner_bary_indep indep_pair_5.symm (zero_implies_vanishing_under_hypothesis w.A.prod (ζ'.mean X' h_comp_data)) (ζ'.fix X' h_comp_data)
      (W_Z_satisfies_predicate h_mem_z.1) hfu
  have height_product_bound_height_invariance_and_dependence := additive_pairing (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) (h_cell_bound_b.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
  rw [inner_symm_normed_cone_structure _ (h_cell_bound_b.Y X), inner_symm_normed_cone_structure _ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z), inner_symm_normed_cone_structure _ (h_cell_bound_b.Y X ⊞₂ _)] at height_product_bound_height_invariance_and_dependence
  have norm_inv_two_rat_le_one := inner_mixed_difference_bound (h_cell_bound_b.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (ζ'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
    (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) 0
  rw [inner_zero_right_normed_cone_structure_3, inner_zero_right_normed_cone_structure_3] at norm_inv_two_rat_le_one
  have h_v_nonneg : 0 ≤ dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) 0 := dist_nonneg
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_right hcell h_v_nonneg
  have h2 : inner_product_form (h_cell_bound_b.Y X) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) ≤
      sieve_decay_power sc 2 * dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) 0 := by
    linarith
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  have hfw : stabilizer_of_coloring X (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) := flow_preserves_measurability hX.1 hfX θ
  have periodic_implies : exists_coloring_stabilizer_probabilistic_independence_bounds_3 (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) := stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hfw hX.1
  have hpc := projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed X).1 (fixed_set_of_cocycle_nonempty_closed X).2 (h_cell_bound_b.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
  have exists_lift_with_decomposition : inner_product_form (h_cell_bound_b.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) =
      norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) ^ 2 := by
    rw [eq_G_minus hB hfX θ]
    exact hpc.2.1
  have base_result_concludes_main_package : B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ B.top w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := by
    rw [op_commutativity]
    exact partition_block.top_relation B
  have hp : valid_params_probabilistic_independence_bounds (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (B.top w.A.toadmissible_structure_entropy_decomposition_determinant) (h_cell_bound_b.Y X) := by
    have h := modular_pair_constructions.top_apply_eq (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (modular_pair_constructions.is_implies_measurable hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (valid_params_probabilistic_independence_bounds.scalar_multiple_compatibility base_result_concludes_main_package hp 0 θ).2
  rw [zero_add, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right] at hsplit
  have h_nonneg_56 : 0 ≤ inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) :=
    nonneg_pairing_probabilistic_independence_bounds_3 constant_map_is_equimeasurable le_constant_map hX periodic_implies
  have h3 : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) ^ 2 ≤ inner_product_form (h_cell_bound_b.Y X) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) := by
    have hb := additive_pairing (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) (h_cell_bound_b.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
      (θ • B.top w.A.toadmissible_structure_entropy_decomposition_determinant)
    rw [hsplit, inner_symm_normed_cone_structure _ (h_cell_bound_b.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant), exists_lift_with_decomposition, inner_symm_normed_cone_structure _ (θ • B.top w.A.toadmissible_structure_entropy_decomposition_determinant),
      inner_smul_left_nnreal, partition_block.Is.top (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB, inner_symm_normed_cone_structure _ (h_cell_bound_b.Y X)] at hb
    nlinarith [mul_nonneg θ.coe_nonneg h_nonneg_56]
  have hq3 := inner_mixed_difference_bound (h_cell_bound_b.Y X) 0 (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z))
  rw [zero_cone_shift_subtraction_properties, zero_cone_shift_subtraction_properties] at hq3
  have distance_triangle_ineq : dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) 0 ≤
      dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) +
        dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) 0 := by
    linarith [dist_triangle (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) 0,
      dist_comm (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y Z)) (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X))]
  have valuation_bound_submodule_2 : 0 ≤ dist (h_cell_bound_b.Y X) 0 := dist_nonneg
  have hw0 : 0 ≤ dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) 0 := dist_nonneg
  have m_ge_three := mul_le_mul_of_nonneg_left moller_column_decomposition valuation_bound_submodule_2
  have exp_inv_level_two := mul_le_mul_of_nonneg_left (add_le_add_left moller_column_decomposition (dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) 0)) he0
  have h_max_lt_chain := mul_le_mul_of_nonneg_left distance_triangle_ineq he0
  have boolean_component_weight : norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) ^ 2 ≤
      sieve_decay_power sc 2 * (norm_from_origin (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (h_cell_bound_b.Y X)) + sieve_decay_power sc 2) + norm_from_origin (h_cell_bound_b.Y X) * sieve_decay_power sc 2 := by
    show dist _ 0 ^ 2 ≤ sieve_decay_power sc 2 * (dist _ 0 + sieve_decay_power sc 2) + dist (h_cell_bound_b.Y X) 0 * sieve_decay_power sc 2
    change norm_from_origin _ ^ 2 ≤ _ at h3
    change dist _ 0 ^ 2 ≤ _ at h3
    linarith
  obtain ⟨Y₀, h_trace_mem⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.extension_of_property (Θ := ZMod Q) X hX
  have hg := (spectral_character_approximation.zmod_equidistribution_main.norm_associativity_integrability.log_bound_norm_associativity_integrability J (uniform_random_variable.snd (h_trace_mem : uniform_random_variable (shifted_pair X Y₀)))).trans hT.2.1
  have hN : norm_from_origin (h_cell_bound_b.Y X) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) + 1 / sc.T := by
    have := (abs_le.1 (h_transitive.sq_norm_eq_integral_sq X hX)).2
    linarith
  exact decay_inequality_v_le_T_neg_half hT.1 (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) hN boolean_component_weight

end spectral_character_approximation.zmod_equidistribution_main.sieve_error_lower_bound
