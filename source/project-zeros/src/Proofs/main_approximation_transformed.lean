module
public import Proofs.field_approximation
public import Proofs.rational_point_existence
public import Proofs.entropy_energy_bound
public import Proofs.shifted_derivative_independence
public import Proofs.house_bound_small_generators
public import Proofs.field_ext_property_implies
public import Proofs.uniform_random_var_equiv
public import Proofs.kernel_equivariance_local
public import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

namespace large_construction_data
variable (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2) {X : κ × Fin D.N → product_finite_type → vec_mod_q w.D rho_image_in_ball_2}

open Classical in
theorem main_approximation_theorem_algebraic_independence_transformed_family (hX : uniform_random_variable fun o i => X i o) {y_coord Y_function_t_eq_s_plus_one ŷ type_e : w.W.M.F} {tiling_type : Type} [Fintype tiling_type] {Z : product_finite_type → tiling_type}
    {R B B₁ B₂ δ κ' ρ E E₀ U₁ U₂ : ℝ}
    (hyA : w.IsRat y_coord R B) (h_choose_4 : w.IsRat Y_function_t_eq_s_plus_one R B) (h_val_bound_6 : w.corrected_integral_def (D.ν X) y_coord ≤ U₁) (h_dep : w.corrected_integral_def (D.ν X) Y_function_t_eq_s_plus_one ≤ U₂)
    (h_val_nonneg : dist y_coord (w.multi_sieve_apply (fun i : κ × Fin D.N => D.approx_condition i.1) (fun i o => reduce_mod_n (bounding_function_computation_height_and_lattice_definitions i.1) (X i o))) ≤ E)
    (d_le_b : dist Y_function_t_eq_s_plus_one (w.multi_sieve_apply (fun i : κ × Fin D.N => D.JB i.1) X) ≤ E)
    (hΦ₁ : w.approximation_sequence (kernel_quotient_path_construction w.W fun o i => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (X i o)) R B₁ δ)
    (hΦ₂ : w.approximation_sequence (kernel_quotient_path_construction w.W fun o i => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)) R B₁ δ)
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o => ((fun i => X i o), Z o))
    (term_jevnby : is_nonpositive_on_special_set ŷ ∧ ŷ.step_mean = 0 ∧ stabilizer_of_coloring (fun o i => X i o) ŷ) (h_disjoint_surj_4 : dist (D.field_construction_matrix X) ŷ ≤ E₀)
    (hS : is_nonpositive_on_special_set type_e ∧ type_e.step_mean = 0 ∧ stabilizer_of_coloring Z type_e)
    (h_pair_9 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.supported_by_K_only * R * Real.log (100 * R / δ)) ∧
      exists_renaming_stabilizer_probabilistic_independence_bounds_3 S₁ ∧ dist S₁ type_e ≤ κ')
    (hFa : ∃ f : w.W.M.F, w.IsRat f (22 * R + 56) B₂ ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 f ∧ dist f (ρ.toNNReal • D.build_matrix_field X) ≤ κ')
    (hcap : ∀ p ∈ D.Ps, (w.pair_equiv_fin_mul p).b (ŷ ⊞₂ type_e) ((D.ν X).n p) ≤
      ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.ne_pair_subtype i.1)) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
      D.g.β / D.scale_params_2.T)
    (hip : inner_product_form (ŷ ⊞₂ type_e) (D.build_matrix_field X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.ne_pair_subtype i.1)) +
      Fintype.card κ * D.N / D.scale_params_2.T)
    (h_red : norm_from_origin (ŷ ⊞₂ type_e) ^ 2 ≤ D.scale_params_2.T ^ 9)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ')
    (h_kappa_ge_one : κ' ≤ 1) (hρ : 0 < ρ) (hE : 0 ≤ E) (h_nonneg_sqrt : 0 ≤ E₀) :
    let R' := 22 * R + 56
    let B' := 2 * B + 2 * B₁ + 100 * w.supported_by_K_only * R * Real.log (100 * R / δ)
    let filtered_submodule_sequence := w.weighted_log_distance (D.ν X)
    0 ≤ U₁ + U₂ + 2 * B₁ + B₂ + 100 * w.supported_by_K_only * R * Real.log (100 * R / δ) + 30 * δ * filtered_submodule_sequence +
      ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.scale_params_2.T) +
      ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * (Fintype.card κ * D.N / D.scale_params_2.T + D.scale_params_2.T ^ 9 / (2 * ρ))) +
      100 * w.supported_by_K_only ^ 3 * R' * Real.log (100 * w.supported_by_K_only * R' * (B' + B₂ + 3) / κ') ^ 2 +
      10 * w.supported_by_K_only * (2 * E + 30 * δ + E₀ + κ') * filtered_submodule_sequence := by
  dsimp only
  have h_aeval_zero_2 : Loc (fun o (i : κ × Fin D.N) => X i o) := hX.1
  have sep_implies_finite : Indep (fun o (i : κ × Fin D.N) => X i o) Z := uniform_random_variable.indep_2 one_point_weighted_sum_probabilistic_independence_bounds
  have step_mean_zero_11 : (kernel_quotient_path_construction w.W fun o (i : κ × Fin D.N) => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (X i o)).step_mean = 0 :=
    (w.W.F_d_vanishes (kernel_quotient_valid (h_aeval_zero_2.comp fun x (i : κ × Fin D.N) => quotient_mod_v (bounding_function_computation_height_and_lattice_definitions i.1) (D.v' i.1) (x i)))).1
  have h_phi2_mean_zero : (kernel_quotient_path_construction w.W fun o (i : κ × Fin D.N) => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (bounding_function_computation_height_and_lattice_definitions i.1) (X i o)).step_mean = 0 :=
    (w.W.F_d_vanishes (kernel_quotient_valid (h_aeval_zero_2.comp fun x (i : κ × Fin D.N) => split_with_pre_reduce w.m0 (D.M i.1) D.v₁ (bounding_function_computation_height_and_lattice_definitions i.1) (x i)))).1
  obtain ⟨y, hyR, h_directed, hyU⟩ := partial_rref_form.gray_code_list w (D.ν X) hyA h_choose_4 h_val_bound_6 h_dep h_val_nonneg d_le_b step_mean_zero_11 h_phi2_mean_zero hΦ₁ hΦ₂ hR hδ hδ1
  have h_dist_bound_29 : dist y ŷ ≤ 2 * E + 30 * δ + E₀ := by
    have h1 : dist y (D.field_construction_matrix X) ≤ 2 * E + 30 * δ := h_directed
    linarith [dist_triangle y (D.field_construction_matrix X) ŷ]
  have supported_by_k_3 : 0 ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have nonvanishing_log_representation : 0 ≤ Real.log (100 * R / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hB' : 0 ≤ 2 * B + 2 * B₁ + 100 * w.supported_by_K_only * R * Real.log (100 * R / δ) := by
    have : 0 ≤ 100 * w.supported_by_K_only * R * Real.log (100 * R / δ) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) supported_by_k_3) (by linarith : (0:ℝ) ≤ R)) nonvanishing_log_representation
      exact this
    linarith
  have hwt : ∀ p : place_type_measure_minkowski_constructions L, 0 ≤ w.normalized_log_norm_field_ext_galois_submodule p := fun p =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.prop.one_lt.le)) (Nat.cast_nonneg _)
  have ha₂ : 0 ≤ D.a₂ :=
    le_trans (div_nonneg D.g.beta_pos_x.le (by linarith [D.sc.sc_T_lower_bound])) D.beta_ratio_le
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := support_of_finite_product_eq _ _
  have hn : ∀ p ∈ (D.ν X).supp, (D.ν X).n p = (w.pair_equiv_fin_mul p).base_point (D.place_scaled_matrix X p) := fun p hp =>
    mk_finite_support_n_at_prime _ (hsupp ▸ hp)
  have hP₂ : ∀ p ∈ D.P₂, D.place_scaled_matrix X p = D.a₂.toNNReal • D.build_matrix_field X := fun p hp => by
    have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.ps_disjoint_p2 hp
    simp only [large_construction_data.place_scaled_matrix, if_neg hp']
  obtain ⟨hF0, h_rank_function, h_remaining_6⟩ := D.special_transform_properties hX
  have hyf : exists_renaming_stabilizer_probabilistic_independence_bounds_3 y := Ext.finite_step_range_condition.field_ext_property_implies hyR.fin
  have key := partial_rref_form.main_inequality_bound_entropy_energy_bounds w.tomasking_structure w.entropy_admissible h_aeval_zero_2 sep_implies_finite.2.1 sep_implies_finite (D.ν X) D.ps_disjoint_p2 hsupp (D.place_scaled_matrix X) hn
    (fun p _ => ⟨D.transformed_family_has_property hX p, D.transformed_family_bound hX p, D.transformed_family_relation hX p⟩) hP₂ hF0 h_rank_function h_remaining_6 le_rfl hyR hyf h_dist_bound_29
    term_jevnby.1 term_jevnby.2.1 term_jevnby.2.2 hyU hS.1 hS.2.1 hS.2.2 h_pair_9 hFa (by linarith) hB' hB₂ (by linarith) hκ h_kappa_ge_one
    (Real.toNNReal_pos.mpr hρ)
  rw [Real.coe_toNNReal _ ha₂, Real.coe_toNNReal _ hρ.le] at key
  have h1 : ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (w.pair_equiv_fin_mul p).b (ŷ ⊞₂ type_e) ((D.ν X).n p) ≤
      ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.ne_pair_subtype i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 : ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * (inner_product_form (ŷ ⊞₂ type_e) (D.build_matrix_field X) + norm_from_origin (ŷ ⊞₂ type_e) ^ 2 / (2 * ρ))) ≤
      ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.ne_pair_subtype i.1)) +
        Fintype.card κ * D.N / D.scale_params_2.T) + D.scale_params_2.T ^ 9 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha₂) (hwt p)
    have := div_le_div_of_nonneg_right h_red (by positivity : (0:ℝ) ≤ 2 * ρ)
    linarith
  have h3 := D.log_sum_bound_by_entropy hX
  have h4 : ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ i : κ × Fin D.N, D.weight_function_algebraic_independence_transformed_family i.1 p * Real.log (Nat.card (D.ne_pair_subtype i.1)) =
      ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.ne_pair_subtype i.1)) +
      ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.ne_pair_subtype i.1))) := by
    rw [Finset.sum_union D.ps_disjoint_p2]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [large_construction_data.weight_function_algebraic_independence_transformed_family, if_pos hp]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.ps_disjoint_p2 hp
      simp only [large_construction_data.weight_function_algebraic_independence_transformed_family, if_neg hp', if_pos hp, Finset.mul_sum]
  have h5 : ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.ne_pair_subtype i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T) =
      ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.scale_params_2.T) +
      ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.ne_pair_subtype i.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    congr 1
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have reduction_coordinate_height_dichotomy : ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.ne_pair_subtype i.1)) +
        Fintype.card κ * D.N / D.scale_params_2.T) + D.scale_params_2.T ^ 9 / (2 * ρ))) =
      ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * (Fintype.card κ * D.N / D.scale_params_2.T + D.scale_params_2.T ^ 9 / (2 * ρ))) +
      ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.ne_pair_subtype i.1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith [key, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy]

end large_construction_data
end additive_combinatorics_sieve.Field.field_galois_approximation
