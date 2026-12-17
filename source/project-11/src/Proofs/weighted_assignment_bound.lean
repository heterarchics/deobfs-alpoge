import Proofs.bilinear_form_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)
open Function

section Extend

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {σ σ' : Type} [Fintype σ] [Fintype σ']

private theorem extend_injective_reindex_sum {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0)
    (F : σ' → ℝ) : ∑ x, ((extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · simp [extend_apply' _ _ _ hx]
  · rw [hf.extend_apply]

private theorem extend_bilinear_form_expansion [DecidableEq σ'] (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {f : σ → σ'} (hf : Injective
    f)
    (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    lattice_approximation.bilinear_form_sum_lattice_approximation S (fun x => ((extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, inner_product_of_up_maps_formula σ' n S.κ (Prod.map f id p) y * b y := by
  simp_rw [lattice_approximation.bilinear_form_sum_lattice_approximation, mul_assoc, ← Finset.mul_sum]
  exact extend_injective_reindex_sum (hf.prodMap injective_id) w _

private theorem extend_preserves_weighted_sum [DecidableEq σ] [DecidableEq σ'] (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {f : σ → σ'}
    (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    lattice_approximation.sqrt_bilinear_difference_lattice_approximation S (extend (Prod.map f id) w 0) 0 = lattice_approximation.sqrt_bilinear_difference_lattice_approximation S w 0 := by
  simp only [lattice_approximation.sqrt_bilinear_difference_lattice_approximation, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [extend_bilinear_form_expansion S hf, lattice_approximation.bilinear_form_sum_lattice_approximation]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  simp_rw [mul_comm (inner_product_of_up_maps_formula σ' n S.κ _ _), extend_injective_reindex_sum (hf.prodMap injective_id),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [inner_product_of_up_maps_formula, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
  ring

end Extend

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [Fintype ι] [DecidableEq ι] in
private theorem k_function_expansion {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.weighted_sum_decaying_lambda_parameters z a = ∑ p, (a p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * z p.1) := by
  simp only [parameter_data_structure.weighted_sum_decaying_lambda_parameters, measure_minkowski_constructions.top_val, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem level_kappa_z_bound (h : K.parameter_constraints_decaying_lambda_parameters) {m z : ℝ} (hm : m ≤ K.Q)
    (norm_nonneg_z : 0 ≤ z) (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.level.κ * z ≤ K.lam_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11) := by
  have h_nonneg_expression := K.level.kappa_nonneg
  have hκ : K.level.κ ≤ 2 / 5 * K.lam_constant ^ 2 := h.sqrt_three_tau_power_plus_tau_h.2.1.trans h.sqrt_three_tau_power_plus_tau_h.2.2
  have hQ := h.Q_pos
  calc m * K.level.κ * z
      ≤ K.Q * (2 / 5 * K.lam_constant ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by gcongr
    _ = K.lam_constant ^ 2 * ((K.Q : ℝ) ^ 1 * (K.J / (K.Q : ℝ) ^ 12)) := by ring
    _ = _ := by rw [h.Q_pow_mul_div_cancel K.J (a := 1) (i := 11) (j := 12) rfl]

private theorem weighted_term_bound (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) {ℓ : ℝ}
    (hℓ : K.scaled_J_constant - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : partition_block dep → ℝ≥0) (p : is_norm_on_R2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * (((p.2 : ℕ) + 1) * K.level.κ * node_weight_diophantine_approximation_construction K dep (promote_node K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) * ∑ y, inner_product_of_up_maps_formula (extended_index_type_diophantine_approximation_construction K dep) n K.level.κ
          (Prod.map (promote_node K dep τ) id p) y * (full_weighted_coefficient K dep τ y : ℝ)) +
        (G.wt dep s t p : ℝ) * (K.lam_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11)) := by
  obtain ⟨⟨β, b⟩, j⟩ := p
  set S := ∑ y, inner_product_of_up_maps_formula (extended_index_type_diophantine_approximation_construction K dep) n K.level.κ
    (Prod.map (promote_node K dep τ) id ((β, b), j)) y * (full_weighted_coefficient K dep τ y : ℝ)
  have hκ := K.level.kappa_nonneg
  have left_kernel_of_one_minus_eps := h.j_positive.le
  have gram_det_result : ∀ x y, 0 ≤ inner_product_of_up_maps_formula (extended_index_type_diophantine_approximation_construction K dep) n K.level.κ x y := fun x y => by
    unfold inner_product_of_up_maps_formula; split_ifs <;> positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (gram_det_result _ _) (full_weighted_coefficient K dep τ y).2
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.scaled_J_constant :=
    div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (h.Q_pow_positive 13) (h.Q_pow_monotone (by norm_num))
  have nonneg_l : 0 ≤ ℓ := by linarith
  by_cases hj : (j : ℕ) = G.partition_block.snd_2 β
  swap
  · simp [G.wt, hj]
  suffices key : (((j : ℕ) : ℝ) + 1) * K.level.κ * node_weight_diophantine_approximation_construction K dep (promote_node K dep τ (β, b)) ≤
      ℓ * S + K.lam_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11) by
    exact (mul_le_mul_of_nonneg_left key (G.wt dep s t ((β, b), j)).coe_nonneg).trans_eq (by ring)
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := le_trans (by exact_mod_cast j.isLt) h.Q_geq_n
  obtain ⟨h_log_height_nonneg_3, hP0, norm_map_le_x, h_w_nonneg, hW⟩ := h.good_seq_iterated_bound
  cases b with
  | true =>
    have hc := level_kappa_z_bound h hm h_log_height_nonneg_3 (by linarith)
    exact le_add_of_nonneg_of_le (mul_nonneg nonneg_l hS) hc
  | false =>
    obtain ⟨-, hr, -⟩ := weight_two_sided_bounds hs (G.partition_block.fst_2 β)
    have hr' : (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hr
    set r : ℝ := (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have log_height_bound : (((j : ℕ) : ℝ) + 1) * K.level.κ * r ≤ S := by
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun y _ => mul_nonneg (gram_det_result _ y)
        (full_weighted_coefficient K dep τ y).2) (Finset.mem_univ (promote_node K dep τ (β, false), j)))
      simp [false_case_composition hs, inner_product_of_up_maps_formula, indicator_nnr, hj, r]
    have hz : K.scale_param_2 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have norm_inv_two_real_le_one : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        linarith [h.Q_pow_ge_one 13]
      have iterate_succ_eq : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        rw [← h.Q_pow_mul_div_cancel K.J (a := 13) (i := 47) (j := 60) rfl, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right norm_inv_two_real_le_one (div_nonneg left_kernel_of_one_minus_eps (h.Q_pow_positive 60).le)
      linarith [h.div_Q_pow_anti_le left_kernel_of_one_minus_eps (i := 12) (j := 47) (by norm_num)]
    have h_poly_eval_zero : 0 ≤ K.scale_param_2 := by linarith [div_nonneg left_kernel_of_one_minus_eps (h.Q_pow_positive 12).le]
    have hc := level_kappa_z_bound h hm (by positivity) hz
    have inv_in_set := mul_le_mul hℓ log_height_bound (by positivity) nonneg_l
    rw [show node_weight_diophantine_approximation_construction K dep (promote_node K dep τ (β, false)) = K.scale_param_2 + r * K.scaled_J_constant from
      weight_linear_in_index β hr]
    nlinarith

theorem existence_of_bounded_weighted_assignment (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) (N : ℕ)
    (s t : partition_block dep → ℝ≥0) (ℓ : ℝ) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hℓ : K.scaled_J_constant - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) :
    ∃ a : extended_index_type_diophantine_approximation_construction K dep × Fin n → ℝ≥0,
      (∀ α j, a (promote_node K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
      (∀ x, x.1 ∉ Set.range (promote_node K dep τ) → a x = 0) ∧
      lattice_approximation.sqrt_bilinear_difference_lattice_approximation K.level a 0 ≤ N * (K.Q * K.lam_constant) ∧
      N * (K.weighted_sum_decaying_lambda_parameters (node_weight_diophantine_approximation_construction K dep ∘ promote_node K dep τ) (G.wt dep s t) -
          2 * K.decaying_lambda 10 * K.lam_constant * K.J) ≤
        ℓ * lattice_approximation.bilinear_form_sum_lattice_approximation K.level
            (fun x => (a x : ℝ)) fun x => (full_weighted_coefficient K dep τ x : ℝ) := by
  have hf := encoding_map_injective_diophantine_approximation_construction hs
  obtain ⟨hgd, hsum⟩ := level_count_and_weight_sum_bound h hs N s t hst
  refine ⟨extend (Prod.map (promote_node K dep τ) id) ((N : ℝ≥0) • G.wt dep s t)
    (0 : extended_index_type_diophantine_approximation_construction K dep × Fin n → ℝ≥0),
    fun α j => (hf.prodMap injective_id).extend_apply _ _ (α, j),
    fun x hx => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p.1, congrArg Prod.fst hp⟩, ?_, ?_⟩
  · rw [extend_preserves_weighted_sum K.level hf]
    refine hgd.trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    nlinarith [mul_pos h.Q_pos h.lam_constant_positive]
  · rw [extend_bilinear_form_expansion K.level hf, k_function_expansion]
    have hc : K.lam_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11) * (2 * K.Q) =
        2 * K.decaying_lambda 10 * K.lam_constant * K.J := by
      have := h.Q_pos.ne'
      rw [K.sequence_formula]
      field_simp
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => weighted_term_bound h hs hℓ s t p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hle
    have top_val_eq := mul_le_mul_of_nonneg_left hsum (by have := h.j_positive; positivity :
      0 ≤ K.lam_constant ^ 2 * (K.J / (K.Q : ℝ) ^ 11))
    rw [← hc]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, comp_apply,
      mul_assoc, ← Finset.mul_sum] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle N.cast_nonneg,
      mul_le_mul_of_nonneg_left top_val_eq N.cast_nonneg]

end multivariate_polynomial_homogeneous.scale_params
