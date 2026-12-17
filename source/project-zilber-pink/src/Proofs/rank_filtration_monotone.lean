module
public import Proofs.stability_under_polynomials
import Proofs.bidiagonal_valuation_decomp

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace integral_element_structure
variable (𝔟 approx_extension : integral_element_structure M)
private theorem rank_monotone_in_submodule {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) : finite_strict_complete_distance.theta_log_map A ≤ finite_strict_complete_distance.theta_log_map B :=
  finite_strict_complete_distance.val_strictMono_x.monotone h
private theorem mapped_basis_bounded_by_lattice (p : K × K) (e : ℕ) : (𝔟.b e).map (row_vector_from_pair p e) ≤ 𝔟.box_sum_over_finite_set p :=
  le_iSup (fun e => (𝔟.b e).map (row_vector_from_pair p e)) e
theorem rank_increment_formula {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (M := M) ((𝔟.b (e + 1)).map (row_vector_from_pair p (e + 1))) = finite_strict_complete_distance.theta_log_map (𝔟.b (e + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b e) := by
  have h := linear_product_factorization_valuations.decomposition_linear_product_factorization_valuations (M := M) hp (𝔟.b (e + 1))
  rw [𝔟.sat _ _ e (linear_product_factorization_valuations.swap_neg_nonzero hp)] at h
  linarith
theorem evaluation_mono {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (row_vector_from_pair p e) :=
  linear_product_factorization_valuations.evaluation_mono 𝔟.sat.mul hp
private theorem one_zero_neq_zero : ((1 : K), (0 : K)) ≠ 0 := by simp

private theorem c_difference_monotone : Monotone fun e => finite_strict_complete_distance.theta_log_map (𝔟.b (e + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b e) := fun i j hij => by
  simp only [← 𝔟.rank_increment_formula one_zero_neq_zero]
  exact rank_monotone_in_submodule (𝔟.evaluation_mono one_zero_neq_zero (by omega : i + 1 ≤ j + 1))
private theorem rank_increment_bdd_above : BddAbove (Set.range fun e => finite_strict_complete_distance.theta_log_map (𝔟.b (e + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b e)) :=
  ⟨finite_strict_complete_distance.theta_log_map (⊤ : M.Sub Unit),
      by rintro _ ⟨e, rfl⟩; exact (𝔟.rank_increment_formula one_zero_neq_zero e).ge.trans (rank_monotone_in_submodule le_top)⟩
theorem tendsto_b_step_to_step_size : Tendsto (fun e => finite_strict_complete_distance.theta_log_map (𝔟.b (e + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b e)) atTop (𝓝 𝔟.rank_in_subset) :=
  tendsto_atTop_ciSup 𝔟.c_difference_monotone 𝔟.rank_increment_bdd_above
private theorem b_step_diff_le_step_size (e : ℕ) : finite_strict_complete_distance.theta_log_map (𝔟.b (e + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b e) ≤ 𝔟.rank_in_subset := le_ciSup 𝔟.rank_increment_bdd_above e
theorem norm_of_eq_step_size {p : K × K} (hp : p ≠ 0) : finite_strict_complete_distance.theta_log_map (𝔟.box_sum_over_finite_set p) = 𝔟.rank_in_subset :=
  tendsto_nhds_unique (((valued_complete_lattice.monotone_val_tendsto_iSup (𝔟.evaluation_mono hp)).comp
      (tendsto_add_atTop_nat 1)).congr
    fun e => 𝔟.rank_increment_formula hp e) 𝔟.tendsto_b_step_to_step_size
private theorem smul_le_2 (p : K × K) (c : K) : 𝔟.box_sum_over_finite_set (c • p) ≤ 𝔟.box_sum_over_finite_set p := iSup_mono fun e => by
  rw [linear_product_factorization_valuations.smul_linear_product_factorization_valuations]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matrix_vec_mul_smul]
  exact Submodule.smul_mem _ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩)
theorem smul_eq_filtration_winding_number_lattice (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.box_sum_over_finite_set (c • p) = 𝔟.box_sum_over_finite_set p :=
  le_antisymm (𝔟.smul_le_2 p c)
      (by simpa [smul_smul, inv_mul_cancel₀ hc] using 𝔟.smul_le_2 (c • p) c⁻¹)
theorem monotone_in_height_filtration_winding_number_lattice {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) (p : K × K) : 𝔟.box_sum_over_finite_set p ≤ approx_extension.box_sum_over_finite_set p :=
  iSup_mono fun e => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (le_iff_forall_b_le.1 h e)
theorem monotone_e_step_size_minus_norm_b : Monotone fun e : ℕ => e * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by have := 𝔟.b_step_diff_le_step_size e; push_cast; linarith
private theorem log_bound_by_cubic (e : ℕ) : finite_strict_complete_distance.theta_log_map (𝔟.b e) ≤ e * 𝔟.rank_in_subset := by
  have h := 𝔟.monotone_e_step_size_minus_norm_b (Nat.zero_le e)
  have h0 := linear_product_factorization_valuations.size_zero_submodule_is_zero (𝔟.b 0)
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith
theorem digit_extraction_is_nonnegative : 0 ≤ 𝔟.digit_weighted_with_piecewise_gamma := Real.iSup_nonneg fun e => by linarith [𝔟.log_bound_by_cubic e]
theorem bdd_above_condition.limit_converges_to_c {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    Tendsto (fun e : ℕ => e * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (𝔟.b e)) atTop (𝓝 𝔟.digit_weighted_with_piecewise_gamma) := tendsto_atTop_ciSup 𝔟.monotone_e_step_size_minus_norm_b h
private theorem bdd_above_condition.e_step_size_minus_norm_b_le {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (e : ℕ) : e * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (𝔟.b e) ≤ 𝔟.digit_weighted_with_piecewise_gamma :=
  le_ciSup h e
private theorem bounded_gap_implies {𝔟 : integral_element_structure M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (𝔟.b e) ≤ C) :
    𝔟.bdd_above_condition ∧ 𝔟.digit_weighted_with_piecewise_gamma ≤ C := ⟨⟨C, by rintro _ ⟨e, rfl⟩; exact h e⟩, ciSup_le h⟩
theorem const_eq_set (S : M.Sub Unit) (p : K × K) : (const S).box_sum_over_finite_set p = S := by
  refine le_antisymm (iSup_le fun e y hy => ?_) (le_iSup_of_le 1 fun y hy => ?_)
  · obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
    rw [show multiplicative_action_instance M.W (row_vector_from_pair p e) x = ∑ i, row_vector_from_pair p e () i • fun _ : Unit => x i from
      funext fun k => by simp [mulVec_apply_x, Finset.sum_apply, row_vector_from_pair]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((pi_mem_iff_forall _ x).1 hx i)
  · refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨fun _ => y (), (pi_mem_iff_forall _ _).2 fun _ => hy, funext fun k => ?_⟩
    simp [mulVec_apply_x, row_vector_from_pair]
private theorem const_b_norm_eq_linear (S : M.Sub Unit) (e : ℕ) : finite_strict_complete_distance.theta_log_map ((const S).b e) = e * finite_strict_complete_distance.theta_log_map S := by
  simp [const, card_pi_unit_eq_sum]
theorem const_step_size_eq_norm_S (S : M.Sub Unit) : (const S).rank_in_subset = finite_strict_complete_distance.theta_log_map S := by
  simp only [rank_in_subset, const_b_norm_eq_linear]
  push_cast
  ring_nf
  exact ciSup_const
theorem const_satisfies_with_zero_limit (S : M.Sub Unit) : (const S).bdd_above_condition ∧ (const S).digit_weighted_with_piecewise_gamma = 0 := by
  have h : ∀ e : ℕ, e * (const S).rank_in_subset - finite_strict_complete_distance.theta_log_map ((const S).b e) = 0 := fun e =>
      by rw [const_step_size_eq_norm_S, const_b_norm_eq_linear]; ring
  refine ⟨⟨0, by rintro _ ⟨e, rfl⟩; exact (h e).le⟩, ?_⟩
  simp only [digit_weighted_with_piecewise_gamma, h, ciSup_const]
theorem const_top_eval (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := pi_map_top
theorem const_bot_eval_is_bot (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := pi_bot_x
private theorem nonpos_of_n_mul_bounded {x C : ℝ} (h : ∀ k : ℕ, k * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (C / x)
  have := h k
  rw [div_lt_iff₀ (not_le.1 hx)] at hk
  linarith

private theorem rate_eq_rho_of_squeeze {𝔟 : integral_element_structure M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ finite_strict_complete_distance.theta_log_map (𝔟.b e))
    (high : ∀ e : ℕ, finite_strict_complete_distance.theta_log_map (𝔟.b e) ≤ e * ρ) : 𝔟.rank_in_subset = ρ := by
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · have sum : ∀ k : ℕ, k * (finite_strict_complete_distance.theta_log_map (𝔟.b (n + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b n)) ≤ finite_strict_complete_distance.theta_log_map (𝔟.b (n + k)) -
        finite_strict_complete_distance.theta_log_map (𝔟.b n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := 𝔟.c_difference_monotone (Nat.le_add_right n k)
        rw [← add_assoc]
        push_cast
        simp only at this
        linarith
    refine sub_nonpos.1 (nonpos_of_n_mul_bounded (C := C) fun k => ?_)
    have := sum k
    have := low n
    have := high (n + k)
    push_cast at *
    linarith
  · refine sub_nonpos.1 (nonpos_of_n_mul_bounded (C := C) fun k => ?_)
    have := low k
    have := 𝔟.log_bound_by_cubic k
    linarith

section
variable [Infinite K] {𝔟 approx_extension}
set_option linter.unusedSectionVars false
theorem meet_val_bound (𝔟 approx_extension : integral_element_structure M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.good_map_inter approx_extension).rank_in_subset ≤ finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set p ⊓ approx_extension.box_sum_over_finite_set p) := by
  rw [← norm_of_eq_step_size _ hp]
  exact rank_monotone_in_submodule (le_inf (monotone_in_height_filtration_winding_number_lattice (le_iff_forall_b_le.2 fun _ => inf_le_left) p)
      (monotone_in_height_filtration_winding_number_lattice (le_iff_forall_b_le.2 fun _ => inf_le_right) p))
private theorem norm_join_inclusion_exclusion (𝔟 approx_extension : integral_element_structure M) (e : ℕ) : finite_strict_complete_distance.theta_log_map (M := M) (𝔟.b e ⊔ approx_extension.b e) =
    finite_strict_complete_distance.theta_log_map (𝔟.b e) + finite_strict_complete_distance.theta_log_map (approx_extension.b e) - finite_strict_complete_distance.theta_log_map ((𝔟.good_map_inter approx_extension).b e) := by
  have := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (𝔟.b e) (approx_extension.b e)
  change _ = _ - finite_strict_complete_distance.theta_log_map (𝔟.b e ⊓ approx_extension.b e)
  linarith

private theorem mapped_join_norm_bound (𝔟 approx_extension : integral_element_structure M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (M := M) ((𝔟.b e ⊔ approx_extension.b e).map (row_vector_from_pair p e)) ≤ 𝔟.rank_in_subset + approx_extension.rank_in_subset - finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set p ⊓ approx_extension.box_sum_over_finite_set p) := by
  have := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (𝔟.box_sum_over_finite_set p) (approx_extension.box_sum_over_finite_set p)
  have := rank_monotone_in_submodule (M := M) (sup_le_sup (𝔟.mapped_basis_bounded_by_lattice p e) (approx_extension.mapped_basis_bounded_by_lattice p e))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
  rw [norm_of_eq_step_size _ hp, norm_of_eq_step_size _ hp] at *
  linarith
private theorem mapped_join_norm_bound_via_meet_rate (𝔟 approx_extension : integral_element_structure M) (s : OnePoint K) (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (M := M) ((𝔟.b e ⊔ approx_extension.b e).map (row_vector_from_pair (scaled_y0 s) e)) ≤ 𝔟.rank_in_subset + approx_extension.rank_in_subset - (𝔟.good_map_inter approx_extension).rank_in_subset :=
  (mapped_join_norm_bound 𝔟 approx_extension (one_point_coord_nonzero s) e).trans (by linarith [meet_val_bound 𝔟 approx_extension (one_point_coord_nonzero s)])
theorem bdd_above_condition.good_map_inter (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) : (𝔟.good_map_inter approx_extension).bdd_above_condition := by
  refine ⟨𝔟.digit_weighted_with_piecewise_gamma + approx_extension.digit_weighted_with_piecewise_gamma, ?_⟩
  rintro _ ⟨e, rfl⟩
  have := linear_product_factorization_valuations.size_le_card_times_rho (Eventually.of_forall fun s => mapped_join_norm_bound_via_meet_rate 𝔟
      approx_extension s e)
  have := norm_join_inclusion_exclusion 𝔟 approx_extension e
  have := h.e_step_size_minus_norm_b_le e
  have := h'.e_step_size_minus_norm_b_le e
  dsimp only
  linarith

theorem gen_properties_prime_ideal_variety_degree {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) (ρ C : ℝ) (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, finite_strict_complete_distance.theta_log_map (M := M) ((a e).map (row_vector_from_pair (scaled_y0 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ finite_strict_complete_distance.theta_log_map (a e)) :
    (gen a h).bdd_above_condition ∧ (gen a h).rank_in_subset = ρ ∧ (gen a h).digit_weighted_with_piecewise_gamma ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => finite_strict_complete_distance.theta_log_map (M := M) (⨆ e, (a e).map (row_vector_from_pair (scaled_y0 s) e))) cofinite (𝓝 ρ) := by
  have hle : ∀ e, a e ≤ (gen a h).b e := linear_product_factorization_valuations.le_linear_product_factorization_valuations a
  have low : ∀ e : ℕ, e * ρ - C ≤ finite_strict_complete_distance.theta_log_map ((gen a h).b e) := fun e => (hlg e).trans (rank_monotone_in_submodule (hle e))
  have hrk := rate_eq_rho_of_squeeze low (linear_product_factorization_valuations.size_of_constructed_module_le_dim_rho h homogeneous_form_eval_diophantine_approximation_main_2)
  obtain ⟨hf, hd⟩ := bounded_gap_implies (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨hf, hrk, hd, hle, linear_product_factorization_valuations.tendsto_sup_mapped_size_to_rho h homogeneous_form_eval_diophantine_approximation_main_2 hlg⟩

private theorem join_properties_filtration_winding_number_lattice (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    (𝔟.min_add_x approx_extension).bdd_above_condition ∧ (𝔟.min_add_x approx_extension).rank_in_subset = 𝔟.rank_in_subset + approx_extension.rank_in_subset - (𝔟.good_map_inter approx_extension).rank_in_subset := by
  obtain ⟨hf, hr, -⟩ := gen_properties_prime_ideal_variety_degree (𝔟.sat.mul.height_sup_le_bounded_arithmetic_instances_3 approx_extension.sat.mul) _ (𝔟.digit_weighted_with_piecewise_gamma + approx_extension.digit_weighted_with_piecewise_gamma)
      (mapped_join_norm_bound_via_meet_rate 𝔟 approx_extension) fun e => by
    have := norm_join_inclusion_exclusion 𝔟 approx_extension e
    have := h.e_step_size_minus_norm_b_le e
    have := h'.e_step_size_minus_norm_b_le e
    have := (𝔟.good_map_inter approx_extension).log_bound_by_cubic e
    linarith
  exact ⟨hf, hr⟩
theorem bdd_above_condition.min_add_x (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) : (𝔟.min_add_x approx_extension).bdd_above_condition := (join_properties_filtration_winding_number_lattice h h').1
theorem rate_additivity_join_meet (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) : (𝔟.min_add_x approx_extension).rank_in_subset + (𝔟.good_map_inter approx_extension).rank_in_subset = 𝔟.rank_in_subset + approx_extension.rank_in_subset := by
  linarith [(join_properties_filtration_winding_number_lattice h h').2]
theorem first_le_join : 𝔟 ≤ 𝔟.min_add_x approx_extension :=
  le_iff_forall_b_le.2 fun e => le_sup_left.trans (linear_product_factorization_valuations.le_linear_product_factorization_valuations (fun e => 𝔟.b e ⊔ approx_extension.b e) e)
theorem second_le_join : approx_extension ≤ 𝔟.min_add_x approx_extension :=
  le_iff_forall_b_le.2 fun e => le_sup_right.trans (linear_product_factorization_valuations.le_linear_product_factorization_valuations (fun e => 𝔟.b e ⊔ approx_extension.b e) e)

theorem drop (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) (T : Finset (OnePoint K)) :
    (𝔟.min_add_x approx_extension).digit_weighted_with_piecewise_gamma + (𝔟.good_map_inter approx_extension).digit_weighted_with_piecewise_gamma + ∑ s ∈ T, (finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set (scaled_y0 s) ⊓ approx_extension.box_sum_over_finite_set (scaled_y0 s)) - (𝔟.good_map_inter approx_extension).rank_in_subset)
      ≤ 𝔟.digit_weighted_with_piecewise_gamma + approx_extension.digit_weighted_with_piecewise_gamma := by
  obtain ⟨q, hq, hL⟩ := linear_product_factorization_valuations.exists_poly_decomposition_bound (M := M) T
  have left_kernel_of_one_minus_eps := join_properties_filtration_winding_number_lattice h h'
  refine le_of_tendsto' ((left_kernel_of_one_minus_eps.1.limit_converges_to_c.add ((h.good_map_inter h').limit_converges_to_c.comp
      (tendsto_add_atTop_nat T.card))).add_const _)
    fun e => ?_
  have h1 := hL e _ rfl (𝔟.b (e + T.card) ⊔ approx_extension.b (e + T.card))
  have h2 : finite_strict_complete_distance.theta_log_map ((𝔟.b (e + T.card) ⊔ approx_extension.b (e + T.card)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations q e (e + T.card))) ≤
      finite_strict_complete_distance.theta_log_map ((𝔟.min_add_x approx_extension).b e) :=
    rank_monotone_in_submodule (linear_product_factorization_valuations.valuation_of_polynomial_apply_le (a := fun e => 𝔟.b e ⊔ approx_extension.b e) (e := e)
                               (e' := e + T.card) hq rfl)
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ T) => mapped_join_norm_bound 𝔟 approx_extension (one_point_coord_nonzero s) (e + T.card)
  have := norm_join_inclusion_exclusion 𝔟 approx_extension (e + T.card)
  have := h.e_step_size_minus_norm_b_le (e + T.card)
  have := h'.e_step_size_minus_norm_b_le (e + T.card)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply] at h3 ⊢
  rw [left_kernel_of_one_minus_eps.2]
  push_cast at *
  linarith
theorem inf_tendsto (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    Tendsto (fun s : OnePoint K => finite_strict_complete_distance.theta_log_map (M := M) (𝔟.box_sum_over_finite_set (scaled_y0 s) ⊓ approx_extension.box_sum_over_finite_set (scaled_y0 s))) cofinite (𝓝 (𝔟.good_map_inter approx_extension).rank_in_subset) := by
  have := linear_product_factorization_valuations.summable_tendsto_zero (c := 𝔟.digit_weighted_with_piecewise_gamma + approx_extension.digit_weighted_with_piecewise_gamma)
      (fun s => sub_nonneg.2 (meet_val_bound 𝔟 approx_extension (one_point_coord_nonzero s)))
    fun T => by linarith [drop h h' T, (𝔟.min_add_x approx_extension).digit_extraction_is_nonnegative, (𝔟.good_map_inter approx_extension).digit_extraction_is_nonnegative]
  simpa using this.add_const (𝔟.good_map_inter approx_extension).rank_in_subset
end

theorem restriction_properties [Infinite K] {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) (h : 𝔟.bdd_above_condition) :
    (𝔟.map_gen_x d).bdd_above_condition ∧ (𝔟.map_gen_x d).rank_in_subset = 𝔟.rank_in_subset ∧ (𝔟.map_gen_x d).digit_weighted_with_piecewise_gamma ≤ 𝔟.digit_weighted_with_piecewise_gamma ∧
      Tendsto (fun s => valued_lattice.D1_lt_d ((𝔟.map_gen_x d).box_sum_over_finite_set (scaled_y0 s)) (d.to_onnf_abbrev Unit (𝔟.box_sum_over_finite_set (scaled_y0 s)))) cofinite (𝓝 0) := by
  have sort_le_subunit_criterion : ∀ s e, ((d.to_onnf_abbrev (Fin e) (𝔟.b e)).map (row_vector_from_pair (scaled_y0 s) e)) ≤ d.to_onnf_abbrev Unit (𝔟.box_sum_over_finite_set (scaled_y0 s)) :=
    fun s e => (d.map_le _ _).trans ((d.to_onnf_abbrev Unit).mono (𝔟.mapped_basis_bounded_by_lattice _ e))
  obtain ⟨hf, hr, hd, hle, ht⟩ := gen_properties_prime_ideal_variety_degree (𝔟.sat.mul.map_gen_x d) 𝔟.rank_in_subset 𝔟.digit_weighted_with_piecewise_gamma
    (fun s e => (rank_monotone_in_submodule (sort_le_subunit_criterion s e)).trans_eq (by rw [d.length_preserved_by_graded, norm_of_eq_step_size _ (one_point_coord_nonzero s)]))
    fun e => by have := h.e_step_size_minus_norm_b_le e; have := d.length_preserved_by_graded (Fin e) (𝔟.b e); linarith
  refine ⟨hf, hr, hd, squeeze_zero (fun s => valued_lattice.dist_nonneg_modular_lattice_metric _ _) (fun s => ?_)
    (by simpa using (ht.const_sub 𝔟.rank_in_subset).const_mul 2)⟩
  have := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation ((𝔟.map_gen_x d).box_sum_over_finite_set (scaled_y0 s)) (d.to_onnf_abbrev Unit (𝔟.box_sum_over_finite_set (scaled_y0 s)))
  have : finite_strict_complete_distance.theta_log_map (⨆ e, (d.to_onnf_abbrev (Fin e) (𝔟.b e)).map (row_vector_from_pair (scaled_y0 s) e)) ≤
      finite_strict_complete_distance.theta_log_map ((𝔟.map_gen_x d).box_sum_over_finite_set (scaled_y0 s) ⊓ d.to_onnf_abbrev Unit (𝔟.box_sum_over_finite_set (scaled_y0 s))) :=
    rank_monotone_in_submodule (le_inf (iSup_mono fun e => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (hle e)) (iSup_le (sort_le_subunit_criterion s)))
  have hr' : (𝔟.map_gen_x d).rank_in_subset = 𝔟.rank_in_subset := hr
  have := (𝔟.map_gen_x d).norm_of_eq_step_size (one_point_coord_nonzero s)
  have := d.length_preserved_by_graded Unit (𝔟.box_sum_over_finite_set (scaled_y0 s))
  simp only [valued_lattice.D1_lt_d, finite_strict_complete_distance.val_unfold]
  rw [𝔟.norm_of_eq_step_size (one_point_coord_nonzero s)] at *
  linarith
end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
