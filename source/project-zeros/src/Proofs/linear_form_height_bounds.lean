module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.projection_orth_decomp
public import Proofs.cone_construction_norm
public import Proofs.energy_decomposition_bound_2
public import Proofs.equidistribution_relabeling
public import Proofs.coprime_matrix_submodule
public import Proofs.kernel_equivariance_local
public import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.linear_form_height_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem height_of_linear_combination_bound {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm_from_origin (D.mk_step_function_data.support_pair p) ≤ ∑ v, norm_from_origin (D.z v) := by
  let D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k :=
    { g := D.g, det := D.det, reduced_matrix_construction := D.reduced_matrix_construction, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.zero_element_property }
  have h_matrix_eq : D'.total_rank_sum = 0 := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, D']
  have hm : top_val (A.M.Sub Unit) = 1 := probabilistic_independence_bounds.submodule_index_one A
  have h_val_ideal : norm_from_origin (D'.mk_step_function_data.support_pair p).is_rat_of ≤ 0 := by
    have h := euclidean_step_telescoping_bounds.le_R (D'.bound_at_infinity hp)
    rwa [h_matrix_eq, Nat.cast_zero] at h
  have h_sieve_weight_2 : (D'.mk_step_function_data.support_pair p).step_mean = 0 := by
    rw [D'.equals_sum hp]
    simp [D', step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]
  have hsq := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D'.mk_step_function_data.support_pair p)
  have h0 : norm_from_origin (D'.mk_step_function_data.support_pair p) = 0 := by
    have hc0 : norm_from_origin (D'.mk_step_function_data.support_pair p).is_rat_of = 0 := le_antisymm h_val_ideal (norm_nonneg_normed_cone_structure_3 _)
    rw [hc0, h_sieve_weight_2] at hsq
    have h2 : norm_from_origin (D'.mk_step_function_data.support_pair p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' rfl p hp
  calc norm_from_origin (D.mk_step_function_data.support_pair p) ≤ dist (D.mk_step_function_data.support_pair p) (D'.mk_step_function_data.support_pair p) + norm_from_origin (D'.mk_step_function_data.support_pair p) := probabilistic_independence_bounds.iterated_step.norm_le_dist_add_norm _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm_from_origin (D.z v) := rfl

theorem linear_form_lower_bound_linear_form_height_bounds {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (s : ℤ) (x : A.M.F) :
    -((∑ v, norm_from_origin (D.z v)) * norm_from_origin x) ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) x := by
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  have h1 := inner_le_norm_mul_norm_normed_cone_structure_3 (D.mk_step_function_data.support_pair ((s : ℚ), 1)) x
  have h2 := height_of_linear_combination_bound D hp
  have h3 := norm_nonneg_normed_cone_structure_3 x
  have h4 : norm_from_origin (D.mk_step_function_data.support_pair ((s : ℚ), 1)) * norm_from_origin x ≤ (∑ v, norm_from_origin (D.z v)) * norm_from_origin x :=
    mul_le_mul_of_nonneg_right h2 h3
  have h5 := neg_abs_le (inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) x)
  linarith

theorem norm_triangle_inequality_scaled {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {z y : X} {a : ℝ≥0} {e₀ ε : ℝ}
    (hz : dist z (a • y) ≤ e₀) (hy : norm_from_origin y ≤ ε) : norm_from_origin z ≤ e₀ + a * ε := by
  have h1 := probabilistic_independence_bounds.iterated_step.norm_le_dist_add_norm z (a • y)
  rw [norm_smul_nnreal] at h1
  have h2 : (a : ℝ) * norm_from_origin y ≤ a * ε := mul_le_mul_of_nonneg_left hy a.2
  linarith


theorem vanishing_under_density_constraint {c : ℕ} (hc : 1 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (quadratic_fourier_bound : main_hypothesis_bundle_main_sieve_estimate c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) {Pl h_pl_type σ : Type} [Fintype σ] {e : root_continuity_and_factorization Pl h_pl_type σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (hC : sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H)
    {lo hi : ℝ} (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) {σ' : ℝ}
    (h_lo_bound_2 : σ' ≤ lo) (h_det_norm_lower_bound : sc.G ^ 3 < (σ' + hi) * sc.G + 3) : ∀ α j μ, st α j μ = 0 := by
  intro α j μ
  by_contra kernel_nonzero_2
  obtain ⟨i, hi', hμ⟩ := hC.supp α j μ kernel_nonzero_2
  obtain ⟨hlo, log_ratio_bound_snd⟩ := hs α j μ kernel_nonzero_2
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hβ : sc.T ^ c ≤ g.β := quadratic_fourier_bound.2.2.2.1
  have opaque_proposition_trivial_proof : Real.exp (g.K * g.η) ≤ sc.T := quadratic_fourier_bound.2.2.1
  have analytic_approx : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
  have one_le_exp_beta : 1 ≤ g.β := analytic_approx.trans hβ
  have h_dim_extension : ((i : ℝ) + 1) ≤ g.K := by
    have h1 := (Finset.mem_Ico.1 hi').2
    have h2 := hC.weight_formula_mid_range
    have : i + 1 ≤ g.K := by omega
    exact_mod_cast this
  have hμB : μ ≤ g.β * sc.T := by
    have h1 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.2
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_dim_extension g.h_eta_pos_4.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T :=
      mul_le_mul_of_nonneg_left (h2.trans opaque_proposition_trivial_proof) g.beta_pos_x.le
    linarith
  set B := g.β * sc.T with hB
  have h_b_lower_bound : 100 ≤ B := by nlinarith
  have h_bound_ge : B ≤ sc.G := (le_self_pow₀ (by linarith) (by omega)).trans hG
  have h_scale_lower : 100 ≤ sc.G := by linarith
  have hsum : σ' + hi ≤ 3 * sc.G := by linarith
  have h1 : (σ' + hi) * sc.G ≤ 3 * sc.G * sc.G := mul_le_mul_of_nonneg_right hsum (by linarith)
  have h2 : 3 * sc.G * sc.G + 3 ≤ sc.G ^ 3 := by
    have h_iso : 100 * (sc.G * sc.G) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul_of_nonneg_right h_scale_lower (mul_nonneg (by linarith) (by linarith))
    have term_pfijol : 1 ≤ sc.G * sc.G := by nlinarith
    have : sc.G ^ 3 = sc.G * (sc.G * sc.G) := by ring
    rw [this]
    nlinarith
  linarith

theorem zero_state_yields_zero_quantities {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) (n : ℕ) {st : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α j μ, st α j μ = 0) :
    sum_st_diagonal n st = 0 ∧ sum_st_difference_up_lo e n st = 0 ∧ sum_up e n st = 0 ∧ sum_lo_plus_inr e n st = 0 := by
  have hst : st = fun _ _ _ => 0 := by
    funext α j μ
    exact h α j μ
  subst hst
  simp [sum_st_diagonal, sum_st_difference_up_lo, sum_up, sum_lo_plus_inr, weighted_integral_sum_additive_combinatorics_sieve, sum_of_integrals, single_weight_integral_sum]

theorem empty_sigma_yields_zero {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)))
    (u : ℤ) (Z : product_finite_type → Box N) : (step_intersection e J u N).Y Z = 0 := by
  have hQ : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
  show approximation_data_field_sieve_construction.conditional_operator _ Z = 0
  unfold approximation_data_field_sieve_construction.conditional_operator
  split_ifs with h
  · have h1 : (fun o => (shifted_pair h.choose Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
      funext o
      exact Subsingleton.elim _ _
    have hy : (matrix_word_data.perturbed_element_construction 1 Prod.fst (matrix_word_data.preimage_2 (fun V : Box Q × Box N => zmod_shift_add V.1 V.2) box_pair_to_product_map
        (lift_zmod_to_box e J u))).Y (shifted_pair h.choose Z) = 0 := by
      show (matrix_word_data.preimage_2 (fun V : Box Q × Box N => zmod_shift_add V.1 V.2) box_pair_to_product_map (lift_zmod_to_box e J u)).Y (shifted_pair h.choose Z) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (shifted_pair h.choose Z o).1) = 0
      rw [h1, W_const_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, op_zero_right]
      show approximation_data_field_sieve_construction.max_of_equivariance_maps J _ = 0
      simp [approximation_data_field_sieve_construction.max_of_equivariance_maps, span_of_finset_pairwise, Finset.univ_eq_empty]
    rw [hy]
    exact iterated_step.fixed_point_implies_projection_identity (matrix_word_data.zero_fixes_every_X Z)
  · rfl

theorem concentration_bound_log_card (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Z : product_finite_type → Box N} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {Γ : Type} (f : Box N → Γ) {T : ℝ} (valuation_subring_integral : 0 ≤ T)
    (hT : Real.log (Fintype.card (Box N)) ≤ T ^ 2) : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o)) ≤ T := by
  have hL : Loc Z := one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_intro_11 : Loc fun o => f (Z o) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have h_sum_elim_eq : measurable_wrt (fun o => f (Z o)) Z := fun o o' h => by simp only [h]
  have h2 := inner_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hL h_sum_elim_eq
  have h1 := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_intro_11
  have h3 := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hL
  have hcs := inner_le_norm_mul_norm_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o))
  have h_squared_norm_mul : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o)) ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
    rcases (norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o))).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg_normed_cone_structure_3 _
    · nlinarith [le_abs_self (inner_product_form (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o))),
        norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)]
  have h4 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ^ 2 ≤ T ^ 2 := by rw [h3, one_point_weighted_sum_probabilistic_independence_bounds.H]; exact hT
  have h5 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ T :=
    (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) valuation_subring_integral two_ne_zero).1 h4
  linarith

theorem linear_bound_Sx {k e₀ σ' hi T x ε₀ b S A : ℝ} (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ')
    (hT : 100 ≤ T) (hε : ε₀ * T = A) (epsilon_minus_one_mem : ε₀ ≤ 1) (hx0 : 0 ≤ x) (h_remainder_4 : x ≤ ε₀) (hxb : x ≤ b)
    (h_ratio_nonneg : 0 ≤ hi) (w_2 : 4 * hi ≤ k * σ') (hS : S ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    S * x ≤ (k + 1) * e₀ * b + k * σ' * A := by
  have hε0 : 0 ≤ ε₀ := hx0.trans h_remainder_4
  have h_card_bound_25 : 0 ≤ k * σ' := mul_nonneg hk hσ
  have h1 : S * x ≤ (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x := mul_le_mul_of_nonneg_right hS hx0
  have h2 : (k + 1) * e₀ * x ≤ (k + 1) * e₀ * b := mul_le_mul_of_nonneg_left hxb (by positivity)
  have h3 : k * σ' * ε₀ * x ≤ k * σ' * ε₀ * ε₀ := mul_le_mul_of_nonneg_left h_remainder_4 (mul_nonneg h_card_bound_25 hε0)
  have h4 : k * σ' * ε₀ * ε₀ ≤ k * σ' * ε₀ := by
    have := mul_le_mul_of_nonneg_left epsilon_minus_one_mem (mul_nonneg h_card_bound_25 hε0)
    linarith
  have h5 : 100 * ε₀ ≤ A := by rw [← hε]; nlinarith
  have reduction_coordinate_height_dichotomy : k * σ' * ε₀ ≤ k * σ' * A := by
    have := mul_le_mul_of_nonneg_left (show ε₀ ≤ A by linarith) h_card_bound_25
    linarith
  have h7 : hi * T * x ≤ hi * A := by
    rw [← hε]
    have := mul_le_mul_of_nonneg_left h_remainder_4 (mul_nonneg h_ratio_nonneg (by linarith : (0 : ℝ) ≤ T))
    nlinarith
  have z_sub_x_ne_zero : hi * A ≤ k * σ' * A / 4 := by
    have hA : 0 ≤ A := by rw [← hε]; nlinarith
    nlinarith
  have exp_nilpotent_intertiner : (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x =
      (k + 1) * e₀ * x + k * σ' * ε₀ * x + hi * T * x := by ring
  nlinarith

theorem main_existence_threshold_linear_form_height_bounds (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (σ' : ℝ), σ' ≤ lo →
    sc.G ^ 3 < (σ' + hi) * sc.G + 3 → ∀ (Z : product_finite_type → Box N), uniform_random_variable Z →
      (∀ α j μ, st α j μ = 0) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ≤ c * Θ ^ 2 * √(Fintype.card σ : ℝ)) ∧
      (∀ {Γ : Type} (f : Box N → Γ), norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => f (Z o)) ≤ sc.T) := by
  obtain ⟨c_prime, hL⟩ := main_approximation_existence_multidimensional_sieve hS (2 * c₁ + 2)
  refine ⟨max c_prime 1, le_max_right _ _, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi Θ h_qp_pair J σ' h_lo_bound_2 h_det_norm_lower_bound Z h_mem_z
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : c_prime ≤ c := (le_max_left _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have house_zero_eq_zero_house_function_and_theta_polynomials := vanishing_under_density_constraint hc1 quadratic_fourier_bound hG hC hs hhi h_lo_bound_2 h_det_norm_lower_bound
  have hsq := (zero_state_yields_zero_quantities e sc.n house_zero_eq_zero_house_function_and_theta_polynomials).1
  have epsilon_minus_one_mem : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hε : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro u hu
    have h2 := (hL c hc0 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC J u hu).2.1 Z h_mem_z
    rw [hsq, sub_zero] at h2
    have h3 : norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ^ 2 ≤ ((sc.T ^ (c₁ + 1))⁻¹) ^ 2 := by
      have h4 := (le_abs_self _).trans h2
      rw [inv_pow, ← pow_mul]
      have h5 : (c₁ + 1) * 2 = 2 * c₁ + 2 := by ring
      rw [h5]
      exact h4
    exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 h3
  refine ⟨house_zero_eq_zero_house_function_and_theta_polynomials, hε, ?_, ?_⟩
  · intro u hu
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [empty_sigma_yields_zero]
      simp
    · obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α))
      have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
      have hQ : sc.T ≤ Q α := by
        have h1 := hC.q_lower_bound α
        have h2 : sc.T ^ c ≤ (N α : ℝ) * sc.T ^ c := le_mul_of_one_le_left (by positivity) hN1
        linarith
      have exp_nilpotent_intertiner : Real.exp 1 ≤ Q α := by
        have := Real.exp_one_lt_d9
        linarith
      have h_defect_lower_bound : 1 ≤ Θ := by
        have h1 : Real.log (Real.exp 1) ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos 1) exp_nilpotent_intertiner
        rw [Real.log_exp] at h1
        exact h1.trans (h_qp_pair α)
      have hM1 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hpos)
      have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have mf_height_exponent_bound : 1 ≤ Θ ^ 2 := one_le_pow₀ h_defect_lower_bound
      have h1 : 1 ≤ (c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcR mf_height_exponent_bound) hM1
      exact (hε u hu).trans (epsilon_minus_one_mem.trans h1)
  · intro Γ f
    refine concentration_bound_log_card w h_mem_z f (by linarith) ?_
    have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
      simp only [canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card]
      push_cast
      rfl
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
    have h_weight_bound_12 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have log_bound_26 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
      intro α
      have valuation_bound_submodule_2 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
      have h1 := hC.q_lower_bound α
      have h2 : (N α : ℝ) ≤ Q α := by nlinarith
      exact (Real.log_le_log valuation_bound_submodule_2 h2).trans (hC.log_q_bound_4 α)
    have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_bound_26 α
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hM : (Fintype.card σ : ℝ) ≤ sc.T := by
      have h1 := hC.card_le
      have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith

theorem lower_bound_pairing {A' : matroid_structure_entropy_decomposition_determinant_3} {n : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A'.M n) (s : ℤ) (y : A'.M.F) {k e₀ σ' hi T ε₀ b A : ℝ}
    (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ') (hT : 100 ≤ T) (hε : ε₀ * T = A) (epsilon_minus_one_mem : ε₀ ≤ 1)
    (h_remainder_4 : norm_from_origin y ≤ ε₀) (hxb : norm_from_origin y ≤ b) (h_ratio_nonneg : 0 ≤ hi) (w_2 : 4 * hi ≤ k * σ')
    (hS : ∑ v, norm_from_origin (D.z v) ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    -((k + 1) * e₀ * b + k * σ' * A) ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) y := by
  have h1 := linear_bound_Sx hk he₀ hσ hT hε epsilon_minus_one_mem (norm_nonneg_normed_cone_structure_3 y) h_remainder_4 hxb h_ratio_nonneg w_2 hS
  have h2 := linear_form_lower_bound_linear_form_height_bounds D s y
  linarith

theorem inverse_power_simplify {T : ℝ} (hT : 0 < T) (c₁ : ℕ) : (T ^ (c₁ + 1))⁻¹ * T = (T ^ c₁)⁻¹ := by
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]

end spectral_character_approximation.linear_form_height_bounds
