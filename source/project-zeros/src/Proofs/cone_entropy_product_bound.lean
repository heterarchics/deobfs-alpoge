module
public import Proofs.weighted_entropy_defs
public import Proofs.mod_reduction_gauss_sum
public import Proofs.rational_approximation_projection
public import Proofs.zmod_lift_independence
public import Proofs.residual_pairing_vanishing
public import Proofs.amfm_process_factors
public import Proofs.weighted_sum_convolution
public import Proofs.crt_independence

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem amfm_entropy_decomposition.finset_mean_variance_bound {Y : Type} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {κ : Type} (s : Finset κ) (a v' M : Y)
    (u : κ → Y) {γ e : ℝ} (hu : ∀ k ∈ s, γ - e ≤ inner_product_form a (u k)) (hM : span_of_finset_pairwise s u ⊞₂ v' = M) :
    s.card * (γ - e) ≤ (norm_from_origin a ^ 2 + norm_from_origin M ^ 2) / 2 - inner_product_form a v' := by
  have h1 : ∑ k ∈ s, (γ - e) ≤ ∑ k ∈ s, inner_product_form a (u k) := Finset.sum_le_sum hu
  have h2 := pairing_finset_sum a s u
  have h3 := additive_pairing a (span_of_finset_pairwise s u) v'
  rw [hM] at h3
  have h4 : inner_product_form a M ≤ (norm_from_origin a ^ 2 + norm_from_origin M ^ 2) / 2 := by
    have := dist_sq_expansion_normed_cone_structure a M
    nlinarith [sq_nonneg (dist a M)]
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem amfm_entropy_decomposition.cone_mem_add {Y : Type} [MulAction ↥equiv_relabeling_as_monodromy_matrix Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] [IsIsometricSMul ↥equiv_relabeling_as_monodromy_matrix Y]
    [SMulCommClass ↥equiv_relabeling_as_monodromy_matrix ℝ≥0 Y] {Γ : Type} {Z : product_finite_type → Γ} {x y : Y} (hx : probabilistic_independence_bounds.stabilizer_of_coloring Z x)
    (hy : probabilistic_independence_bounds.stabilizer_of_coloring Z y) : probabilistic_independence_bounds.stabilizer_of_coloring Z (x ⊞₂ y) := fun g hg => by rw [smul_add_distributive, hx g hg, hy g hg]

theorem amfm_entropy_decomposition.cone_mem_smul {Y : Type} [MulAction ↥equiv_relabeling_as_monodromy_matrix Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] [IsIsometricSMul ↥equiv_relabeling_as_monodromy_matrix Y]
    [SMulCommClass ↥equiv_relabeling_as_monodromy_matrix ℝ≥0 Y] {Γ : Type} {Z : product_finite_type → Γ} {x : Y} (c : ℝ≥0) (hx : probabilistic_independence_bounds.stabilizer_of_coloring Z x) :
    probabilistic_independence_bounds.stabilizer_of_coloring Z (c • x) := fun g hg => by rw [smul_comm, hx g hg]

theorem amfm_entropy_decomposition.cone_mem_finset_sum {Y : Type} [MulAction ↥equiv_relabeling_as_monodromy_matrix Y] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] [IsIsometricSMul ↥equiv_relabeling_as_monodromy_matrix Y]
    [SMulCommClass ↥equiv_relabeling_as_monodromy_matrix ℝ≥0 Y] {Γ : Type} {Z : product_finite_type → Γ} {ι : Type} (s : Finset ι) (u : ι → Y)
    (hu : ∀ i, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) : probabilistic_independence_bounds.stabilizer_of_coloring Z (span_of_finset_pairwise s u) := fun g hg => by
  rw [smul_finite_sum]; congr 1; funext i; exact hu i g hg

theorem amfm_entropy_decomposition.sum_vanishes {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (hu : ∀ i, (u i).step_mean = 0) : (span_of_finset_pairwise s u).step_mean = 0 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih, hu, add_zero]

theorem amfm_entropy_decomposition.measurable_map_cone {Γ Δ : Type} {Y : product_finite_type → Δ} {Z : product_finite_type → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) : measurable_wrt Y Z :=
  fun ω ω' e => by rw [h, h, e]

theorem amfm_entropy_decomposition.main_entropy_bound_additive_combinatorics_sieve_2 {σ : Type} [Fintype σ] (n : ℕ) (hn : 1 ≤ n) {T direct_sum_preserves_structure σ₀ phi_is_nonzero κ₁ κ₂ A B G F g_at_base : ℝ}
    (Lv kth_power_subalgebra_galois_action frame_param : σ → ℝ) (s : σ → ℝ) (hT : 1 / 4 ≤ T) (direct_sum_zero : 0 ≤ direct_sum_preserves_structure) (hLP : direct_sum_preserves_structure ≤ T) 
    (h_fderiv_dot : ∀ α, Lv α ≤ T) (hs0 : ∀ α, 0 ≤ s α) (hκ₁ : 0 ≤ κ₁) (h_convolution : 0 ≤ σ₀)
    (phi_bound : 0 ≤ phi_is_nonzero) (hS2 : ∀ α, kth_power_subalgebra_galois_action α ≤ 4 * T) (h_morphism_eval_4 : ∀ α, frame_param α ≤ κ₂) (h_inner_bound_6 : ∀ α, |frame_param α| ≤ 2 * T)
    (hA : A ^ 2 = ∑ α, (kth_power_subalgebra_galois_action α + (n : ℝ) ^ 2 * Lv α + 2 * n * frame_param α + n * direct_sum_preserves_structure))
    (hB : B ≤ √((Fintype.card σ : ℝ) * T))
    (h_majorant_bound : (n : ℝ) * (G - (√(Fintype.card σ : ℝ) * (σ₀ + n * phi_is_nonzero) * B + A * (√(Fintype.card σ : ℝ) * phi_is_nonzero))) ≤
      (A ^ 2 + ∑ α, ((n : ℝ) * direct_sum_preserves_structure + (n : ℝ) ^ 2 * Lv α)) / 2 - F)
    (hF : ∑ α, (1 - s α) * (((n : ℝ) - 2) * direct_sum_preserves_structure + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤ F) (hg : g_at_base ≤ G) :
    g_at_base ≤ ∑ α, s α * (direct_sum_preserves_structure + n * Lv α) +
      (Fintype.card σ : ℝ) * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + phi_is_nonzero)) := by
  set C : ℝ := (Fintype.card σ : ℝ) with h_c_def_3
  have valuation_compat_3 : 0 ≤ C := by positivity
  have valuation_subring_integral : 0 ≤ T := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (A ^ 2 + ∑ α, ((n : ℝ) * direct_sum_preserves_structure + (n : ℝ) ^ 2 * Lv α)) / 2 -
      ∑ α, (1 - s α) * (((n : ℝ) - 2) * direct_sum_preserves_structure + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤
      n * ∑ α, s α * (direct_sum_preserves_structure + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
    rw [hA, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hCK : n * ∑ α, s α * (direct_sum_preserves_structure + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) =
        ∑ α, ((n : ℝ) * (s α * (direct_sum_preserves_structure + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hCK]
    refine Finset.sum_le_sum fun α _ => ?_
    have fiber_product_construction : ((n : ℝ) * (s α * (direct_sum_preserves_structure + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) -
        ((kth_power_subalgebra_galois_action α + (n : ℝ) ^ 2 * Lv α + 2 * n * frame_param α + n * direct_sum_preserves_structure + (n * direct_sum_preserves_structure + (n : ℝ) ^ 2 * Lv α)) / 2 -
          (1 - s α) * (((n : ℝ) - 2) * direct_sum_preserves_structure + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁)) =
        2 * (T - direct_sum_preserves_structure) + 2 * (s α * direct_sum_preserves_structure) + n * (κ₂ - frame_param α) + 2 * (n * s α * κ₁) + (2 * T - kth_power_subalgebra_galois_action α / 2) := by ring
    have p1 : 0 ≤ s α * direct_sum_preserves_structure := mul_nonneg (hs0 α) direct_sum_zero
    have p2 : 0 ≤ (n : ℝ) * (κ₂ - frame_param α) := mul_nonneg quadratic_form_real_part_nonnegativity.le (sub_nonneg.mpr (h_morphism_eval_4 α))
    have two_pow_le_ack_three : 0 ≤ (n : ℝ) * s α * κ₁ := mul_nonneg (mul_nonneg quadratic_form_real_part_nonnegativity.le (hs0 α)) hκ₁
    linarith [hS2 α]
  have key : G - (√C * (σ₀ + n * phi_is_nonzero) * B + A * (√C * phi_is_nonzero)) ≤ ∑ α, s α * (direct_sum_preserves_structure + n * Lv α) +
      C * (κ₂ + 2 * κ₁ + 4 * T / n) := by
    rw [← mul_le_mul_iff_of_pos_left quadratic_form_real_part_nonnegativity]
    have h : (n : ℝ) * (∑ α, s α * (direct_sum_preserves_structure + n * Lv α) + C * (κ₂ + 2 * κ₁ + 4 * T / n)) =
        n * ∑ α, s α * (direct_sum_preserves_structure + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
      field_simp
    rw [h]; linarith
  have h_single_le_sum : A ≤ (n + 3) * (√C * √T) := by
    have hA2 : A ^ 2 ≤ ((n + 3) * (√C * √T)) ^ 2 := by
      rw [hA, mul_pow, mul_pow, Real.sq_sqrt valuation_compat_3, Real.sq_sqrt valuation_subring_integral]
      have hCK : ((n : ℝ) + 3) ^ 2 * (C * T) = ∑ _α : σ, ((n : ℝ) + 3) ^ 2 * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hCK]
      refine Finset.sum_le_sum fun α _ => ?_
      have fiber_product_construction : ((n : ℝ) + 3) ^ 2 * T - (kth_power_subalgebra_galois_action α + (n : ℝ) ^ 2 * Lv α + 2 * n * frame_param α + n * direct_sum_preserves_structure) =
          (4 * T - kth_power_subalgebra_galois_action α) + (n : ℝ) ^ 2 * (T - Lv α) + 2 * n * (2 * T - frame_param α) + n * (T - direct_sum_preserves_structure) + n * T + 5 * T := by
        ring
      have p1 : 0 ≤ (n : ℝ) ^ 2 * (T - Lv α) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h_fderiv_dot α))
      have p2 : 0 ≤ 2 * (n : ℝ) * (2 * T - frame_param α) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp (h_inner_bound_6 α)).2)
      have two_pow_le_ack_three : 0 ≤ (n : ℝ) * (T - direct_sum_preserves_structure) := mul_nonneg quadratic_form_real_part_nonnegativity.le (sub_nonneg.mpr hLP)
      have pow_four_le_two_pow : 0 ≤ (n : ℝ) * T := mul_nonneg quadratic_form_real_part_nonnegativity.le valuation_subring_integral
      linarith [hS2 α]
    have hb : 0 ≤ (n + 3) * (√C * √T) := by positivity
    nlinarith
  have hr : √T ≤ 2 * T := by
    have h12 : 1 / 2 ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt valuation_subring_integral]
  have h_delta_nonneg_3 : 0 ≤ √C * (σ₀ + n * phi_is_nonzero) := by positivity
  have he : √C * (σ₀ + n * phi_is_nonzero) * B + A * (√C * phi_is_nonzero) ≤ C * (10 * n * T * (σ₀ + phi_is_nonzero)) := by
    have h1 : √C * (σ₀ + n * phi_is_nonzero) * B ≤ √C * (σ₀ + n * phi_is_nonzero) * (√C * √T) := by
      rw [← Real.sqrt_mul valuation_compat_3]; exact mul_le_mul_of_nonneg_left hB h_delta_nonneg_3
    have h2 : A * (√C * phi_is_nonzero) ≤ (n + 3) * (√C * √T) * (√C * phi_is_nonzero) :=
      mul_le_mul_of_nonneg_right h_single_le_sum (by positivity)
    calc √C * (σ₀ + n * phi_is_nonzero) * B + A * (√C * phi_is_nonzero)
        ≤ √C * (σ₀ + n * phi_is_nonzero) * (√C * √T) + (n + 3) * (√C * √T) * (√C * phi_is_nonzero) := add_le_add h1 h2
      _ = (√C * √C) * √T * (σ₀ + (2 * n + 3) * phi_is_nonzero) := by ring
      _ = C * √T * (σ₀ + (2 * n + 3) * phi_is_nonzero) := by rw [Real.mul_self_sqrt valuation_compat_3]
      _ ≤ C * (2 * T) * (σ₀ + (2 * n + 3) * phi_is_nonzero) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr valuation_compat_3) (by positivity)
      _ ≤ C * (10 * n * T * (σ₀ + phi_is_nonzero)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ valuation_compat_3
        have q_bracket_bound : 0 ≤ T * σ₀ * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg valuation_subring_integral h_convolution) (sub_nonneg.mpr hn1)
        have pm_identity : 0 ≤ T * phi_is_nonzero * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg valuation_subring_integral phi_bound) (sub_nonneg.mpr hn1)
        have ev_negation_identity : 0 ≤ T * σ₀ := mul_nonneg valuation_subring_integral h_convolution
        nlinarith
  have hsplit : C * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + phi_is_nonzero)) =
      C * (κ₂ + 2 * κ₁ + 4 * T / n) + C * (10 * n * T * (σ₀ + phi_is_nonzero)) := by ring
  rw [hsplit]
  linarith

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem main_product_bound {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]
    (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (product_finite_type → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, uniform_random_variable X → (S α X).step_mean = 0) {X : ∀ α, product_finite_type → ZMod (q α)} (hX : uniform_random_variable fun ω α => X α ω)
    (P : Nat.Primes) (pointwise_sum_lift : σ → ℝ≥0) (hsi : ∀ α, pointwise_sum_lift α ≤ 1) (n : ℕ) (hn : 1 ≤ n) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (h_scaling : τ ≤ 1 / 4)
    (hnorm : ∀ α, norm_from_origin (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : product_finite_type → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (shift_label (X α) (κ ∘ Z)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (S α (X α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : product_finite_type → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ inner_product_form (S α (X α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z))
    (h_morphism_eval_4 : ∀ α, inner_product_form (S α (X α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) ≤ κ₂) :
    inner_product_form (w.A.field_map P (span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
          (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)))
             (span_of_finset_pairwise Finset.univ fun α => pointwise_sum_lift α • kernel_quotient_path_construction (w.A.res P)
               (shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α)))) ≤
      ∑ α, (pointwise_sum_lift α : ℝ) * (Real.log P + n * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + 2 * entropy_growth_bound (2 * τ) T)) := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp [span_of_finset_pairwise, Finset.univ_eq_empty]
  have hPz : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  obtain ⟨h_det_unit, hXI⟩ := indep_pi_iff.mp hX
  obtain ⟨valuation_and_derivative_properties, h_unique_2, w_subset_x⟩ := exists_independent_rename (Fin n → σ → ZMod (P : ℕ)) hX.1
  have h_ratio_le : Indep (fun ω α => X α ω) valuation_and_derivative_properties := w_subset_x.symm
  have h_shifted_proper_action : uniform_random_variable (shifted_pair (fun ω α => X α ω) valuation_and_derivative_properties) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hX, h_unique_2, h_ratio_le⟩
  have hK : ∃ a : algebraic_closure_zmod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have integral_valued_implies_bounded_denominator : ∀ α, (1 : ℝ) ≤ (q α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hv1 : ∀ α, (1 : ℝ) ≤ (v α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (v α))
  have h_val_pos : ∀ α, (v α : ℝ) ≤ q α := by
    intro α
    have sym_implies : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ sym_implies
    exact_mod_cast this
  have hLP : Real.log P ≤ T :=
    le_trans (Real.log_le_log (by linarith) (by nlinarith [integral_valued_implies_bounded_denominator α₀])) (hT α₀)
  have h_fderiv_dot : ∀ α, Real.log (v α) ≤ T := fun α =>
    le_trans (Real.log_le_log (by linarith [hv1 α]) (by nlinarith [h_val_pos α, hv1 α])) (hT α)
  have direct_sum_zero : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h_lv : ∀ α, 0 ≤ Real.log (v α) := fun α => Real.log_nonneg (hv1 α)
  have t_pow_le_h_2 : 1 / 4 ≤ T := by
    have h2 : Real.log 2 ≤ Real.log ((P : ℕ) * q α₀) :=
      Real.log_le_log (by norm_num) (by nlinarith [integral_valued_implies_bounded_denominator α₀])
    linarith [Real.log_two_gt_d9, hT α₀]
  have valuation_subring_integral : 0 ≤ T := by linarith
  have hLc : Loc (fun _ : product_finite_type => ()) := (h_det_unit α₀).1.comp (fun _ => ())
  have hκ₁ : 0 ≤ κ₁ := by
    have h := hpos α₀ Unit (fun _ => ()) hLc (by
      have := entropy_upper_bound_log_card (Γ := Unit) hLc
      simp at this; linarith)
    rw [W_const_eq_zero, inner_zero_right_normed_cone_structure_3] at h; linarith
  have h_indep_weight : ∀ α, Indep (X α) valuation_and_derivative_properties := fun α => h_ratio_le.mono (fun _ _ h => congrFun h α) (fun _ _ h => h)
  have h_convolution : 0 ≤ σ₀ := by
    have h := hshift α₀ Unit (fun _ => ()) (fun _ => 0) ((h_indep_weight α₀).mono (fun _ _ h => h) (fun _ _ _ => rfl))
      hLc (by
        have := entropy_upper_bound_log_card (Γ := Unit) hLc
        simp at this; nlinarith [direct_sum_zero])
      (fun _ => ⟨le_refl _, by exact_mod_cast P.2.pos⟩)
    exact le_trans dist_nonneg h
  set e7_ex_transfer_map : product_finite_type → ∀ α, ZMod (q α) := fun ω α => X α ω with transfer_data_def
  set y := span_of_finset_pairwise Finset.univ (fun α => S α (X α)) ⊞₂
    (n : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω) with h_y_def_2
  have h_approximation_4 : Loc (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω) :=
    Loc.iInf_mem_x fun α => (h_det_unit α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
  have h_height_bound_3 : probabilistic_independence_bounds.stabilizer_of_coloring e7_ex_transfer_map y := by
    refine amfm_entropy_decomposition.cone_mem_add (amfm_entropy_decomposition.cone_mem_finset_sum _ _ fun α => ?_) (amfm_entropy_decomposition.cone_mem_smul _ ?_)
    · exact ((hS α).span_implies (h_det_unit α)).mono (amfm_entropy_decomposition.measurable_map_cone (fun x => x α) fun _ => rfl)
    · exact (W_Z_satisfies_predicate h_approximation_4).mono (amfm_entropy_decomposition.measurable_map_cone (fun x α => (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl)
  have hy0 : y.step_mean = 0 := by
    have hV0 : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => mod_reduction_by_division (Ω α) (v α) (X α) ω)).step_mean = 0 :=
      (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid h_approximation_4)).1
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, amfm_entropy_decomposition.sum_vanishes w.A.toadmissible_structure_entropy_decomposition_determinant _ _ fun α => hS0 α _ (h_det_unit α), hV0]
    simp
  set block_diagonal_matrix_house_bound_infrastructure := amfm_entropy_decomposition.combine_amfm_terms w Ω v S X valuation_and_derivative_properties with h_reindex
  have hreg : y ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant valuation_and_derivative_properties = span_of_finset_pairwise Finset.univ block_diagonal_matrix_house_bound_infrastructure := amfm_entropy_decomposition.block_2 w hq S hS hS0 h_shifted_proper_action
  set ω := span_of_finset_pairwise Finset.univ block_diagonal_matrix_house_bound_infrastructure with h_omega_def
  set v0 := span_of_finset_pairwise Finset.univ fun α => pointwise_sum_lift α • kernel_quotient_path_construction (w.A.res P) (shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α)))
    with hv0_def
  set phi_is_nonzero := 2 * entropy_growth_bound (2 * τ) T with phi_bound
  set C : ℝ := (Fintype.card σ : ℝ) with h_c_def_3
  set δ := √C * (σ₀ + n * phi_is_nonzero) with h_det_eq_6
  have hγ : inner_product_form (w.A.field_map P y) v0 ≤ inner_product_form (w.A.field_map P ω) v0 := by
    have hr := map_preserves_independent_sum P h_height_bound_3 hy0 h_ratio_le h_unique_2.1 1
    rw [one_smul, one_smul, hreg] at hr
    rw [hr, inner_symm_normed_cone_structure (w.A.field_map P y ⊞₂ _), inner_symm_normed_cone_structure (w.A.field_map P y)]
    have h1 := additive_pairing v0 (w.A.field_map P y) (kernel_quotient_path_construction (w.A.res P) valuation_and_derivative_properties)
    have h2 : 0 ≤ inner_product_form v0 (kernel_quotient_path_construction (w.A.res P) valuation_and_derivative_properties) := by
      rw [inner_symm_normed_cone_structure]
      refine le_trans ?_ (pairing_finset_sum (kernel_quotient_path_construction (w.A.res P) valuation_and_derivative_properties) Finset.univ _)
      refine Finset.sum_nonneg fun α _ => ?_
      rw [inner_smul_right_normed_cone_structure, (indep_pair_map_add_and_orthogonal (Z' := shifted_pair (slice_by_fixed_q (P : ℕ) (lift_vec_to_O (X α))) (mod_reduction_by_division (Ω α) (v α) (X α))) (h_ratio_le.symm.mono (fun _ _ h => h) (amfm_entropy_decomposition.measurable_map_cone
        (fun x => Prod.mk ((((x α).val : ℕ) : ℤ) : ZMod (P : ℕ)) (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl))).2]
      simp
    linarith
  choose g hg using fun k : Fin n => independent_extension_exists hX h_ratio_le k
  set u : Fin n → (w.A.res P).M.F := fun k => span_of_finset_pairwise Finset.univ fun α =>
    pointwise_sum_lift α • kernel_quotient_path_construction (w.A.res P) (shifted_pair (lift_to_indexed_zmod (P : ℕ) n Ω v X valuation_and_derivative_properties (.inl (k, α))) (lift_to_indexed_zmod (P : ℕ) n Ω v X valuation_and_derivative_properties (.inr α)))
    with hu_def
  have homogeneous_component_preserved_under_move : ∀ k, dist (g k • ω) ω ≤ δ := fun k =>
    amfm_entropy_decomposition.main_distance_bound_amfm_entropy_decomposition w hq S hS hS0 P h_shifted_proper_action hT hτ h_scaling hshift k (g k) (hg k)
  have h_norm_bound_11 : norm_from_origin v0 ≤ √(C * T) := amfm_entropy_decomposition.weighted_sum_bound_amfm_entropy_decomposition (w.A.res P) hK hq hX P pointwise_sum_lift hsi hT
  have dist_gv_u_bound : ∀ k, dist (g k • v0) (u k) ≤ √C * phi_is_nonzero := fun k =>
    amfm_entropy_decomposition.dist_bound_under_group_action (w.A.res P) hK hq P h_shifted_proper_action pointwise_sum_lift hsi hT hτ h_scaling k (g k) (hg k)
  have hgn : ∀ k, norm_from_origin (g k • v0) = norm_from_origin v0 := fun k => by
    have h := smul_preserves_distance (g k) v0 v0
    rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).mp h
  have h_delta_nonneg_3 : 0 ≤ δ := le_trans dist_nonneg (homogeneous_component_preserved_under_move ⟨0, hn⟩)
  have hu : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      inner_product_form (w.A.field_map P ω) v0 - (δ * norm_from_origin v0 + norm_from_origin ω * (√C * phi_is_nonzero)) ≤ inner_product_form (w.A.field_map P ω) (u k) := by
    intro k _
    have e1 : inner_product_form (w.A.field_map P ω) v0 = inner_product_form (w.A.field_map P (g k • ω)) (g k • v0) := by
      rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, smul_preserves_distance]
    have e2 := inner_lipschitz_in_second_arg (g k • v0) (w.A.field_map P (g k • ω)) (w.A.field_map P ω)
    have eval_rename_sum_inr_eq_aeval_map : dist (w.A.field_map P (g k • ω)) (w.A.field_map P ω) ≤ δ := le_trans (w.dist_nonexpanding_under P _ _) (homogeneous_component_preserved_under_move k)
    have bounded_rational_projection_from_linear_map := inner_lipschitz_in_second_arg (w.A.field_map P ω) (g k • v0) (u k)
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at bounded_rational_projection_from_linear_map
    rw [inner_symm_normed_cone_structure (g k • v0), inner_symm_normed_cone_structure (g k • v0), hgn] at e2
    have h5 : norm_from_origin v0 * dist (w.A.field_map P (g k • ω)) (w.A.field_map P ω) ≤ δ * norm_from_origin v0 := by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map (norm_nonneg_normed_cone_structure_3 _)
    have reduction_coordinate_height_dichotomy : norm_from_origin ω * dist (g k • v0) (u k) ≤ norm_from_origin ω * (√C * phi_is_nonzero) :=
      mul_le_mul_of_nonneg_left (dist_gv_u_bound k) (norm_nonneg_normed_cone_structure_3 _)
    linarith
  have hM := amfm_entropy_decomposition.convolution_identity_amfm_entropy_decomposition (w.A.res P) hK hq h_shifted_proper_action pointwise_sum_lift hsi
  have h_power_ineq_6 := amfm_entropy_decomposition.W_norm_squared_formula (w.A.res P) hK hq (X := X) (P := (P : ℕ)) h_shifted_proper_action
  have hv' := amfm_entropy_decomposition.main_entropy_inequality_amfm_entropy_decomposition w hq S hS hS0 P hn h_shifted_proper_action pointwise_sum_lift hsi hκ₁ hT hpos
  have norm_omega_eq := amfm_entropy_decomposition.main_variance_formula w hq S hS hS0 h_shifted_proper_action
  have h_majorant_bound := amfm_entropy_decomposition.finset_mean_variance_bound Finset.univ (w.A.field_map P ω) _ _ u hu hM
  rw [Finset.card_univ, Fintype.card_fin, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, h_power_ineq_6] at h_majorant_bound
  have valuation_compat_3 : 0 ≤ C := by positivity
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  have term_pnhpix : 0 ≤ phi_is_nonzero := by rw [phi_bound, entropy_growth_bound]; positivity
  have norm_sq_sum : norm_from_origin ω ^ 2 = ∑ α, (norm_from_origin (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * inner_product_form (S α (X α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) + n * Real.log P) := norm_omega_eq
  have hS2 : ∀ α, norm_from_origin (S α (X α)) ^ 2 ≤ 4 * T := fun α => by
    have h := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 (S α (X α))) (hnorm α) 2
    rwa [mul_pow, Real.sq_sqrt valuation_subring_integral, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have h_height_bound_17 : ∀ α, norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α))) ≤ √T := fun α => by
    have hL : Loc (mod_reduction_by_division (Ω α) (v α) (X α)) :=
      (h_det_unit α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), norm_sq_W_eq_H hL]
    refine Real.sqrt_le_sqrt (le_trans (entropy_upper_bound_log_card hL) ?_)
    rw [ZMod.card]; exact h_fderiv_dot α
  have h_surj_9 : ∀ α, |inner_product_form (S α (X α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))| ≤ 2 * T := fun α => by
    refine le_trans (inner_le_norm_mul_norm_normed_cone_structure_3 _ _) ?_
    calc norm_from_origin (S α (X α)) * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))
        ≤ (2 * √T) * √T := mul_le_mul (hnorm α) (h_height_bound_17 α) (norm_nonneg_normed_cone_structure_3 _) (by positivity)
      _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt valuation_subring_integral]
  exact amfm_entropy_decomposition.main_entropy_bound_additive_combinatorics_sieve_2 n hn (Lv := fun α => Real.log (v α)) (kth_power_subalgebra_galois_action := fun α => norm_from_origin (S α (X α)) ^ 2)
    (frame_param := fun α => inner_product_form (S α (X α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (v α) (X α)))) (s := fun α => (pointwise_sum_lift α : ℝ))
    t_pow_le_h_2 direct_sum_zero hLP h_fderiv_dot (fun α => (pointwise_sum_lift α).2) hκ₁ h_convolution term_pnhpix hS2 h_morphism_eval_4 h_surj_9 norm_sq_sum h_norm_bound_11 h_majorant_bound hv' hγ

end additive_combinatorics_sieve
