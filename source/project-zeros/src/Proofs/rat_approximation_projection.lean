module

public import Proofs.projection_norm_quasirandom
public import Proofs.quasirandom_projection_norm
public import Proofs.lambda_power_bounds

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
open normed_smul_metric_space lattice_element_bounds_and_evaluations

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {C₀ : ℕ}

structure is_rat_approximation_projection_norm_quasirandom_bounds (d : entropy_structure A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ)
    (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.sigma_r_V 16
  high : (r : ℝ) * s.sigma_r_V 16 ≤ R + 3 * s.lam * s.t + s.sc_inv_lam_pow_c 16
  fin : A.finite_step_range_condition z₀
  eta_decay_rate : step_function_periodic_bounded z₀ (s.sigma_r_V 16) (r * s.sigma_r_V 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.step_mean| ≤ 2 * s.sc_inv_lam_pow_c 16
  Z_satisfies_relation : dist z₀ (y ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • G) ≤ 3 * s.sc_inv_lam_pow_c 16
  red : weight_exception_sum_bound (s.sc_inv_lam_pow_c 16) fun p : divisibility_constraints_full C₀ s.J =>
    dist (A.field_map p.1 z₀) (A.field_map p.1 y ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • A.field_map p.1 G) ≤ 3 * s.sc_inv_lam_pow_c 16

theorem IsRat.step_function_radius_nonneg {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R := by
  by_contra hR
  have h₁ : valued_lattice.val (⊤ : A.M.Sub Unit) = 1 := submodule_index_one A
  rw [h.range.1.symm.trans (h.range.2 _ (by linarith)), valued_complete_lattice.val_bot] at h₁
  exact zero_ne_one h₁

theorem existence_of_good_approximation_approximation_bounds_3 (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C₁ : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, is_rat_approximation_projection_norm_quasirandom_bounds d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', hC'⟩ := binary_sum_rational_existence hA h₀ (c + 16)
  refine ⟨c + C' + 3, ?_⟩
  filter_upwards [hC', u_eventually_positive_approximate_embedding_pairing, t_eventually_ge_const 4, lam_eventually_ge_const 4, eventually_positive_antitone_sequences_probabilistic_independence_bounds, J_dominates_const_times_lam_pow 1 (c + 2)]
    with s height_product_bound_height_invariance_and_dependence hp ht hl hti left_kernel_of_one_minus_eps
  intro y G R D hy hG hR hD
  have hN := bound_by_lam (s := s) (by linarith) (by linarith)
  have hT := hti.2.2.1 16
  have analytic_approx : s.sc_inv_lam_pow_c 16 ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using hti.2.2.2 (Nat.zero_le 16)
  have r_nonneg := IsRat.step_function_radius_nonneg hy
  have h0 : (0 : ℝ) ≤ s.lam := by linarith
  have house_pow_le_pow_house : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ (by linarith)
  have hc := pow_nonneg h0 c
  have e₁ : epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam * (s.t + 1) ≤ s.lam ^ 3 := by
    nlinarith [mul_le_mul hN (show s.t + 1 ≤ 2 * s.lam by linarith) (by linarith) (by linarith)]
  have e₂ : epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam * s.lam ^ c ≤ s.lam ^ (c + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hN hc, mul_le_mul_of_nonneg_right hl hc,
      pow_add s.lam c 2]
  have modular_estimates := le_self_pow₀ (by linarith : 1 ≤ s.J) (show 3 ≠ 0 by norm_num)
  obtain ⟨u, hu, hdu, h_ae_nonsingular⟩ := height_product_bound_height_invariance_and_dependence y _ R _ D _ hy (hG.smul hA _) (hR.trans (house_pow_le_pow_house (by omega)))
    (e₁.trans (house_pow_le_pow_house (by omega))) (hD.trans modular_estimates) ((e₂.trans (by simpa using left_kernel_of_one_minus_eps)).trans modular_estimates)
  have hx : 0 ≤ (R + 3 * s.lam * s.t) / s.sc_inv_lam_pow_c 16 := div_nonneg (by nlinarith) hT.le
  have bound_monotone_exponent := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at bound_monotone_exponent
  have ideal_restriction_norm_bound := (div_le_iff₀ hT).1 (Nat.le_ceil ((R + 3 * s.lam * s.t) / s.sc_inv_lam_pow_c 16))
  generalize ⌈(R + 3 * s.lam * s.t) / s.sc_inv_lam_pow_c 16⌉₊ = r at bound_monotone_exponent ideal_restriction_norm_bound
  obtain ⟨z₀, hfin, h_shifted_arg_fin, hDz, det_nonzero, h_sieve_weight_2⟩ := IsRat.quantize_step hA hu hT (R' := r * s.sc_inv_lam_pow_c 16) (by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ s.t + 1),
      mul_le_mul_of_nonneg_left ht h0])
  have h_log_height_bound := nat_cast_eq (s := s) (by linarith) 16
  have pow_k_eq_16 := hti.2.2.2 (show 16 ≤ c + 16 by omega)
  refine ⟨r, z₀, by rwa [h_log_height_bound], by rw [h_log_height_bound]; exact bound_monotone_exponent.le, hfin, by rwa [h_log_height_bound], ?_, h_sieve_weight_2,
    (dist_triangle _ u _).trans (by linarith), h_ae_nonsingular.mono pow_k_eq_16 fun p hq => ?_⟩
  · nlinarith [house_pow_le_pow_house (show c + 2 ≤ c + C' + 2 by omega), house_pow_le_pow_house (show C' ≤ c + C' + 2 by omega),
      pow_succ s.lam (c + C' + 2), mul_le_mul_of_nonneg_right hl (pow_nonneg h0 (c + C' + 2))]
  · rw [show A.field_map p.1 (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • G) = epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • A.field_map p.1 G from
      step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps ..] at hq
    linarith [restriction_is_contraction p.1 z₀ u, dist_triangle (A.field_map p.1 z₀) (A.field_map p.1 u)
      (A.field_map p.1 y ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • A.field_map p.1 G)]

theorem mass_distribution_injective (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.sc_J_pow_floor C₀ + 1) → equiv_relabeling_as_monodromy_matrix) (σ : Fin (2 * r) → Fin (s.sc_J_pow_floor C₀ + 1)), A.finite_step_range_condition z₀ →
    step_function_periodic_bounded z₀ (s.sigma_r_V 16) (r * s.sigma_r_V 16) → (r : ℝ) * s.sigma_r_V 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (fin_succ_cast_to_field ℚ ∘ σ) →
    A.finite_step_range_condition (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.sigma_r_V 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.sigma_r_V 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    weight_exception_sum_bound (s.sc_inv_lam_pow_c 21) fun p : divisibility_constraints_full C₀ s.J => Function.Injective (fin_succ_cast_to_field (algebraic_closure_zmod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : algebraic_closure_zmod p.1) ≠ fin_succ_cast_to_field _ (σ v)) →
      dist (A.field_map p.1 (scaled_frame_vector_probabilistic_independence_bounds_3 A.mass (fin_succ_cast_to_field ℚ) (s.sigma_r_V 16) r (fun i => g i • z₀) σ x))
        (scaled_frame_vector_probabilistic_independence_bounds_3 (A.res p.1).mass (fin_succ_cast_to_field _) (s.sigma_r_V 16) r (fun i => g i • A.field_map p.1 z₀) σ x) ≤
          s.sc_inv_lam_pow_c 21 := by
  filter_upwards [power_ordering_eventually h₀, elliptic_curve_point_approximation_probabilistic_independence_bounds_5 hA h₀ 21, u_eventually_positive_approximate_embedding_pairing, lam_eventually_ge_const (4 * C), eventually_positive_antitone_sequences_probabilistic_independence_bounds,
    J_dominates_const_times_lam_pow 1 16] with s hs last_component_7 hp h_iterate_bound_10 hti left_kernel_of_one_minus_eps
  intro r z₀ g σ fin eta_decay_rate hr hD hinj
  obtain ⟨r_le_lambda_sq, nonvanishing_log_representation, -, -⟩ := hs r hr
  have hl : 0 < s.lam := by linarith
  have h_log_height_bound := nat_cast_eq hl.le 16
  have hT : s.sc_inv_lam_pow_c 16 * s.lam ^ 16 = 1 := by simpa [Sc.sc_inv_lam_pow_c] using lambda_power_shift_identity hl 0 16
  have valuation_subring_integral := (hti.2.2.1 16).le
  have analytic_approx : s.sc_inv_lam_pow_c 16 ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using hti.2.2.2 (Nat.zero_le 16)
  have h_threshold_pos : 0 < s.sigma_r_V 16 := by rw [← NNReal.coe_pos, h_log_height_bound]; exact hti.2.2.1 16
  obtain ⟨hfin, h_analytic_3⟩ := averaging_weight_upper_bound g hA h_threshold_pos fin eta_decay_rate hinj
  refine ⟨hfin, h_analytic_3.trans ?_, ?_⟩
  · have h₁ : C * (2 * r) ^ 2 * Real.log (2 * (s.sc_J_pow_floor C₀ + 1) * (2 * r)) ≤
        C * (2 * s.lam ^ 20) ^ 2 * s.lam :=
      (mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg hA.nonneg (sq_nonneg _))).trans
        (by have := hA.nonneg; gcongr)
    rw [h_log_height_bound]
    nlinarith [mul_le_mul_of_nonneg_left h₁ valuation_subring_integral, congrArg (4 * C * s.lam ^ 25 * ·) hT,
      mul_le_mul_of_nonneg_right (h_iterate_bound_10.trans (le_self_pow₀ (by linarith) (by norm_num : 17 ≠ 0)))
        (pow_pos hl 25).le]
  obtain ⟨hU, hsum⟩ := averaging_preserves_membership_and_weight g (σ := σ) hA h_threshold_pos fin eta_decay_rate
  obtain ⟨E, hE, hH, h_cond⟩ := exists_extension_with_constraints hinj hU
  have h_matrix_eq : E.total_rank_sum = 2 * r := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, hE, build_frame_data_probabilistic_independence_bounds_3]
  refine (last_component_7 E ?_ ?_ ?_).mono le_rfl fun p hq h' x hx => ?_
  · rw [h_matrix_eq]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ s.lam) (pow_pos hl 20).le,
      pow_succ s.lam 20]
  · rw [h_matrix_eq, hH]; push_cast; exact nonvanishing_log_representation.trans (le_self_pow₀ (by linarith) (by norm_num))
  · have e : ∑ v, d.D (E.z v) = s.lam ^ 16 * d.D z₀ := by
      rw [← hsum, ← mul_assoc, show s.lam ^ 16 * (s.sigma_r_V 16 : ℝ) = 1 by rw [h_log_height_bound, mul_comm, hT],
        one_mul]; simp only [hE, build_frame_data_probabilistic_independence_bounds_3]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hD (pow_pos hl 16).le, pow_le_pow_right₀
      (by linarith : 1 ≤ s.J) (show 3 ≤ 4 by norm_num), mul_le_mul_of_nonneg_right (one_mul
        (s.lam ^ 16) ▸ left_kernel_of_one_minus_eps) (sq_nonneg s.J)]
  · exact (reduction_distance_bound_projection_norm_quasirandom_bounds g p.1 hinj h' hE h_cond hq x hx).trans
      (by rw [h_log_height_bound]; exact mul_le_of_le_one_left (hti.2.2.1 21).le analytic_approx)

theorem field_infinite_lemma {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι]
    {W : admissible_structure_entropy_decomposition_determinant K} (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (g : ι → equiv_relabeling_as_monodromy_matrix) (z₀ : W.M.F)
    (σ : Fin (2 * r) → ι) :
    let ξ := scaled_frame_vector_probabilistic_independence_bounds_3 W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      norm_from_origin z₀ ^ 2 - norm_from_origin (ξ 0) ^ 2 + 2 * (norm_from_origin (ξ 0) ^ 2 - 𝔼 i, inner_product_form (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have hd : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 =
      norm_from_origin z₀ ^ 2 + norm_from_origin (ξ 0) ^ 2 - 2 * inner_product_form (g i • z₀) (ξ (ν i)) := fun i => by
    rw [inner_product_form, independent_of_s_probabilistic_independence_bounds W.mass σ (ν i) 0, show norm_from_origin (g i • z₀) = norm_from_origin z₀ by
      rw [norm_from_origin, norm_from_origin, ← (isometry_smul W.M.F (g i)).dist_eq z₀ 0, smul_zero_eq_zero_indexed_family_kernel_3]]; ring
  simp_rw [hd]
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring

theorem prime_dist_bound (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1)
    {g : ℕ → equiv_relabeling_as_monodromy_matrix} (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F)
    (index_map_x : algebraic_closure_zmod P → (A.res P).M.F) (c : Fin k → algebraic_closure_zmod P) {δ : ℝ}
    (h : ∀ x : ℕ, (∀ v, (x : algebraic_closure_zmod P) ≠ c v) → dist (A.field_map P (ξ x)) (index_map_x x) ≤ δ) :
    dist (g P • A.field_map P z₀) (A.field_map P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', hi, hi', hf⟩ := pair_sum_rms_bound (K := algebraic_closure_zmod P) (P : ℕ) P.2.pos hk hm c
    fun j : Fin (m + 1) => dist (g (j + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ j))
  have hx : fin_succ_cast_to_field (algebraic_closure_zmod P) i' = fin_succ_cast_to_field (algebraic_closure_zmod P) i := by
    simp only [fin_succ_cast_to_field]; push_cast [hi']; rw [CharP.cast_eq_zero (algebraic_closure_zmod P) (P : ℕ)]; ring
  have e₁ : dist (A.field_map P (ξ (fin_succ_cast_to_field ℚ i))) (index_map_x (fin_succ_cast_to_field _ i)) ≤ δ := h _ hi
  have e₂ : dist (index_map_x (fin_succ_cast_to_field _ i)) (A.field_map P (ξ (fin_succ_cast_to_field ℚ i'))) ≤ δ := by
    rw [dist_comm, ← hx]; exact h _ (show ∀ v, fin_succ_cast_to_field (algebraic_closure_zmod P) i' ≠ c v from hx ▸ hi)
  rw [dist_comm, ← (isometry_smul _ (g (i + 1))).dist_eq, ← mul_smul, ← hg, ← add_right_comm, ← hi',
    ← projection_commutes_with_smul_probabilistic_independence_bounds_3, ← projection_commutes_with_smul_probabilistic_independence_bounds_3]
  linarith [dist_triangle4 (A.field_map P (g (i + 1) • z₀)) (A.field_map P (ξ (fin_succ_cast_to_field ℚ i)))
    (A.field_map P (ξ (fin_succ_cast_to_field ℚ i'))) (A.field_map P (g (i' + 1) • z₀)),
    dist_triangle (A.field_map P (ξ (fin_succ_cast_to_field ℚ i))) (index_map_x (fin_succ_cast_to_field _ i)) (A.field_map P (ξ (fin_succ_cast_to_field ℚ i'))),
    restriction_is_contraction P (g (i + 1) • z₀) (ξ (fin_succ_cast_to_field ℚ i)),
    restriction_is_contraction P (ξ (fin_succ_cast_to_field ℚ i')) (g (i' + 1) • z₀), dist_comm (ξ (fin_succ_cast_to_field ℚ i')) (g (i' + 1) • z₀)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function
