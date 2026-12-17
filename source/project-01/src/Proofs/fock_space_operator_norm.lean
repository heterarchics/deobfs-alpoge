import Proofs.matrix_gramian_commutator

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic

theorem teichmuller_lifting_and_ramification.low {E : Type} [NormedAddCommGroup E] (x y : E) {b : ℝ} (h : ‖y‖ ≤ b) : ‖x‖ ^ 2 - 2 * ‖x‖ * b ≤ ‖x + y‖ ^ 2 := by
  have a := abs_norm_sub_norm_le x (-y)
  rw [norm_neg, sub_neg_eq_add] at a
  have c := (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) a 2)
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg x), sq_nonneg ‖y‖]

theorem teichmuller_lifting_and_ramification.to_nat_primrec {n : ℕ} (F : hermitian_complex_structure n) : 0 ≤ size F := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem teichmuller_lifting_and_ramification.mollified_bound (sl : coefficient_height_control) {n : ℕ} (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : hermitian_complex_structure n →ₗ[ℂ] E) :
    ∃ c ≥ (0 : ℝ), ∀ ξ : hermitian_complex_structure n, ξ.IsHomogeneous d → ‖f ξ‖ ≤ c * size ξ := by
  obtain ⟨s, -, h⟩ := (sl n d).2.1
  refine ⟨∑ α ∈ s, ‖f (monomial α 1)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ m => ?_⟩
  rw [congrArg f (h ξ m).1, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((sl n d).1 ξ ξ 1 α).1 (norm_nonneg _)

theorem teichmuller_lifting_and_ramification.double_commutator_map (family_restrict_to_inl : matrix_embedding_properties_fock_space_operator_algebra_3) {r : ℕ} (T R N : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) {b : ℝ} (n : ‖to_int_finsupp N‖ = 1) (h : ‖to_int_finsupp R‖ ≤ b * ‖s‖ ^ 2) :
    ‖to_int_finsupp (Tᴴ * N - N * Tᴴ)‖ ^ 2 * ‖s‖ ^ 2 - 4 * b * ‖to_int_finsupp (Tᴴ * N - N * Tᴴ)‖ * ‖s‖ ^ 3 ≤ ‖to_int_finsupp ((s • T + R)ᴴ * N - N * (s • T + R)ᴴ)‖ ^ 2 := by
  have e : (s • T + R)ᴴ * N - N * (s • T + R)ᴴ = star s • (Tᴴ * N - N * Tᴴ) + (Rᴴ * N - N * Rᴴ) := by
    rw [conjTranspose_add, conjTranspose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have a := ((family_restrict_to_inl r).2 Rᴴ N).2.1
  have c := ((family_restrict_to_inl r).2 N Rᴴ).2.1
  rw [((family_restrict_to_inl r).2 R R).2.2.1, n] at a c
  have l : ‖to_int_finsupp (Rᴴ * N - N * Rᴴ)‖ ≤ 2 * (b * ‖s‖ ^ 2) := by
    rw [map_sub]
    linarith [norm_sub_le (to_int_finsupp (Rᴴ * N)) (to_int_finsupp (N * Rᴴ))]
  rw [e, map_add, map_smul]
  refine le_trans (le_of_eq ?_) (teichmuller_lifting_and_ramification.low _ _ l)
  rw [norm_smul, norm_star]
  ring

theorem main_implication_chain_fock_space_operator_algebra_2 : matrix_embedding_properties_fock_space_operator_algebra_3 → coefficient_height_control → bounded_multilinear_analytic → determinant_exp_inequality → analytic_log_concavity → representation_curvature_bound := by
  intro family_restrict_to_inl sl term_mul r_log_bound snd_equivariant_maps_and_constructible_functions_2 n d r θ hg p Φ ξ η t₀ N κ h_char_coeff_range_2 sum_is_type_fn char_coeff_range pointwise_eq_of_family_eq g_at_base hN e0 hκ
  obtain ⟨F, hF⟩ : ∃ F, Φ t₀ = F := ⟨_, rfl⟩
  obtain ⟨s1, -, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := sl n d
  obtain ⟨hη, C₀, h₀⟩ := (main_theorem_chain_3_main_implication_chains Φ t₀ h_char_coeff_range_2).2.2 η pointwise_eq_of_family_eq
  have main_upper_bound_expression : periodicity_data d (Φ t₀) := ⟨h_char_coeff_range_2.2.self_of_nhds, sum_is_type_fn⟩
  rw [hF] at g_at_base hN e0 hκ h₀ main_upper_bound_expression
  obtain ⟨B₁, B₂, C, δ, C0, δ0, fr⟩ := hg.frame F main_upper_bound_expression
  obtain ⟨c, c0, hc⟩ := teichmuller_lifting_and_ramification.mollified_bound sl d (to_int_finsupp ∘ₗ θ F)
  have h_good_chart : derivation_frame_structure d (fun t => Φ t - F) t₀ := ⟨fun α => by simpa only [coeff_sub] using (h_char_coeff_range_2.1 α).fun_sub analyticAt_const, h_char_coeff_range_2.2.mono fun t h => h.sub main_upper_bound_expression.1⟩
  let w : Fin p → Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ := fun a => innerₛₗ ℂ (to_int_finsupp (N a)) ∘ₗ to_int_finsupp
  obtain ⟨K, hK⟩ : ∃ K, K = |C₀| + size η := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ b, size (ξ b t₀) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, 4 * (c * |C₀|) * ‖to_int_finsupp ((θ F η)ᴴ * N a - N a * (θ F η)ᴴ)‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := hK ▸ add_nonneg (abs_nonneg _) (teichmuller_lifting_and_ramification.to_nat_primrec η)
  have h_zero_smul : 0 ≤ L := hL ▸ add_nonneg (Finset.sum_nonneg fun _ _ => teichmuller_lifting_and_ramification.to_nat_primrec _) zero_le_one
  have elliptic_curve_axioms : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun _ _ => by positivity
  have ev : ∀ M e : ℝ, 0 < e → ∀ᶠ t in 𝓝 t₀, M * ‖t - t₀‖ < e := fun M e h =>
    (Continuous.tendsto' (f := fun t => M * ‖t - t₀‖) (by fun_prop) t₀ 0 (by simp)).eventually_lt_const h
  have h_eventually_homog : ∀ᶠ t in 𝓝 t₀, ∀ b, (ξ b t).IsHomogeneous d ∧ size (ξ b t - ξ b t₀) < 1 := eventually_all.2 fun b => (char_coeff_range b).2.and
    (((main_theorem_chain_2_main_implication_chains ℂ _ (ξ b) _ (char_coeff_range b).2.self_of_nhds (char_coeff_range b).2).1 (main_theorem_chain_3_main_implication_chains _ t₀ (char_coeff_range b)).1).eventually_lt_const one_pos)
  refine snd_equivariant_maps_and_constructible_functions_2 p (fun t a b => w a (θ F (ξ b t)) + w a (B₁ (Φ t - F) (ξ b t)) + w a (B₂ (Φ t - F) (Φ t - F) (ξ b t))) _ t₀ κ
    (r * (C * K ^ 3 * L) + (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)))
    (fun a b => (term_mul n d (w a ∘ₗ θ F) (B₁.compr₂ (w a)) (B₂.compr₂ (LinearMap.llcomp ℂ _ _ _ (w a)))).2 _ _ t₀ h_good_chart (char_coeff_range b)) (by simpa only [hF] using g_at_base) ?_ ?_
  · simp only [hF, sub_self, map_zero, LinearMap.zero_apply, add_zero]
    exact e0
  filter_upwards [h₀, h_good_chart.2, h_eventually_homog, ev 1 1 one_pos, ev K δ δ0, ev (C * K ^ 3) 1 one_pos, ev (c * K) 1 one_pos] with t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7
  obtain ⟨ζ, hζ⟩ : ∃ ζ, Φ t = F + ζ := ⟨_, (add_sub_cancel _ _).symm⟩
  simp only [hζ, add_sub_cancel_left] at a1 a2 ⊢
  generalize t - t₀ = s at *
  have u0 := norm_nonneg s
  rw [one_mul] at a_le_t_minus_invR_times_J_with_Q
  have box_power := a1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg _))
  have h_size_bound_10 : size ζ ≤ K * ‖s‖ := by
    have := (s1 (ζ - s • η) (s • η) 1 0).2.1
    rw [sub_add_cancel, (s1 η η s 0).2.2] at this
    rw [hK]
    linarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 a_le_t_minus_invR_times_J_with_Q.le two_ne_zero) (abs_nonneg C₀)]
  have power_p_minus_one_in_closure : C * size ζ ^ 3 ≤ C * K ^ 3 * ‖s‖ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (teichmuller_lifting_and_ramification.to_nat_primrec ζ) h_size_bound_10 3) C0
  have gamma_def : ‖to_int_finsupp (θ F ζ)‖ ≤ c * K * ‖s‖ := (hc ζ a2).trans ((mul_le_mul_of_nonneg_left h_size_bound_10 c0).trans_eq (mul_assoc _ _ _).symm)
  have symplectic_action_implies_matrix_en : ‖to_int_finsupp (θ F ζ)‖ ^ 4 ≤ (c * K) ^ 4 * ‖s‖ ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) gamma_def 4).trans ((mul_pow _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0 a_le_t_minus_invR_times_J_with_Q.le (by norm_num)) (by positivity)))
  obtain ⟨U, V, du, cl⟩ := fr ζ a2 (h_size_bound_10.trans_lt iterated_double_bound_ackermann_five)
  have lo := r_log_bound r p _ U V N (fun b => θ (F + ζ) (ξ b t)) _ du (fun a => ⟨by obtain ⟨x, e⟩ := (hN a).2; exact e ▸ hg.comm F ζ x main_upper_bound_expression, (hN a).1⟩)
    (mul_nonneg C0 (pow_nonneg (teichmuller_lifting_and_ramification.to_nat_primrec ζ) 3)) (power_p_minus_one_in_closure.trans ((mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 a_le_t_minus_invR_times_J_with_Q.le three_ne_zero) (by positivity)).trans iterate_ack_four_le_ack_six.le)) (gamma_def.trans a7.le)
  have p1 : 0 ≤ r * (C * K ^ 3 * L) * ‖s‖ ^ 3 := by positivity
  have p2 : 0 ≤ (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)) * ‖s‖ ^ 3 := by positivity
  refine ⟨_, fun a b => ?_, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)) lo⟩
  · have x : size (ξ b t) ≤ L := by
      have := (s1 (ξ b t₀) (ξ b t - ξ b t₀) 1 0).2.1
      rw [add_sub_cancel] at this
      linarith [(a3 b).2, Finset.single_le_sum (fun b _ => teichmuller_lifting_and_ramification.to_nat_primrec (ξ b t₀)) (Finset.mem_univ b)]
    have y := ((family_restrict_to_inl r).2 _ 0).2.2.2.2.2 _ fun i j => (cl _ (a3 b).1 i j).trans (mul_le_mul power_p_minus_one_in_closure x (teichmuller_lifting_and_ramification.to_nat_primrec _) (by positivity))
    have v := norm_inner_le_norm (𝕜 := ℂ) (to_int_finsupp (N a)) (to_int_finsupp (Vᴴ * θ (F + ζ) (ξ b t) * U - (θ F (ξ b t) + B₁ ζ (ξ b t) + B₂ ζ ζ (ξ b t))))
    rw [(hN a).1, one_mul] at v
    rw [← map_add, ← map_add]
    refine ((congrArg norm (map_sub (w a) _ _).symm).trans_le (v.trans y)).trans ?_
    linarith
  · have e : θ F ζ = s • θ F η + θ F (ζ - s • η) := by rw [map_sub, map_smul, add_sub_cancel]
    have x := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => teichmuller_lifting_and_ramification.double_commutator_map family_restrict_to_inl (θ F η) (θ F (ζ - s • η)) (N a) s (hN a).1
      ((hc _ (a2.sub ((homogeneousSubmodule (Fin n) ℂ d).smul_mem s hη))).trans ((mul_le_mul_of_nonneg_left box_power c0).trans_eq (mul_assoc _ _ _).symm))
    rw [← e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hQ] at x
    linarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖s‖), mul_le_mul_of_nonneg_left power_p_minus_one_in_closure (p.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_left symplectic_action_implies_matrix_en (p.cast_nonneg (α := ℝ))]

end derivation_frame_existence.spectral_sl2_analytic
