module

public import Proofs.sieve_height_bound
public import Proofs.good_point_additive_sieve
public import Proofs.norm_transfer_gauss_sum
public import Proofs.weighted_prime_exception
public import Proofs.sl2_modular_approximation
public import Proofs.unipotent_matrix_height

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at lo hi h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)

theorem main_approximation_existence_additive_combinatorics_sieve_2 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (homogeneous_approx_bound : 100 ≤ poly_bounded_at) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at) (he₁ : e₁ ≤ poly_bounded_at)
    (approx_bound : poly_bounded_at ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (hτ : 0 ≤ τ) (tau_le_bound : τ ≤ tau_val) (h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * tau_val ≤ 1 / 2)
    (hc : Function.Injective c) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : saturation_set → ZMod N) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp)
    (h_norm_le_t : proper_analytic_action_data fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_diff_in_ideal : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T) (poly_inequality : V none = inv_apply_2 X)
    (v_bound : ∀ a, measurable_wrt (V (some (.inl a))) T₀) (hV₁ : ∀ b', measurable_wrt (V (some (.inr b'))) T₁) :
    ∃ y : w.A.M.F, w.A.finite_step_range_condition y ∧ is_step_function_matrix_step_filtration_foundations y (ceiling_w_squared_T_squared poly_bounded_at T) ∧
      dist y (hi.toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant T₁) ≤ 3 ∧
      p_adic_norm_formula y ^ 2 ≤ error_bound_expression_additive_combinatorics_sieve poly_bounded_at T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ h_step_filtration : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ v : Fin k, h_step_filtration.g v.castSucc = D.g v) →
        (∀ v : Fin k, h_step_filtration.z v.castSucc = D.z v) → (∀ v : Fin k, h_step_filtration.R v.castSucc = D.R v) →
        h_step_filtration.g (Fin.last k) = one_point_matrix_matrix_step_filtration_foundations OnePoint.infty → h_step_filtration.z (Fin.last k) = y →
        h_step_filtration.R (Fin.last k) = ceiling_w_squared_T_squared poly_bounded_at T →
        2 * k * (hi * sum_additive_combinatorics_sieve_3 n (fun b' : σ₁ => b (some (.inr b'))) +
            integrated_difference_real n (b none) (b (some (.inr j)))) - error_bound_expression_additive_combinatorics_sieve poly_bounded_at T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          p_adic_norm_formula (h_step_filtration.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 - p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 := by
  classical
  have analytic_approx_3 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have from_membership : 1 ≤ k := by omega
  have hgi : matrix_map_int_to_ring ℚ !![(0 : ℤ), 1; -1, 0] = one_point_matrix_matrix_step_filtration_foundations (OnePoint.infty : OnePoint ℚ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matrix_map_int_to_ring, one_point_matrix_matrix_step_filtration_foundations, Matrix.map_apply]
  have hdi : (!![(0 : ℤ), 1; -1, 0]).det = 1 := by simp [Matrix.det_fin_two]
  have hsi : (matrix_max_abs_entry !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ Real.exp (T ^ 2) := by
    have h1 : matrix_max_abs_entry !![(0 : ℤ), 1; -1, 0] ≤ 1 := by
      unfold matrix_max_abs_entry
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨a, b⟩ := q
      fin_cases a <;> fin_cases b <;> simp
    exact (by exact_mod_cast h1 : (matrix_max_abs_entry !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ 1).trans (Real.one_le_exp (sq_nonneg T))
  have hri : ∀ P : Nat.Primes, matrix_linear_form_apply !![(0 : ℤ), 1; -1, 0] (matrix_step_filtration_foundations.scaled_y0 (OnePoint.infty : OnePoint (algebraic_closure_zmod P))) = 0 := by
    intro P; simp [matrix_linear_form_apply, matrix_step_filtration_foundations.scaled_y0]
  have almost_every_def : ω.weight_exception_sum_bound ε fun P => Function.Injective
      (Fin.snoc (α := fun _ => OnePoint (algebraic_closure_zmod P)) (norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P c) OnePoint.infty) := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω injective_mod_p le_rfl fun P _ hP => ?_
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    intro u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v => simp [norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding] at huv
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp [norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding] at huv
      | cast v =>
        simp only [Fin.snoc_castSucc, norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding] at huv
        have h1 : (c u : algebraic_closure_zmod P) = (c v : algebraic_closure_zmod P) := OnePoint.coe_injective huv
        congr 1
        apply hP
        have hu : (c u : algebraic_closure_zmod P) = algebraMap (ZMod P) (algebraic_closure_zmod P) (c u : ZMod P) := by simp
        have boolean_component_weight : (c v : algebraic_closure_zmod P) = algebraMap (ZMod P) (algebraic_closure_zmod P) (c v : ZMod P) := by simp
        rw [hu, boolean_component_weight] at h1
        exact (algebraMap (ZMod P) (algebraic_closure_zmod P)).injective h1
  have h_spectrum := main_existence_theorem_additive_combinatorics_sieve_3 w b V none (some (.inr j)) c D analytic_approx_3 from_membership nonvanishing_log_representation hg hR hfin hD evasion_condition almost_every _ hdi hsi
    (fun _ => OnePoint.infty) hri almost_every_def hε hΛ
  clear hΛ
  have h_k_le_d : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have transition_matrix_existence : 0 < k := by omega
  have epsilon_minus_one_mem : ε < 1 := by
    by_contra h
    push_neg at h
    have : (5 : ℝ) ≤ k + 2 := by linarith
    nlinarith
  have h_e1_nonneg : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω (almost_every ⟨0, transition_matrix_existence⟩) epsilon_minus_one_mem
    obtain ⟨E, hE⟩ := evasion_condition P hP
    exact dist_nonneg.trans (hQ E hE)
  have hB0 : 0 ≤ B := (w.d.D_nonneg_witness_weighted_valuation (hfin ⟨0, transition_matrix_existence⟩)).trans (hD ⟨0, transition_matrix_existence⟩)
  have h3 := h_norm_le_t.1
  have hT₁ : Loc T₁ := Loc.pair_relation_base h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have height_bound_2 : H T₁ ≤ 3 * T := by
    have h1 : H T₁ ≤ H (fun ω => (X ω, T₀ ω, T₁ ω)) :=
      entropy_deterministic_map h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [proper_analytic_action_data.H h_norm_le_t] at h1
    refine h1.trans ?_
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card witt_vector_root_data * Fintype.card hp_decomp)).eq_or_lt with h0 | h0
    · have : ((N : ℝ) * ((Fintype.card witt_vector_root_data : ℝ) * Fintype.card hp_decomp)) = 0 := by
        push_cast at h0; rw [← h0]; ring
      rw [this, Real.log_zero]; linarith
    · push_cast at h0
      have hpos : (0 : ℝ) < N * ((Fintype.card witt_vector_root_data : ℝ) * Fintype.card hp_decomp) := mul_pos h_pos_n h0
      rw [Real.log_le_iff_le_exp hpos]
      have g_inverse_lipschitz : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [g_inverse_lipschitz]
      have k_nonneg : (0 : ℝ) ≤ Fintype.card witt_vector_root_data := Nat.cast_nonneg _
      have h_coeff_eq_15 : (0 : ℝ) ≤ Fintype.card hp_decomp := Nat.cast_nonneg _
      exact mul_le_mul hN (mul_le_mul h_diff_in_ideal h_one_le_norm h_coeff_eq_15 (Real.exp_pos T).le) (mul_nonneg k_nonneg h_coeff_eq_15) (Real.exp_pos T).le
  obtain ⟨y, hfy, integral_in_alg_closure, h_d_eq_eval, hdy, h_deriv_approx, hny⟩ :=
    existence_of_good_point_additive_combinatorics_sieve w hT homogeneous_approx_bound (hlo.trans hlh) hhi hT₁ (by linarith)
  have h_error_bound_3 : 0 ≤ error_term_bound_additive_combinatorics_sieve poly_bounded_at T tau_val (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold error_term_bound_additive_combinatorics_sieve mutual_info_fano_fintype; positivity
  refine ⟨y, hfy, integral_in_alg_closure, hdy, ?_, ?_⟩
  · unfold error_bound_expression_additive_combinatorics_sieve
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * poly_bounded_at * T := by positivity
    linarith
  intro h_step_filtration h_g_d_bound h_fixed_point h_nm hgl h_eval_vanishes radius_bound_2
  have r_l_eq_maximal_ideal : (h_step_filtration.R (Fin.last k) : ℝ) ≤ R := by
    rw [radius_bound_2]; unfold ceiling_w_squared_T_squared
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ poly_bounded_at ^ 2 * T ^ 2 by positivity)
    linarith only [h1, approx_bound]
  have h_analytic_4 : w.d.D (h_step_filtration.z (Fin.last k)) ≤ B + R := by
    rw [h_eval_vanishes]
    have h_busemann_retraction_2 : 10000 ≤ poly_bounded_at * T := by nlinarith only [homogeneous_approx_bound, hT]
    have h1 : hi * T ≤ poly_bounded_at * T := mul_le_mul_of_nonneg_right hhi (by linarith only [hT])
    have h2 : poly_bounded_at ≤ poly_bounded_at * T := by nlinarith only [homogeneous_approx_bound, hT]
    have h3 : 10000 * (poly_bounded_at * T) ≤ (poly_bounded_at * T) * (poly_bounded_at * T) :=
      mul_le_mul_of_nonneg_right h_busemann_retraction_2 (by linarith only [h_busemann_retraction_2])
    have h4 : (poly_bounded_at * T) * (poly_bounded_at * T) = poly_bounded_at ^ 2 * T ^ 2 := by ring
    linarith only [h_d_eq_eval, h1, h2, h3, h4, h_busemann_retraction_2, hhi, approx_bound, hB0]
  obtain ⟨P, h_weighted_homog_sum, h_injective_14, h_exists_result, h_membership, bound_monotone_exponent, diag_conjugator_low_eigenvalue⟩ :=
    h_spectrum h_step_filtration h_g_d_bound h_fixed_point h_nm (hgl.trans hgi.symm) r_l_eq_maximal_ideal (by rw [h_eval_vanishes]; exact hfy) h_analytic_4
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hinj : Function.Injective fun v => (c v : ZMod P) := by
    intro u v huv
    have h1 : (c u : algebraic_closure_zmod P) = (c v : algebraic_closure_zmod P) := by
      have hu : (c u : algebraic_closure_zmod P) = algebraMap (ZMod P) (algebraic_closure_zmod P) (c u : ZMod P) := by simp
      have boolean_component_weight : (c v : algebraic_closure_zmod P) = algebraMap (ZMod P) (algebraic_closure_zmod P) (c v : ZMod P) := by simp
      rw [hu, boolean_component_weight]; exact congrArg _ huv
    have h2 := h_injective_14 (a₁ := u.castSucc) (a₂ := v.castSucc) (by simp [norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding, int_to_one_point_coe, h1])
    exact Fin.castSucc_injective _ h2
  have hnd : norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P c =
      Fin.snoc (α := fun _ => OnePoint (algebraic_closure_zmod P)) (norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P c) OnePoint.infty := by
    funext v
    induction v using Fin.lastCases with
    | last => simp [norm_transfer_and_onepoint_embedding.int_to_onepoint_extend]
    | cast v => simp [norm_transfer_and_onepoint_embedding.int_to_onepoint_extend]
  exact norm_transfer_and_onepoint_embedding.main_inequality_large w j b V c D P h_weighted_homog_sum hT (hn P h_weighted_homog_sum) hcard hb homogeneous_approx_bound b_le_approximation he₁ hsupp prime_lower_bound hint hk
    sieve_nonzero_cond hlo hlh hhi hV h_exists_result hτ tau_le_bound h_bound_11 h_e1_nonneg hinj h_membership X T₀ T₁ h_norm_le_t hN h_diff_in_ideal h_one_le_norm poly_inequality v_bound hV₁ y (h_deriv_approx P) h_step_filtration h_fixed_point h_eval_vanishes
    (fun z hz => by rw [hnd] at hz ⊢; exact diag_conjugator_low_eigenvalue z hz _) (fun z hz => bound_monotone_exponent z hz _)

end additive_combinatorics_sieve
