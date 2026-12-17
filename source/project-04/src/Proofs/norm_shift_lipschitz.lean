import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace main_theorem_cond_implication_d

lemma norm_sq_nonneg_norm_sq_properties_and_scaling {m : ℕ} (ξ : complex_vector_main_multivariable_approximation m) : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
  Finset.sum_nonneg fun j _ => by positivity

lemma coordinate_norm_upper_bound {m : ℕ} (ξ : complex_vector_main_multivariable_approximation m) (i : Fin m) : ‖ξ i‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by
  have h1 : ‖ξ i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
    Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ξ i), sq_nonneg (‖ξ i‖ - 1)]

lemma polynomial_eval_lipschitz_bound {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) : ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧
    ∀ (ξ ζ : complex_vector_main_multivariable_approximation m) (d : ℝ), 0 ≤ d → d ≤ 1 → (∀ i, ‖ζ i - ξ i‖ ≤ d) →
      ‖MvPolynomial.eval ζ Q‖ ≤ K * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ N ∧
      ‖MvPolynomial.eval ζ Q - MvPolynomial.eval ξ Q‖ ≤ K * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖ + 1, 0, by linarith [norm_nonneg a], fun ξ ζ d hd _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, sub_self, norm_zero, pow_zero, mul_one]
    exact ⟨by linarith, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K1, height_bound_implications, hK1, h1⟩ := hp
    obtain ⟨K2, N2, hK2, h2⟩ := hq
    refine ⟨K1 + K2, height_bound_implications + N2, by linarith, fun ξ ζ d hd moller_column_decomposition hζ => ?_⟩
    obtain ⟨a1, box_power⟩ := h1 ξ ζ d hd moller_column_decomposition hζ
    obtain ⟨a2, box_scalar_multiple⟩ := h2 ξ ζ d hd moller_column_decomposition hζ
    have ht : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling ξ]
    have e1 : (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ height_bound_implications ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (height_bound_implications + N2) := pow_le_pow_right₀ ht (by omega)
    have e2 : (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ N2 ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (height_bound_implications + N2) := pow_le_pow_right₀ ht (by omega)
    have n1 : 0 ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ height_bound_implications := by positivity
    have shift_two : 0 ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ N2 := by positivity
    simp only [map_add]
    constructor
    · calc _ ≤ ‖MvPolynomial.eval ζ p‖ + ‖MvPolynomial.eval ζ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (height_bound_implications + N2) + K2 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (height_bound_implications + N2) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
        _ = _ := by ring
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) +
            (MvPolynomial.eval ζ q - MvPolynomial.eval ξ q)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ +
            ‖MvPolynomial.eval ζ q - MvPolynomial.eval ξ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (height_bound_implications + N2) * d + K2 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (height_bound_implications + N2) * d := by
          gcongr
          · exact box_power.trans (by gcongr)
          · exact box_scalar_multiple.trans (by gcongr)
        _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨K1, height_bound_implications, hK1, h1⟩ := hp
    refine ⟨3 * K1, height_bound_implications + 1, by linarith, fun ξ ζ d hd moller_column_decomposition hζ => ?_⟩
    obtain ⟨a1, box_power⟩ := h1 ξ ζ d hd moller_column_decomposition hζ
    obtain ⟨a0, -⟩ := h1 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)
    have ht : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by linarith [norm_sq_nonneg_norm_sq_properties_and_scaling ξ]
    have hi : ‖ζ i‖ ≤ 2 * (1 + squared_norm_sum_main_multivariable_approximation ξ) := by
      have := norm_sub_norm_le (ζ i) (ξ i)
      linarith [coordinate_norm_upper_bound ξ i, hζ i]
    have hu : 0 ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ height_bound_implications := by positivity
    simp only [map_mul, MvPolynomial.eval_X, pow_succ]
    constructor
    · rw [norm_mul]
      calc _ ≤ (K1 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ height_bound_implications) * (2 * (1 + squared_norm_sum_main_multivariable_approximation ξ)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ height_bound_implications * (1 + squared_norm_sum_main_multivariable_approximation ξ) := by positivity
          nlinarith
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) * ζ i +
            MvPolynomial.eval ξ p * (ζ i - ξ i)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ * ‖ζ i‖ +
            ‖MvPolynomial.eval ξ p‖ * ‖ζ i - ξ i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        _ ≤ (K1 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ height_bound_implications * d) * (2 * (1 + squared_norm_sum_main_multivariable_approximation ξ)) +
            (K1 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ height_bound_implications) * d := by
          gcongr
          exact hζ i
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ height_bound_implications * d := by positivity
          nlinarith

def shift {n : ℕ} (ξ : complex_vector_main_multivariable_approximation (n + 1)) (w : ℂ) : complex_vector_main_multivariable_approximation (n + 1) := ξ + w • Pi.single 0 1

lemma shift_at_zero {n : ℕ} (ξ : complex_vector_main_multivariable_approximation (n + 1)) (w : ℂ) : shift ξ w 0 = ξ 0 + w := by
  simp [shift]

lemma shift_at_succ {n : ℕ} (ξ : complex_vector_main_multivariable_approximation (n + 1)) (w : ℂ) (j : Fin n) : shift ξ w j.succ = ξ j.succ := by
  simp [shift, Fin.succ_ne_zero]

lemma shift_zero_coordinate_shift_and_lipschitz_bounds {n : ℕ} (ξ : complex_vector_main_multivariable_approximation (n + 1)) : shift ξ 0 = ξ := by
  simp [shift]

lemma shift_norm {n : ℕ} (ξ : complex_vector_main_multivariable_approximation (n + 1)) (w : ℂ) : ‖shift ξ w - ξ‖ = ‖w‖ := by
  simp [shift, norm_smul, Pi.norm_single]

lemma shift_differentiable {n : ℕ} (ξ : complex_vector_main_multivariable_approximation (n + 1)) : Differentiable ℂ (shift ξ) :=
  (differentiable_id.smul_const _).const_add ξ

lemma shift_height_bound {n : ℕ} (ξ : complex_vector_main_multivariable_approximation (n + 1)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 + squared_norm_sum_main_multivariable_approximation (shift ξ w) ≤ 3 * (1 + squared_norm_sum_main_multivariable_approximation ξ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [shift_at_zero, shift_at_succ]
  have hs : 0 ≤ ∑ j : Fin n, ‖ξ j.succ‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have h1 := norm_add_le (ξ 0) w
  have h2 : ‖ξ 0 + w‖ ^ 2 ≤ 2 * ‖ξ 0‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg (ξ 0 + w), norm_nonneg (ξ 0), norm_nonneg w, sq_nonneg (‖ξ 0‖ - ‖w‖)]
  nlinarith

def log_eval_norm {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (x : X) : ℝ :=
  Real.log (bounded_height_framework.height_bound_conjectures_2.le_sq_bound (fun (_ : Fin 1) (y : X) => MvPolynomial.eval (U.p y) U.Δ) x)

lemma log_eval_norm_eq {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (x : X) :
    log_eval_norm U x = 2 * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  simp only [log_eval_norm, bounded_height_framework.height_bound_conjectures_2.le_sq_bound, squared_norm_sum_main_multivariable_approximation, Finset.univ_unique, Finset.sum_singleton,
    Real.log_pow]
  push_cast
  ring

lemma log_eval_norm_is_admissible {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n) (hU : U.valid_branch_chart)
    (hQ : U.polynomial_growth_holomorphic fun x => MvPolynomial.eval (U.p x) U.Δ) : U.vertical_independent (log_eval_norm U) := by
  refine ⟨1, fun _ y => MvPolynomial.eval (U.p y) U.Δ, fun _ => hQ, fun x hx => ⟨?_, rfl⟩⟩
  simp only [bounded_height_framework.height_bound_conjectures_2.le_sq_bound, squared_norm_sum_main_multivariable_approximation, Finset.univ_unique, Finset.sum_singleton]
  exact pow_pos (norm_pos_iff.2 (hU.2.1 x hx)) 2

end main_theorem_cond_implication_d

theorem main_theorem_cond_implication_d : cond_implication_d_prop := by
  intro L n X _ U φ hU hφ
  obtain ⟨E, c, hE⟩ := L.pointwise (n + 1) X U Unit (fun _ => φ) hU (fun _ => hφ)
  have phi_comp_i_eq_s : φ ∈ Submodule.span ℝ (range fun _ : Unit => φ) := Submodule.subset_span ⟨(), rfl⟩
  obtain ⟨hQ, -, -, -, -, -, hα, -, hT⟩ := L.weakly_differentiable_of_norm_bounded (n + 1) X U hU
  obtain ⟨-, A, galois_ring_of_integers, hA⟩ := hT φ hφ
  obtain ⟨-, -, threshold_bound_2, -⟩ := L.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hU
  obtain ⟨K, N, hK, coefficients_realizable_as_mvpolynomials⟩ := main_theorem_cond_implication_d.polynomial_eval_lipschitz_bound U.Δ
  have abs_norm_pos_4 : 0 < K := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (U.Δ.totalDegree : ℝ) + 1 := ⟨_, rfl⟩
  have k0_nonneg : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * N + A * K0 + c := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = A + 2 * E + 2 := ⟨_, rfl⟩
  refine ⟨M • U.α + (-Lr / 2) • main_theorem_cond_implication_d.log_eval_norm U, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
      (Submodule.smul_mem _ _ (Submodule.subset_span (main_theorem_cond_implication_d.log_eval_norm_is_admissible U hU (hQ U.Δ))))
  intro a g hg hg0 hfg
  obtain ⟨-, -, C1, spectrum_map_comp_2⟩ := hE φ phi_comp_i_eq_s (U.submodule_x a * g) hfg
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (A * K0 + c) * Real.log 3 + (A + 2 * E) * Real.log 2 + galois_ring_of_integers +
      2 * Real.log 16 + 2 * Real.log K := ⟨_, rfl⟩
  refine ⟨hg, hg0, max C1 1 * Real.exp K1, fun x hx => ?_⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = U.p x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + squared_norm_sum_main_multivariable_approximation ξ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖MvPolynomial.eval ξ U.Δ‖ := ⟨_, rfl⟩
  have h_delta_2 : 0 < δ := by rw [hδ, hξ]; exact norm_pos_iff.2 (hU.2.1 x hx)
  have height_eq_one_when_in_ring : 1 ≤ t := by rw [ht]; linarith [main_theorem_cond_implication_d.norm_sq_nonneg_norm_sq_properties_and_scaling ξ]
  have h_t_pos : 0 < t := by linarith
  have applied_result : 1 ≤ t ^ N := one_le_pow₀ height_eq_one_when_in_ring
  have h_delta_bound_6 : δ ≤ K * t ^ N := by
    rw [hδ, ht]; exact (coefficients_realizable_as_mvpolynomials ξ ξ 0 le_rfl zero_le_one (fun j => by simp)).1
  obtain ⟨R, hR⟩ : ∃ R, R = δ / (2 * K * t ^ N) := ⟨_, rfl⟩
  have h_r_nonneg : 0 < R := by rw [hR]; positivity
  have h_eventually_bound : R ≤ 1 / 2 := by
    rw [hR, div_le_iff₀ (by positivity)]; nlinarith
  have closed_under_d : ∀ ζ ∈ ball ξ R, δ / 2 ≤ ‖MvPolynomial.eval ζ U.Δ‖ := by
    intro ζ hζ
    have hd : ∀ i, ‖ζ i - ξ i‖ ≤ R := fun i => by
      have := norm_le_pi_norm (ζ - ξ) i
      rw [mem_ball, dist_eq_norm] at hζ
      simp only [Pi.sub_apply] at this
      linarith
    have h1 := (coefficients_realizable_as_mvpolynomials ξ ζ R h_r_nonneg.le (by linarith) hd).2
    have k_div_r_nonneg : K * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ N * R = δ / 2 := by
      rw [hR, ← ht]; field_simp
    have h2 := norm_sub_norm_le (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    have h3 := norm_sub_rev (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    rw [← hδ] at h2
    linarith
  obtain ⟨σ, hσ, hbij⟩ := threshold_bound_2 (ball ξ R) isOpen_ball (convex_ball ξ R)
    (fun ζ hζ => norm_pos_iff.1 (by linarith [closed_under_d ζ hζ]))
  have hxf : x ∈ U.fiber_of_p ξ := ⟨hx, hξ.symm⟩
  obtain ⟨i, -, hi⟩ := (hbij ξ (mem_ball_self h_r_nonneg)).surjOn hxf
  have hs := hσ i
  have hgd : DifferentiableOn ℂ (g ∘ σ i) (ball ξ R) := hg _ _ hs
  have hmaps : ∀ w : ℂ, ‖w‖ < R → main_theorem_cond_implication_d.shift ξ w ∈ ball ξ R := fun w hw => by
    rw [mem_ball, dist_eq_norm, main_theorem_cond_implication_d.shift_norm]; exact hw
  have hdiff : DifferentiableOn ℂ (fun w => g (σ i (main_theorem_cond_implication_d.shift ξ w))) (ball 0 R) := by
    refine hgd.comp (main_theorem_cond_implication_d.shift_differentiable ξ).differentiableOn ?_
    intro w hw; exact hmaps w (by simpa using hw)
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = a 0 + ∑ j : Fin n, a j.succ * ξ j.succ - ξ 0 := ⟨_, rfl⟩
  obtain ⟨ρ, rho_pos, h_rho_bound_5, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ w : ℂ, ‖w‖ = ρ → R / 8 ≤ ‖w - cc‖ := by
    by_cases hc : ‖cc‖ ≤ 3 * R / 8
    · refine ⟨R / 2, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le w cc; linarith
    · refine ⟨R / 4, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le cc w; rw [norm_sub_rev] at this; linarith
  obtain ⟨log_expr, chi_eq_phi_minus_softplus⟩ : ∃ log_expr : ℝ, log_expr = M * Real.log t - Lr * Real.log δ := ⟨_, rfl⟩
  have h_l1_norm_height : 0 < max C1 1 * Real.exp (K1 + log_expr) :=
    mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _)
  have h_sphere_subset : ∀ w : ℂ, ‖w‖ = ρ →
      ‖g (σ i (main_theorem_cond_implication_d.shift ξ w))‖ ^ 2 ≤ max C1 1 * Real.exp (K1 + log_expr) := by
    intro w hw
    have h_nhds : main_theorem_cond_implication_d.shift ξ w ∈ ball ξ R := hmaps w (by linarith)
    obtain ⟨h_y_in_omega, hpy⟩ := hs.2.2 _ h_nhds
    have group_convolution_form : U.submodule_x a (σ i (main_theorem_cond_implication_d.shift ξ w)) = w - cc := by
      simp only [structure_with_polynomial_data.submodule_x, hpy, main_theorem_cond_implication_d.shift_at_zero, main_theorem_cond_implication_d.shift_at_succ, hcc]
      ring
    have hDz := closed_under_d _ h_nhds
    have h_normalized_ratio : R / 8 ≤ ‖U.submodule_x a (σ i (main_theorem_cond_implication_d.shift ξ w))‖ := by rw [group_convolution_form]; exact hρ w hw
    have alpha_y_coord_eq : U.α (σ i (main_theorem_cond_implication_d.shift ξ w)) ≤ Real.log 3 + Real.log t := by
      have h3 := main_theorem_cond_implication_d.shift_height_bound ξ w (by linarith)
      rw [← Real.log_mul (by norm_num) (by linarith)]
      show Real.log (1 + squared_norm_sum_main_multivariable_approximation (U.p (σ i (main_theorem_cond_implication_d.shift ξ w)))) ≤ _
      rw [hpy, ht]
      exact Real.log_le_log
        (by linarith [main_theorem_cond_implication_d.norm_sq_nonneg_norm_sq_properties_and_scaling (main_theorem_cond_implication_d.shift ξ w)]) h3
    have cont_diff_at_two := hA _ h_y_in_omega
    simp only at cont_diff_at_two
    rw [hpy, ← hK0] at cont_diff_at_two
    have h_extend_poly_y := spectrum_map_comp_2 _ h_y_in_omega
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, norm_mul, norm_pow,
      hpy] at h_extend_poly_y
    set h_structure := ‖MvPolynomial.eval (main_theorem_cond_implication_d.shift ξ w) U.Δ‖ with eval_norm_shift
    set F := ‖U.submodule_x a (σ i (main_theorem_cond_implication_d.shift ξ w))‖ with h_theta_zero_linear
    set G := ‖g (σ i (main_theorem_cond_implication_d.shift ξ w))‖ with h_zero
    set h_alpha_shifted := U.α (σ i (main_theorem_cond_implication_d.shift ξ w)) with h_shifted_coord
    set lift_alg_hom := φ (σ i (main_theorem_cond_implication_d.shift ξ w)) with h_31
    have l_ne_one : Real.log (δ / 2) ≤ Real.log h_structure := Real.log_le_log (by positivity) hDz
    have linear_le_tower : Real.log (δ / 2) = Real.log δ - Real.log 2 := Real.log_div h_delta_2.ne' two_ne_zero
    have h_witness_48 : Real.log (R / 8) = Real.log δ - Real.log 16 - Real.log K - N * Real.log t := by
      have : R / 8 = δ / (16 * K * t ^ N) := by rw [hR]; field_simp; ring
      rw [this, Real.log_div h_delta_2.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) abs_norm_pos_4.ne', Real.log_pow]
      ring
    have hp1 : (A : ℝ) * (K0 * h_alpha_shifted) ≤ A * (K0 * (Real.log 3 + Real.log t)) := by gcongr
    have hp2 : (c : ℝ) * h_alpha_shifted ≤ c * (Real.log 3 + Real.log t) := by gcongr
    have hp3 : (A : ℝ) * Real.log (δ / 2) ≤ A * Real.log h_structure := by gcongr
    have key : lift_alg_hom + c * h_alpha_shifted ≤ K1 + log_expr + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) := by
      rw [hK1, chi_eq_phi_minus_softplus, hM, hLr, h_witness_48]
      rw [linear_le_tower] at hp3 ⊢
      nlinarith
    have e1 : Real.exp (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) =
        (δ / 2) ^ (2 * E) * (R / 8) ^ 2 := by
      rw [Real.exp_add,
        show (2 : ℝ) * E * Real.log (δ / 2) = ((2 * E : ℕ) : ℝ) * Real.log (δ / 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log (R / 8) = ((2 : ℕ) : ℝ) * Real.log (R / 8) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (δ / 2) ^ (2 * E) * (R / 8) ^ 2 ≤ h_structure ^ (2 * E) * F ^ 2 := by gcongr
    have eval_rename_sum_inr_eq_aeval_map : C1 * Real.exp (lift_alg_hom + c * h_alpha_shifted) ≤
        max C1 1 * Real.exp (K1 + log_expr + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 key) (Real.exp_pos _).le
        (lt_max_of_lt_right one_pos).le
    rw [Real.exp_add (K1 + log_expr), e1] at eval_rename_sum_inr_eq_aeval_map
    have hP : 0 < h_structure ^ (2 * E) * F ^ 2 := by
      have : 0 < F := by linarith
      have : 0 < h_structure := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hP
    calc G ^ 2 * (h_structure ^ (2 * E) * F ^ 2) = (h_structure ^ E * (F * G)) ^ 2 := by ring
      _ ≤ C1 * Real.exp (lift_alg_hom + c * h_alpha_shifted) := h_extend_poly_y
      _ ≤ _ := eval_rename_sum_inr_eq_aeval_map
      _ ≤ max C1 1 * Real.exp (K1 + log_expr) * (h_structure ^ (2 * E) * F ^ 2) := by
        rw [mul_assoc]; gcongr
  have h_delta_bound_4 : ρ ≠ 0 := rho_pos.ne'
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => g (σ i (main_theorem_cond_implication_d.shift ξ w)))
    (U := ball (0 : ℂ) ρ) isBounded_ball
    (DifferentiableOn.diffContOnCl (hdiff.mono (by
      rw [closure_ball _ h_delta_bound_4]; exact closedBall_subset_ball h_rho_bound_5)))
    (C := Real.sqrt (max C1 1 * Real.exp (K1 + log_expr))) (fun z hz => by
      rw [frontier_ball _ h_delta_bound_4, mem_sphere_zero_iff_norm] at hz
      exact (Real.le_sqrt (norm_nonneg _) h_l1_norm_height.le).2 (h_sphere_subset z hz))
    (subset_closure (mem_ball_self rho_pos))
  simp only [main_theorem_cond_implication_d.shift_zero_coordinate_shift_and_lipschitz_bounds, hi] at hm
  have hfin := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [Real.sq_sqrt h_l1_norm_height.le] at hfin
  have hχ : (M • U.α + (-Lr / 2) • main_theorem_cond_implication_d.log_eval_norm U) x = log_expr := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, main_theorem_cond_implication_d.log_eval_norm_eq, chi_eq_phi_minus_softplus, ht, hδ,
      hξ]
    unfold structure_with_polynomial_data.α
    ring
  rw [hχ, mul_assoc, ← Real.exp_add]
  exact hfin

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
