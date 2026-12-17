import Mathlib
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

open Filter Topology Metric Set

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.e_two_arg_function
variable {B F : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem F_maps_I_to_I {h : B → F} {x : B} {r ε : ℝ} (poly_f : 0 < r) (b : ∀ y ∈ ball x r, ‖h y‖ ≤ ε) :
    MapsTo h (ball x r) (closedBall (h x) (2 * ε)) := fun y m => by
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (b y m) (b x (mem_ball_self poly_f)))

variable [CompleteSpace F]

theorem differentiable_at_limit {g : ℕ → B → F} {D : B → F} {x : B} {r : ℝ} (poly_f : 0 < r) (d : ∀ n, DifferentiableOn ℂ (g n) (ball x (r + r)))
    (u : TendstoUniformlyOn g D atTop (ball x (r + r))) : DifferentiableAt ℂ D x := by
  have sub : ∀ y ∈ ball x r, ball y r ⊆ ball x (r + r) := fun y m => ball_subset_ball' (add_le_add le_rfl (mem_ball.1 m).le)
  have fourier_transform_sum_a_identity : ∀ n, ∀ y ∈ ball x r, DifferentiableAt ℂ (g n) y := fun n y m =>
    (d n).differentiableAt (isOpen_ball.mem_nhds (sub y m (mem_ball_self poly_f)))
  have c : UniformCauchySeqOn (fun n => fderiv ℂ (g n)) atTop (ball x r) := Metric.uniformCauchySeqOn_iff.2 fun ε e0 => by
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 u.uniformCauchySeqOn (ε * r / 3) (by positivity)
    refine ⟨N, fun m hm n hn y hy => ?_⟩
    rw [dist_eq_norm, ← fderiv_sub (fourier_transform_sum_a_identity m y hy) (fourier_transform_sum_a_identity n y hy)]
    refine (Complex.norm_fderiv_le_div_of_mapsTo_ball (((d m).sub (d n)).mono (sub y hy)) (F_maps_I_to_I (ε := ε * r / 3) poly_f fun z hz => ?_)
      poly_f).trans_lt ?_
    · exact ((dist_eq_norm _ _).symm.trans_lt (hN m hm n hn z (sub y hy hz))).le
    · rw [div_lt_iff₀ poly_f]
      linarith [mul_pos e0 poly_f]
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (c.tendstoUniformlyOn_of_tendsto
    (f := fun y => limUnder atTop fun i => fderiv ℂ (g i) y) fun y m => (c.cauchySeq m).tendsto_limUnder)
    (fun n y m => (fourier_transform_sum_a_identity n y m).hasFDerivAt) (fun y m => u.tendsto_at (sub y m (mem_ball_self poly_f))) (mem_ball_self poly_f)).differentiableAt

theorem finset_inr_embedding {h : ℂ → F} {R M : ℝ} (cross_ratio_field : 0 < R) (d : DifferentiableOn ℂ h (ball 0 R)) (b : ∀ z ∈ ball (0 : ℂ) R, ‖h z‖ ≤ M)
    {t : ℂ} (m : t ∈ ball (0 : ℂ) R) (t0 : t ≠ 0) : dist (t⁻¹ • (h t - h 0)) (deriv h 0) ≤ 2 * (2 * M / R) / R * ‖t‖ := by
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((Complex.differentiableOn_dslope (ball_mem_nhds 0 cross_ratio_field)).2 d)
    (F_maps_I_to_I cross_ratio_field fun z hz => Complex.norm_dslope_le_div_of_mapsTo_ball d (F_maps_I_to_I cross_ratio_field b) hz) m
  rwa [dslope_same, dslope_of_ne _ t0, slope_def_module, sub_zero, dist_zero_right] at this

theorem one_point_from_gamma {f : B → F} {O : Set B} (o : IsOpen O) (d : DifferentiableOn ℂ f O) (v : B) :
    DifferentiableOn ℂ (fun x => fderiv ℂ f x v) O := fun x hx => by
  have fourier_transform_sum_a_identity : ∀ y ∈ O, DifferentiableAt ℂ f y := fun y m => d.differentiableAt (o.mem_nhds m)
  obtain ⟨ρ, product_triple_homomorphism, hρ⟩ := Metric.eventually_nhds_iff_ball.1 ((o.eventually_mem hx).and
    ((fourier_transform_sum_a_identity x hx).continuousAt.norm.eventually (eventually_le_nhds (lt_add_one _))))
  obtain ⟨r, rfl⟩ : ∃ r, ρ = r + r + r := ⟨ρ / 3, by ring⟩
  have poly_f : 0 < r := by linarith
  obtain ⟨R, cross_ratio_field, hR⟩ : ∃ R > (0 : ℝ), R * ‖v‖ ≤ r := ⟨r / (‖v‖ + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]⟩
  have m : ∀ y ∈ ball x (r + r), ∀ z ∈ ball (0 : ℂ) R, y + z • v ∈ ball x (r + r + r) := fun y hy z hz => by
    rw [mem_ball_iff_norm] at hy ⊢
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hy ?_)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hz).le (norm_nonneg v)).trans hR
  have m0 : ∀ y ∈ ball x (r + r), y ∈ O := fun y hy => (hρ y (ball_subset_ball (by linarith) hy)).1
  obtain ⟨t, -, tm, drop_prefix_x⟩ := exists_seq_strictAnti_tendsto' cross_ratio_field
  have matrix_power : ∀ n, ‖(t n : ℂ)‖ = t n := fun n => (Complex.norm_real _).trans (abs_of_pos (tm n).1)
  have tb : ∀ n, (t n : ℂ) ∈ ball (0 : ℂ) R := fun n => mem_ball_zero_iff.2 ((matrix_power n).trans_lt (tm n).2)
  refine (differentiable_at_limit (g := fun n y => (t n : ℂ)⁻¹ • (f (y + (t n : ℂ) • v) - f y)) poly_f (fun n y hy => ?_)
    (Metric.tendstoUniformlyOn_iff.2 fun ε e0 => ?_)).differentiableWithinAt
  · exact ((((fourier_transform_sum_a_identity _ (hρ _ (m y hy _ (tb n))).1).comp y (differentiableAt_id.add_const _)).sub (fourier_transform_sum_a_identity y (m0 y hy))).const_smul
      ((t n : ℂ)⁻¹)).differentiableWithinAt
  · have l := drop_prefix_x.const_mul (2 * (2 * (‖f x‖ + 1) / R) / R)
    rw [mul_zero] at l
    filter_upwards [l.eventually (eventually_lt_nhds e0)] with n hn y hy
    have li : ∀ z : ℂ, HasDerivAt (fun z : ℂ => y + z • v) v z := fun z => by
      simpa using ((hasDerivAt_id z).smul_const v).const_add y
    have := finset_inr_embedding (h := fun z => f (y + z • v)) cross_ratio_field (fun z hz => ((fourier_transform_sum_a_identity _ (hρ _ (m y hy z hz)).1).comp z
      (li z).differentiableAt).differentiableWithinAt) (fun z hz => (hρ _ (m y hy z hz)).2) (tb n)
      (Complex.ofReal_ne_zero.2 (tm n).1.ne')
    have e : deriv (fun z : ℂ => f (y + z • v)) 0 = fderiv ℂ f y v :=
      ((fourier_transform_sum_a_identity y (m0 y hy)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (li 0) (by simp)).deriv
    rw [e, zero_smul, add_zero, matrix_power, dist_comm] at this
    exact this.trans_lt hn

theorem analytic_on_nhd_of_slice_diff [FiniteDimensional ℂ B] {O : Set B} (o : IsOpen O) (n : ℕ) :
    ∀ f : B → F, DifferentiableOn ℂ f O → ContDiffOn ℂ n f O := by
  induction n with
  | zero => exact fun f d => contDiffOn_zero.2 d.continuousOn
  | succ n ih =>
    intro f d
    rw [Nat.cast_succ]
    exact contDiffOn_succ_of_fderiv_apply d (fun e => absurd e (by simp)) fun v =>
      (ih _ (one_point_from_gamma o d v)).congr fun x m => by rw [fderivWithin_of_isOpen o m]

end ideal_saturation_main_theorems.spectral_sl2_analytic.e_two_arg_function
