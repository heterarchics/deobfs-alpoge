import Mathlib
import Proofs.analytic_growth_lattice

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

section section_start_17

variable {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
  {S : Set (full_point g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)} {g' : ℕ}

private def fiber_value_set (X : equivariant_projection S Γ g') (φ : upper_triangle_function g' → ℝ) (w : d → ℂ) : Set ℝ :=
  {x | ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = x}

private def fiber_value_supremum (X : equivariant_projection S Γ g') (φ : upper_triangle_function g' → ℝ) (w : d → ℂ) : ℝ :=
  sSup (fiber_value_set X φ w)

omit [Fintype d] [Fintype e] in
private theorem phi_invariant_under_group_action (X : equivariant_projection S Γ g') {φ : upper_triangle_function g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v)
    {γ : multiplicative_submultiplicative g} (hγ : γ ∈ Γ) {p : full_point g d e} (hp : p ∈ S) :
    φ (X.pr (extend_action γ p.2.1)) = φ (X.pr p.2.1) := by
  have h1 : X.pr (extend_action γ p.2.1) = extend_action (X.π ⟨γ, hγ⟩) (X.pr p.2.1) := X.r_equivariance_under_sl2z ⟨γ, hγ⟩ p hp
  rw [h1]
  exact hφ _ _ (X.analytic p hp).2

private theorem fiber_set_locally_finite_image (hS : good_set_conditions h S Γ) (X : equivariant_projection S Γ g') {φ : upper_triangle_function g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v)
    {w_is_grade_zero : d → ℂ} (hw0 : MvPolynomial.eval w_is_grade_zero h ≠ 0) :
    ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → approximation_structure_probabilistic_independence_bounds g e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w_is_grade_zero r) ∧ ∀ w ∈ ball w_is_grade_zero r, (w, σ w) ∈ S) ∧
      ∀ w ∈ ball w_is_grade_zero r, fiber_value_set X φ w = (fun σ => φ (X.pr (σ w).1)) '' 𝓑 := by
  obtain ⟨r, hr, 𝓑, hfin, hB, hcov⟩ := hS.loc w_is_grade_zero hw0
  refine ⟨r, hr, 𝓑, hfin, hB, fun w hw => ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, hq'⟩ := hcov (w, q) hq hw
    refine ⟨σ, hσ, ?_⟩
    have hq'' : q = fiber_action_on_point γ (σ w) := hq'
    rw [hq'']
    exact (phi_invariant_under_group_action X hφ hγ (p := (w, σ w)) ((hB σ hσ).2 w hw)).symm
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ w, (hB σ hσ).2 w hw, rfl⟩

private theorem supremum_attained_in_fiber_set (fiber_nonempty_under_nonvanishing : galois_module_decomposition) (hS : good_set_conditions h S Γ) (kernel_nonzero : S.Nonempty) (X : equivariant_projection S Γ g')
    {φ : upper_triangle_function g' → ℝ} (hφ : ∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) :
    fiber_value_supremum X φ w ∈ fiber_value_set X φ w ∧ ∀ x ∈ fiber_value_set X φ w, x ≤ fiber_value_supremum X φ w := by
  obtain ⟨r, hr, 𝓑, hfin, -, complex_sign_to_zmod2⟩ := fiber_set_locally_finite_image hS X hφ hw
  have fiber_value_set_finite : (fiber_value_set X φ w).Finite := by
    rw [complex_sign_to_zmod2 w (mem_ball_self hr)]
    exact hfin.image _
  obtain ⟨q, hq⟩ := fiber_nonempty_under_nonvanishing g d e h S Γ hS kernel_nonzero w hw
  have fiber_nonempty_x : (fiber_value_set X φ w).Nonempty := ⟨_, q, hq, rfl⟩
  exact ⟨fiber_nonempty_x.csSup_mem fiber_value_set_finite, fun x hx => le_csSup fiber_value_set_finite.bddAbove hx⟩

omit [Fintype d] in
private theorem zero_locus_on_line_finite {w : d → ℂ} (w' : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) :
    ∃ Z : Finset ℂ, ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0 := by
  classical
  have key : ∀ (t : ℂ) (p : MvPolynomial d ℂ),
      (MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i))
        p).eval t = MvPolynomial.eval (w + t • (w' - w)) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp_all
    | mul_X p i hp => simp_all
  obtain ⟨P, h_p_def_2⟩ : ∃ P : Polynomial ℂ, P =
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i)) h :=
    ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    intro hP
    have h0 : P.eval 0 = MvPolynomial.eval w h := by
      rw [h_p_def_2, key, zero_smul, add_zero]
    rw [hP, Polynomial.eval_zero] at h0
    exact hw h0.symm
  refine ⟨P.roots.toFinset, fun t => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, h_p_def_2, key]

private theorem analyticity_of_matrix_family (fiber_nonempty_under_nonvanishing : galois_module_decomposition) (hS : good_set_conditions h S Γ) (kernel_nonzero : S.Nonempty) (X : equivariant_projection S Γ g')
    {φ : upper_triangle_function g' → ℝ} (h_subharmonic : analytic_growth_condition φ) (hφ : ∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v)
    (w w' : d → ℂ) {t0 : ℂ} (height_of_finite_family_nonneg : MvPolynomial.eval (w + t0 • (w' - w)) h ≠ 0) :
    ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
      (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ real_laplacian_complex f t ∧
        f t ≤ fiber_value_supremum X φ (w + t • (w' - w))) ∧
      ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = fiber_value_supremum X φ (w + t • (w' - w)) := by
  set v := w' - w with boolean_component_weight
  obtain ⟨r', hr', 𝓑, hfin, hB, hV⟩ := fiber_set_locally_finite_image hS X hφ height_of_finite_family_nonneg
  have hpos : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hball : ∀ t ∈ ball t0 (r' / (‖v‖ + 1)), w + t • v ∈ ball (w + t0 • v) r' := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [lt_div_iff₀ hpos] at ht
    have : w + t • v - (w + t0 • v) = (t - t0) • v := by rw [sub_smul]; abel
    rw [this, norm_smul]
    nlinarith [norm_nonneg (t - t0), norm_nonneg v]
  refine ⟨r' / (‖v‖ + 1), div_pos hr' hpos,
    (fun σ t => φ (X.pr (σ (w + t • v)).1)) '' 𝓑, hfin.image _, ?_, ?_⟩
  · rintro f ⟨σ, hσ, rfl⟩ t ht
    have image_in_v : (w + t • v, σ (w + t • v)) ∈ S := (hB σ hσ).2 _ (hball t ht)
    have hpr := X.analytic _ image_in_v
    have has_deriv_at_smul_single : AnalyticAt ℂ (fun s : ℂ => w + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have sigma_a_def : AnalyticAt ℂ σ (w + t • v) := (hB σ hσ).1 _ (hball t ht)
    have hτ : AnalyticAt ℂ (fun s : ℂ => X.pr (σ (w + s • v)).1) t :=
      AnalyticAt.comp (g := X.pr) (f := fun s : ℂ => (σ (w + s • v)).1) hpr.1
        (AnalyticAt.comp (g := Prod.fst) (f := fun s : ℂ => σ (w + s • v)) analyticAt_fst
          (AnalyticAt.comp (g := σ) (f := fun s : ℂ => w + s • v) sigma_a_def has_deriv_at_smul_single))
    refine ⟨?_, h_subharmonic.sub _ t hτ hpr.2, ?_⟩
    · exact AnalyticAt.comp (g := φ) (f := fun s : ℂ => X.pr (σ (w + s • v)).1) (h_subharmonic.analytic _ hpr.2)
        (hτ.restrictScalars (𝕜 := ℝ))
    · have hw : MvPolynomial.eval (w + t • v) h ≠ 0 := (hS.mem _ image_in_v).1
      exact (supremum_attained_in_fiber_set fiber_nonempty_under_nonvanishing hS kernel_nonzero X hφ hw).2 _ ⟨_, image_in_v, rfl⟩
  · intro t ht
    have h0 := (supremum_attained_in_fiber_set fiber_nonempty_under_nonvanishing hS kernel_nonzero X hφ height_of_finite_family_nonneg).1
    rw [hV _ (mem_ball_self hr')] at h0
    obtain ⟨h_prime_order, h_sigma_exists_2, -⟩ := h0
    have hw : MvPolynomial.eval (w + t • v) h ≠ 0 :=
      (hS.mem _ ((hB h_prime_order h_sigma_exists_2).2 _ (hball t ht))).1
    have hm := (supremum_attained_in_fiber_set fiber_nonempty_under_nonvanishing hS kernel_nonzero X hφ hw).1
    rw [hV _ (hball t ht)] at hm
    obtain ⟨σ, hσ, h_sigma_9⟩ := hm
    exact ⟨_, ⟨σ, hσ, rfl⟩, h_sigma_9⟩

private theorem fiber_value_log_upper_bound (analytic_section_implies_log_bound_2 : logarithmic_bound_property) (hS : good_set_conditions h S Γ) (X : equivariant_projection S Γ g') {φ : upper_triangle_function g' → ℝ}
    (h_subharmonic : analytic_growth_condition φ) (hφ : ∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v) (F : ℂ → d → ℂ)
    (hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ Real.exp (-(2 * Real.pi)) →
      ∀ x ∈ fiber_value_set X φ (F z), x ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := by
  classical
  set f : ℂ → d → ℂ := fun u => F (cexp (2 * Real.pi * I * u)) with hf_def
  have hnorm : ∀ u : ℂ, ‖cexp (2 * Real.pi * I * u)‖ = Real.exp (-(2 * Real.pi * u.im)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have opaque_X_property_from_group_data : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, 0 < ‖cexp (2 * Real.pi * I * u)‖ ∧ ‖cexp (2 * Real.pi * I * u)‖ < 1 := by
    intro u hu
    have hu' : 0 < u.im := hu
    rw [hnorm]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    have := Real.pi_pos
    nlinarith
  have hopen : IsOpen bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ f bounded_coefficient_condition_bounded_growth_radical := by
    intro u hu
    obtain ⟨h0, h1⟩ := opaque_X_property_from_group_data u hu
    have exp_nilpotent_intertiner : DifferentiableAt ℂ (fun u : ℂ => cexp (2 * Real.pi * I * u)) u :=
      ((differentiableAt_id.const_mul (2 * Real.pi * I)).cexp)
    exact ((hF _ h0 h1).1.comp u exp_nilpotent_intertiner).differentiableWithinAt
  have bound_exists : AnalyticOnNhd ℂ f bounded_coefficient_condition_bounded_growth_radical := hdiff.analyticOnNhd hopen
  have hfne : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (f u) h ≠ 0 := fun u hu =>
    (hF _ (opaque_X_property_from_group_data u hu).1 (opaque_X_property_from_group_data u hu).2).2
  obtain ⟨C, hC⟩ := analytic_section_implies_log_bound_2 g d e h S Γ hS g' X φ h_subharmonic hφ f bound_exists hfne
  refine ⟨|C|, abs_nonneg C, fun z norm_nonneg_z coordinate_satisfies_H x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hx
  have hpi := Real.pi_pos
  have hz : z ≠ 0 := norm_pos_iff.mp norm_nonneg_z
  have nonvanishing_log_representation : Real.log ‖z‖ ≤ -(2 * Real.pi) := (Real.log_le_iff_le_exp norm_nonneg_z).mpr coordinate_satisfies_H
  set u : ℂ := ⟨Complex.arg z / (2 * Real.pi), -Real.log ‖z‖ / (2 * Real.pi)⟩ with hu
  have h_u_fourth_bound : cexp (2 * Real.pi * I * u) = z := by
    have : 2 * Real.pi * I * u = Complex.log z := by
      apply Complex.ext
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_re]
        field_simp
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_im]
        field_simp
    rw [this, Complex.exp_log hz]
  have hfu : f u = F z := by simp only [hf_def, h_u_fourth_bound]
  have hasFDeriv_re_of_hasDerivAt : |u.re| ≤ 1 := by
    have ha := Complex.abs_arg_le_pi z
    simp only [hu]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    linarith
  have hasFDeriv_im_of_hasDerivAt : 1 ≤ u.im := by
    simp only [hu]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := hC u hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt q (by rw [hfu]; exact hq)
  have hl : 0 ≤ Real.log u.im := Real.log_nonneg hasFDeriv_im_of_hasDerivAt
  have hui : u.im = -Real.log ‖z‖ / (2 * Real.pi) := rfl
  rw [hui] at hb hl
  calc φ (X.pr q.1) ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := hb
    _ ≤ |C| + |C| * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) :=
      add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hl)

private theorem log_growth_dominated_by_linear (C k : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L in atTop, M ≤ L ∧ C + C * Real.log ((L + k) / (2 * Real.pi)) ≤ ε * L := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc : 0 < ε / (2 * (|C| + 1)) := by positivity
  have nonvanishing_log_representation := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [nonvanishing_log_representation, eventually_ge_atTop M, eventually_ge_atTop (2 * |C| / ε),
    eventually_ge_atTop (|k| / (2 * Real.pi - 1)), eventually_ge_atTop (2 * Real.pi + |k|)]
    with L hL hM hC from_membership transfer_prop_a
  refine ⟨hM, ?_⟩
  have hk := le_abs_self k
  have hk' := neg_abs_le k
  have h_pow_pos_6 : 0 < L := by linarith [abs_nonneg k]
  have hy1 : 1 ≤ (L + k) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h_one_le_k : |k| ≤ L * (2 * Real.pi - 1) := (div_le_iff₀ (by linarith)).mp from_membership
  have hyL : (L + k) / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h_last_bound_4 : 0 ≤ Real.log ((L + k) / (2 * Real.pi)) := Real.log_nonneg hy1
  have h_lift_mem_span : Real.log ((L + k) / (2 * Real.pi)) ≤ Real.log L := Real.log_le_log (by linarith) hyL
  have hL' : Real.log L ≤ ε / (2 * (|C| + 1)) * L := by
    have := le_abs_self (Real.log L)
    simp only [Real.norm_eq_abs, id, abs_of_pos h_pow_pos_6] at hL
    linarith
  have hC' : 2 * |C| ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hC; linarith
  have fraction_surj : |C| * (ε / (2 * (|C| + 1)) * L) ≤ ε * L / 2 := by
    have h1 : |C| / (|C| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : |C| * (ε / (2 * (|C| + 1)) * L) = |C| / (|C| + 1) * (ε * L / 2) := by
      field_simp
    rw [h2]; exact mul_le_of_le_one_left (by positivity) h1
  calc C + C * Real.log ((L + k) / (2 * Real.pi))
      ≤ |C| + |C| * Real.log ((L + k) / (2 * Real.pi)) :=
        add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) h_last_bound_4)
    _ ≤ |C| + |C| * (ε / (2 * (|C| + 1)) * L) := by
        gcongr; exact h_lift_mem_span.trans hL'
    _ ≤ ε * L := by linarith

private theorem sup_near_singular_point_log_bound (fiber_nonempty_under_nonvanishing : galois_module_decomposition) (analytic_section_implies_log_bound_2 : logarithmic_bound_property) (hS : good_set_conditions h S Γ) (kernel_nonzero : S.Nonempty)
    (X : equivariant_projection S Γ g') {φ : upper_triangle_function g' → ℝ} (h_subharmonic : analytic_growth_condition φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {a : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] a, fiber_value_supremum X φ (w + t • (w' - w)) ≤ ε * -Real.log ‖t - a‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Z.erase a).finite_toSet.isClosed.isOpen_compl a (by simp)
  have hoff : ∀ t : ℂ, t ≠ a → dist t a < r →
      MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t hypotheses_imply_all_satisfying hdist h0
    have := hball (mem_ball.mpr hdist)
    exact this (by simpa [Finset.mem_erase, hypotheses_imply_all_satisfying] using (one_point_weighted_sum_probabilistic_independence_bounds t).2 h0)
  set F : ℂ → d → ℂ := fun z => w + (a + (r : ℂ) * z) • (w' - w) with h_theta_zero_linear
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z norm_nonneg_z coordinate_satisfies_H
    refine ⟨by fun_prop, hoff _ ?_ ?_⟩
    · intro he
      have : (r : ℂ) * z = 0 := by linear_combination he
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hr.ne' (by exact_mod_cast h1)
      · exact norm_nonneg_z.ne' (by simp [h1])
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
  obtain ⟨C, -, hC⟩ := fiber_value_log_upper_bound analytic_section_implies_log_bound_2 hS X h_subharmonic hφ F hF
  have hlim : Tendsto (fun t : ℂ => -Real.log ‖t - a‖) (𝓝[≠] a) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a))
  filter_upwards [hlim.eventually (log_growth_dominated_by_linear C (Real.log r) hε (2 * Real.pi - Real.log r)),
    self_mem_nhdsWithin] with t ⟨hM, hbound⟩ hypotheses_imply_all_satisfying
  have h_selector_2 : t - a ≠ 0 := sub_ne_zero.mpr hypotheses_imply_all_satisfying
  have hn : 0 < ‖t - a‖ := norm_pos_iff.mpr h_selector_2
  set z : ℂ := (t - a) / (r : ℂ) with z_def
  have h_r_ne_zero : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h_normalized_ratio : F z = w + t • (w' - w) := by
    simp only [h_theta_zero_linear, z_def]; congr 2; field_simp; ring
  have h_z_eq_neg_sum : ‖z‖ = ‖t - a‖ / r := by
    rw [z_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have norm_nonneg_z : 0 < ‖z‖ := by rw [h_z_eq_neg_sum]; positivity
  have h_l_zero : -Real.log ‖z‖ = -Real.log ‖t - a‖ + Real.log r := by
    rw [h_z_eq_neg_sum, Real.log_div hn.ne' hr.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp norm_nonneg_z]; linarith
  have coordinate_satisfies_H : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have w_ne_zero := (hF z norm_nonneg_z coordinate_satisfies_H).2
  rw [h_normalized_ratio] at w_ne_zero
  have hmem := (supremum_attained_in_fiber_set fiber_nonempty_under_nonvanishing hS kernel_nonzero X hφ w_ne_zero).1
  rw [← h_normalized_ratio] at hmem
  have := hC z norm_nonneg_z hzs _ hmem
  rw [h_normalized_ratio, h_l_zero] at this
  linarith

private theorem sup_at_infinity_log_bound (fiber_nonempty_under_nonvanishing : galois_module_decomposition) (analytic_section_implies_log_bound_2 : logarithmic_bound_property) (hS : good_set_conditions h S Γ) (kernel_nonzero : S.Nonempty)
    (X : equivariant_projection S Γ g') {φ : upper_triangle_function g' → ℝ} (h_subharmonic : analytic_growth_condition φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Bornology.cobounded ℂ, fiber_value_supremum X φ (w + t • (w' - w)) ≤ ε * Real.log ‖t‖ := by
  obtain ⟨R, hR, eval_eq_one⟩ := (Z.finite_toSet.isBounded).exists_pos_norm_lt
  have hoff : ∀ t : ℂ, R < ‖t‖ → MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t ht h0
    exact absurd (eval_eq_one t ((one_point_weighted_sum_probabilistic_independence_bounds t).2 h0)) (not_lt.mpr ht.le)
  set F : ℂ → d → ℂ := fun z => w + ((R : ℂ) / z) • (w' - w) with h_theta_zero_linear
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z norm_nonneg_z coordinate_satisfies_H
    have hz : z ≠ 0 := norm_pos_iff.mp norm_nonneg_z
    refine ⟨?_, hoff _ ?_⟩
    · exact (((differentiableAt_const _).div differentiableAt_id hz).smul_const _).const_add _
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, lt_div_iff₀ norm_nonneg_z]
      nlinarith
  obtain ⟨C, -, hC⟩ := fiber_value_log_upper_bound analytic_section_implies_log_bound_2 hS X h_subharmonic hφ F hF
  have hlim : Tendsto (fun t : ℂ => Real.log ‖t‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  filter_upwards [hlim.eventually (log_growth_dominated_by_linear C (-Real.log R) hε (2 * Real.pi + Real.log R)),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with t ⟨hM, hbound⟩ main_hypothesis_bundle_instance
  have hn : 0 < ‖t‖ := by linarith
  have height_of_finite_family_nonneg : t ≠ 0 := norm_pos_iff.mp hn
  set z : ℂ := (R : ℂ) / t with z_def
  have main_result_ref_2 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h_normalized_ratio : F z = w + t • (w' - w) := by
    simp only [h_theta_zero_linear, z_def]; congr 2; field_simp
  have h_z_eq_neg_sum : ‖z‖ = R / ‖t‖ := by
    rw [z_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have norm_nonneg_z : 0 < ‖z‖ := by rw [h_z_eq_neg_sum]; positivity
  have h_l_zero : -Real.log ‖z‖ = Real.log ‖t‖ + -Real.log R := by
    rw [h_z_eq_neg_sum, Real.log_div hR.ne' hn.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp norm_nonneg_z]; linarith
  have coordinate_satisfies_H : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have w_ne_zero := (hF z norm_nonneg_z coordinate_satisfies_H).2
  rw [h_normalized_ratio] at w_ne_zero
  have hmem := (supremum_attained_in_fiber_set fiber_nonempty_under_nonvanishing hS kernel_nonzero X hφ w_ne_zero).1
  rw [← h_normalized_ratio] at hmem
  have := hC z norm_nonneg_z hzs _ hmem
  rw [h_normalized_ratio, h_l_zero] at this
  linarith

private theorem sup_constant_on_nonvanishing_line (fiber_nonempty_under_nonvanishing : galois_module_decomposition) (matrix_left_inverse : subharmonic_constancy) (analytic_section_implies_log_bound_2 : logarithmic_bound_property) (hS : good_set_conditions h S Γ)
    (kernel_nonzero : S.Nonempty) (X : equivariant_projection S Γ g') {φ : upper_triangle_function g' → ℝ} (h_subharmonic : analytic_growth_condition φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ transcendence_flatness_framework g', φ (extend_action (X.π γ) v) = φ v) {w w' : d → ℂ}
    (hw : MvPolynomial.eval w h ≠ 0) (hw' : MvPolynomial.eval w' h ≠ 0) :
    fiber_value_supremum X φ w = fiber_value_supremum X φ w' := by
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := zero_locus_on_line_finite w' hw
  have key := matrix_left_inverse Z (fun t => fiber_value_supremum X φ (w + t • (w' - w)))
    (fun t0 height_of_finite_family_nonneg => analyticity_of_matrix_family fiber_nonempty_under_nonvanishing hS kernel_nonzero X h_subharmonic hφ w w' (mt (one_point_weighted_sum_probabilistic_independence_bounds t0).2 height_of_finite_family_nonneg))
    (fun _ _ _ hε => sup_near_singular_point_log_bound fiber_nonempty_under_nonvanishing analytic_section_implies_log_bound_2 hS kernel_nonzero X h_subharmonic hφ w w' Z one_point_weighted_sum_probabilistic_independence_bounds hε)
    (fun ε hε => sup_at_infinity_log_bound fiber_nonempty_under_nonvanishing analytic_section_implies_log_bound_2 hS kernel_nonzero X h_subharmonic hφ w w' Z one_point_weighted_sum_probabilistic_independence_bounds hε)
    0 (fun h0 => hw (by simpa using (one_point_weighted_sum_probabilistic_independence_bounds 0).1 h0)) 1 (fun h1 => hw' (by simpa using (one_point_weighted_sum_probabilistic_independence_bounds 1).1 h1))
  simpa using key

end section_start_17

theorem main_implication_chain_one_symmetric_matrix_foundation_2 : main_implication_chain_one_symmetric_matrix_foundation_3 := by
  intro fiber_nonempty_under_nonvanishing matrix_left_inverse analytic_section_implies_log_bound_2 g d e _ _ h S Γ hS kernel_nonzero g' X φ h_subharmonic hφ
  by_cases hex : ∃ w_is_grade_zero, MvPolynomial.eval w_is_grade_zero h ≠ 0
  · obtain ⟨w_is_grade_zero, hw0⟩ := hex
    refine ⟨fiber_value_supremum X φ w_is_grade_zero, fun w hw => ?_⟩
    obtain ⟨⟨q, hq, hqv⟩, -⟩ := supremum_attained_in_fiber_set fiber_nonempty_under_nonvanishing hS kernel_nonzero X hφ hw
    exact ⟨q, hq, hqv.trans (sup_constant_on_nonvanishing_line fiber_nonempty_under_nonvanishing matrix_left_inverse analytic_section_implies_log_bound_2 hS kernel_nonzero X h_subharmonic hφ hw hw0)⟩
  · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hex⟩

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
