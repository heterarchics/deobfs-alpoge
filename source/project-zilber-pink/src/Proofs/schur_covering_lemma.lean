import Mathlib
import Proofs.integrality_nullspace_patching

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.W

open Metric Complex


theorem schur_covering_lemma (H : ℂ → ℂ) (t A : ℝ) (ht : 0 < t) (hA : 0 < A)
    (hd : DifferentiableOn ℂ H (ball 0 t)) (h0 : H 0 = 0) (hA' : ‖deriv H 0‖ = A)
    (hb : ∀ u ∈ ball (0:ℂ) t, ‖H u‖ ≤ 2 * A * t) :
    ball (0:ℂ) (A * t / 40) ⊆ H '' ball 0 t := by
  obtain ⟨a, ha⟩ : ∃ a, a = deriv H 0 := ⟨_, rfl⟩
  have obtain_destructured : HasDerivAt H a 0 := ha ▸ (hd.differentiableAt (ball_mem_nhds 0 ht)).hasDerivAt
  obtain ⟨K, hK⟩ : ∃ K : ℂ → ℂ, K = fun u => H u - a * u := ⟨_, rfl⟩
  have h_compact_covering : DifferentiableOn ℂ K (ball 0 t) := hK ▸ hd.sub (by fun_prop)
  have hK0 : K 0 = 0 := by simp [hK, h0]
  have deriv_at_zero : deriv K 0 = 0 := by
    have : HasDerivAt K (a - a * 1) 0 := hK ▸ obtain_destructured.sub ((hasDerivAt_id (0:ℂ)).const_mul a)
    rw [this.deriv]; ring
  have log_approx_bound_2 : ∀ u ∈ ball (0:ℂ) t, ‖K u‖ ≤ 3 * A * t := by
    intro u hu
    have hu' : ‖u‖ < t := mem_ball_zero_iff.mp hu
    have h1 : ‖a * u‖ ≤ A * t := by
      rw [norm_mul, ha, hA']; exact mul_le_mul_of_nonneg_left hu'.le hA.le
    have h2 : ‖K u‖ ≤ ‖H u‖ + ‖a * u‖ := by rw [hK]; exact norm_sub_le _ _
    linarith [hb u hu]
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = dslope K 0 := ⟨_, rfl⟩
  have h_log_height_bound_11 : DifferentiableOn ℂ G (ball 0 t) :=
    hG ▸ (Complex.differentiableOn_dslope (ball_mem_nhds 0 ht)).mpr h_compact_covering
  have h_min_spec : G 0 = 0 := by rw [hG, dslope_same, deriv_at_zero]
  have approx_comap_prop : ∀ u ∈ ball (0:ℂ) t, ‖G u‖ ≤ 3 * A := by
    intro u hu
    have := Complex.norm_dslope_le_div_of_mapsTo_ball h_compact_covering (R₂ := 3 * A * t) (fun v boolean_component_weight => by
      rw [mem_closedBall, hK0, dist_zero_right]; exact log_approx_bound_2 v boolean_component_weight) hu
    rw [hG]; calc _ ≤ 3 * A * t / t := this
      _ = 3 * A := by field_simp
  have term_vzvylp : ∀ u ∈ ball (0:ℂ) t, ‖dslope G 0 u‖ ≤ 3 * A / t := fun u hu =>
    Complex.norm_dslope_le_div_of_mapsTo_ball h_log_height_bound_11 (fun v boolean_component_weight => by
      rw [mem_closedBall, h_min_spec, dist_zero_right]; exact approx_comap_prop v boolean_component_weight) hu
  have hKu : ∀ u ∈ ball (0:ℂ) t, ‖K u‖ ≤ ‖u‖ ^ 2 * (3 * A / t) := by
    intro u hu
    have e1 := sub_smul_dslope K 0 u
    have e2 := sub_smul_dslope G 0 u
    rw [hK0, sub_zero, sub_zero, smul_eq_mul, ← hG] at e1
    rw [h_min_spec, sub_zero, sub_zero, smul_eq_mul] at e2
    rw [← e1, ← e2, norm_mul, norm_mul, pow_two, mul_assoc]
    gcongr
    exact term_vzvylp u hu
  have h_sphere_subset : ∀ u ∈ sphere (0:ℂ) (t / 10), A * t / 20 ≤ ‖H u - H 0‖ := by
    intro u hu
    have h_product_bound_7 : ‖u‖ = t / 10 := by simpa using hu
    have select_local_pick_structure : u ∈ ball (0:ℂ) t := mem_ball_zero_iff.mpr (by rw [h_product_bound_7]; linarith)
    have hk := hKu u select_local_pick_structure
    rw [h_product_bound_7] at hk
    have hsplit : H u - H 0 = a * u + K u := by rw [hK, h0]; ring
    have hau : ‖a * u‖ = A * (t / 10) := by rw [norm_mul, ha, hA', h_product_bound_7]
    have distance_triangle_ineq : ‖a * u‖ ≤ ‖a * u + K u‖ + ‖K u‖ := by
      calc ‖a * u‖ = ‖(a * u + K u) - K u‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have hk' : (t / 10) ^ 2 * (3 * A / t) = 3 * A * t / 100 := by field_simp; ring
    rw [hsplit]
    nlinarith
  have hdc : DiffContOnCl ℂ H (ball (0:ℂ) (t / 10)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hd.mono (closedBall_subset_ball (by linarith))
  have ha0 : a ≠ 0 := by intro h; rw [← ha, h, norm_zero] at hA'; linarith
  have delta_neighborhood : ∃ᶠ z in nhds (0:ℂ), H z ≠ H 0 :=
    ((obtain_destructured.eventually_ne ha0).frequently).filter_mono nhdsWithin_le_nhds
  have hball := hdc.ball_subset_image_closedBall (by positivity) h_sphere_subset delta_neighborhood
  rw [h0, show A * t / 20 / 2 = A * t / 40 by ring] at hball
  exact hball.trans (Set.image_mono (closedBall_subset_ball (by linarith)))

theorem deriv_nonvanishing_local_bound (h : ℂ → ℂ) (r : ℝ) (hr : 0 < r) (hd : DifferentiableOn ℂ h (ball 0 r))
    (h0 : deriv h 0 ≠ 0) : ∃ z₁ : ℂ, ∃ t : ℝ, 0 < t ∧ ball z₁ t ⊆ ball 0 r ∧
      r / 2 * ‖deriv h 0‖ ≤ 2 * t * ‖deriv h z₁‖ ∧ ∀ z ∈ ball z₁ t, ‖deriv h z‖ ≤ 2 * ‖deriv h z₁‖ := by
  have hcont : ContinuousOn (deriv h) (ball 0 r) := (hd.deriv isOpen_ball).continuousOn
  have hsub : closedBall (0:ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have hφ : ContinuousOn (fun z : ℂ => (r / 2 - ‖z‖) * ‖deriv h z‖) (closedBall 0 (r / 2)) :=
    (continuousOn_const.sub continuous_norm.continuousOn).mul (hcont.mono hsub).norm
  have zero_in_ball : (0:ℂ) ∈ closedBall (0:ℂ) (r / 2) := mem_closedBall_self (by linarith)
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall (0:ℂ) (r / 2)).exists_isMaxOn ⟨0, zero_in_ball⟩ hφ
  have hle : (r / 2 - ‖(0:ℂ)‖) * ‖deriv h 0‖ ≤ (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ := hmax zero_in_ball
  rw [norm_zero, sub_zero] at hle
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr h0)
  have h_norm_lt : ‖z₁‖ < r / 2 := by
    by_contra hc; push_neg at hc
    have : (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
    linarith
  have hnorm : ∀ z ∈ ball z₁ ((r / 2 - ‖z₁‖) / 2), ‖z‖ < ‖z₁‖ + (r / 2 - ‖z₁‖) / 2 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖z₁ + (z - z₁)‖ := by ring_nf
      _ ≤ ‖z₁‖ + ‖z - z₁‖ := norm_add_le _ _
      _ < _ := by linarith
  refine ⟨z₁, (r / 2 - ‖z₁‖) / 2, by linarith, fun z hz => ?_, by linarith, fun z hz => ?_⟩
  · have := hnorm z hz
    exact mem_ball_zero_iff.mpr (by linarith)
  · have h_z_eq_neg_sum := hnorm z hz
    have obtain_decomp : z ∈ closedBall (0:ℂ) (r / 2) := mem_closedBall_zero_iff.mpr (by linarith)
    have hm : (r / 2 - ‖z‖) * ‖deriv h z‖ ≤ (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ := hmax obtain_decomp
    have ht' : 0 < (r / 2 - ‖z₁‖) / 2 := by linarith
    have h3 : (r / 2 - ‖z₁‖) / 2 * ‖deriv h z‖ ≤ (r / 2 - ‖z‖) * ‖deriv h z‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    nlinarith

theorem fiber_card_bound_image_radius (g h : ℂ → ℂ) (r ρ : ℝ) (n : ℕ) (w₀ : ℂ)
    (hg : ∀ z ∈ ball (0:ℂ) r, g z = g 0 * exp (h z))
    (last_component_5 : ∀ v, {s ∈ ball (0 : ℂ) r | g s = v}.encard ≤ n)
    (h_zero_locus_prop : ball w₀ ρ ⊆ h '' ball 0 r) : ρ ≤ 2 * Real.pi * n := by
  by_contra hc; push_neg at hc
  have existence_special_eigenvector : ∀ k : Fin (n + 1), ∃ s ∈ ball (0:ℂ) r, h s = w₀ + 2 * Real.pi * I * ((k : ℕ) : ℂ) := by
    intro k
    apply h_zero_locus_prop
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hn : ‖(2 * Real.pi * I * ((k : ℕ) : ℂ) : ℂ)‖ = 2 * Real.pi * (k : ℕ) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    rw [hn]
    have hk : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.2
    have := Real.pi_pos
    nlinarith
  choose s hs h_total_degree using existence_special_eigenvector
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hinj : Function.Injective s := by
    intro k l exists_compatible_beta
    have e := congrArg h exists_compatible_beta
    rw [h_total_degree, h_total_degree] at e
    have e' : ((k : ℕ) : ℂ) = ((l : ℕ) : ℂ) := mul_left_cancel₀ h2 (add_left_cancel e)
    exact Fin.ext (by exact_mod_cast e')
  have hsub : ((Finset.univ.image s : Finset ℂ) : Set ℂ) ⊆ {z ∈ ball (0:ℂ) r | g z = g 0 * exp w₀} := by
    intro z hz
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
    obtain ⟨k, rfl⟩ := hz
    refine ⟨hs k, ?_⟩
    rw [hg _ (hs k), h_total_degree, Complex.exp_add,
      show (2 * Real.pi * I * ((k : ℕ) : ℂ)) = ((k : ℕ) : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have := (Set.encard_le_encard hsub).trans (last_component_5 (g 0 * exp w₀))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at this
  norm_cast at this
  omega

theorem nonvanishing_log_derivative_exists (g : ℂ → ℂ) (r : ℝ) (hg : DifferentiableOn ℂ g (ball 0 r))
    (kernel_nonzero : ∀ s ∈ ball (0:ℂ) r, g s ≠ 0) : ∃ h : ℂ → ℂ,
      (∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv g z / g z) z) ∧ ∀ z ∈ ball (0:ℂ) r, g z = g 0 * exp (h z) := by
  have hf : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball 0 r) :=
    (hg.deriv isOpen_ball).div hg kernel_nonzero
  obtain ⟨h₁, hh₁⟩ := hf.isExactOn_ball
  refine ⟨fun z => h₁ z - h₁ 0, fun z hz => (hh₁ z hz).sub_const _, ?_⟩
  have hq : ∀ z ∈ ball (0:ℂ) r, HasDerivAt (fun z => g z * exp (-h₁ z)) 0 z := by
    intro z hz
    have h_cond : HasDerivAt g (deriv g z) z := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have he := ((hh₁ z hz).neg).cexp
    convert h_cond.mul he using 1
    field_simp [kernel_nonzero z hz]; ring
  have hconst : ∀ z ∈ ball (0:ℂ) r, g z * exp (-h₁ z) = g 0 * exp (-h₁ 0) := by
    intro z hz
    have h0 : (0:ℂ) ∈ ball (0:ℂ) r := by
      have := mem_ball_zero_iff.mp hz; exact mem_ball_self (lt_of_le_of_lt (norm_nonneg _) this)
    have := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun x hx => (hq x hx).differentiableAt) (fun x hx => by rw [(hq x hx).deriv, norm_zero]) h0 hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  intro z hz
  have e := hconst z hz
  calc g z = g z * exp (-h₁ z) * exp (h₁ z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = g 0 * exp (-h₁ 0) * exp (h₁ z) := by rw [e]
    _ = g 0 * exp (h₁ z - h₁ 0) := by rw [mul_assoc, ← Complex.exp_add]; ring_nf

theorem derivative_ratio_bound_patching_and_fixed_points_2 : derivative_ratio_bound_patching_and_fixed_points_3 := by
  refine ⟨1280, fun g r n hr hg kernel_nonzero last_component_5 => ?_⟩
  obtain ⟨h, hh, hgh⟩ := nonvanishing_log_derivative_exists g r hg kernel_nonzero
  have h_val_nonneg : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := deriv_nonvanishing_local_bound h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have h_num_ne_zero : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have coordinate_satisfies_H : z₁ ∈ ball z₁ t := mem_ball_self ht
  have opaque_X_property_from_group_data : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have h_diff_on_ball_4 : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((h_val_nonneg _ (hsub (opaque_X_property_from_group_data u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := schur_covering_lemma (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht h_num_ne_zero
    (fun u hu => (h_diff_on_ball_4 u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(h_diff_on_ball_4 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have alg_hom_result := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) homogeneous_poly_eval_bound_galois_valuation_analytic_structure coordinate_satisfies_H (opaque_X_property_from_group_data u hu)
      rw [add_sub_cancel_left] at alg_hom_result
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := alg_hom_result
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have h_zero_locus_prop : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have h_u_prime_prop : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (opaque_X_property_from_group_data u hu), by linear_combination h_u_prime_prop⟩
  have hc := fiber_card_bound_image_radius g h r _ n (h z₁) hgh last_component_5 h_zero_locus_prop
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end almost_complex_lattice_automorphic.W
