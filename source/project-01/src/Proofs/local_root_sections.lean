import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework_2.main_multivariable_approximation.local_root_sections
open bounded_height_framework_2.main_multivariable_approximation
variable {n : ℕ} (Z : abelian_variety_data n) {Ω : Set (complex_vector_main_multivariable_approximation (n + 1))} {root : complex_vector_main_multivariable_approximation (n + 1) → ℂ}

private theorem fin_tail_continuous_local_root_sections : Continuous fun q : complex_vector_main_multivariable_approximation (n + 1) => Fin.tail q :=
  continuous_pi fun i => continuous_apply i.succ

theorem root_local_agreement (hS : symbolic_dynamics_data) (sym_implies : IsOpen Ω) (bounded_integral_power_and_root : DifferentiableOn ℂ root Ω)
    (h_cone_admissibility : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.matrix_factorization_consequence) {U : Set (complex_vector_main_multivariable_approximation n)} {t : complex_vector_main_multivariable_approximation n → ℂ} (ht : Z.valid_local_branch U t)
    {q : complex_vector_main_multivariable_approximation (n + 1)} (hq : q ∈ Ω) (tail_in_u : Fin.tail q ∈ U) (hqt : root q = t (Fin.tail q)) :
    ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') := by
  have hp : (Fin.tail q, root q) ∈ Z.matrix_factorization_consequence := h_cone_admissibility q hq
  have h2 := (hS n 0 0 Z Fin.elim0).2.1 _ hp U t ht tail_in_u hqt.symm
  have hcont : ContinuousAt (fun q' : complex_vector_main_multivariable_approximation (n + 1) => (Fin.tail q', root q')) q :=
    fin_tail_continuous_local_root_sections.continuousAt.prodMk (bounded_integral_power_and_root.continuousOn.continuousAt (sym_implies.mem_nhds hq))
  have hT : Tendsto (fun q' : complex_vector_main_multivariable_approximation (n + 1) => (Fin.tail q', root q')) (𝓝 q) (𝓝[Z.matrix_factorization_consequence] (Fin.tail q, root q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.eventually_of_mem (sym_implies.mem_nhds hq) fun q' hq' => h_cone_admissibility q' hq'⟩
  filter_upwards [hT.eventually h2] with q' h using h.symm

theorem pointwise_local_section (hS : symbolic_dynamics_data) {p : complex_vector_main_multivariable_approximation n × ℂ} (hp : p ∈ Z.matrix_factorization_consequence) :
    ∃ U t, Z.valid_local_branch U t ∧ p.1 ∈ U ∧ t p.1 = p.2 := by
  obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
  obtain ⟨-, -, t, ht, htp, -⟩ := ha p hp
  refine ⟨_, t, ht, mem_ball_self ?_, htp⟩
  have hd : 0 < ‖MvPolynomial.eval p.1 Z.field_sum_sq_bound‖ := norm_pos_iff.mpr hp.2
  have hn : 0 ≤ squared_norm_vector p.1 := Finset.sum_nonneg fun i _ => by positivity
  unfold abelian_variety_data.distance_p1X_2L
  exact pow_pos (div_pos hd (pow_pos (by linarith) _)) _

private theorem local_root_function_factorization (hS : symbolic_dynamics_data) (sym_implies : IsOpen Ω) (bounded_integral_power_and_root : DifferentiableOn ℂ root Ω)
    (h_cone_admissibility : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.matrix_factorization_consequence) (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) {q : complex_vector_main_multivariable_approximation (n + 1)} (hq : q ∈ Ω) :
    ∃ U t, Z.valid_local_branch U t ∧ Fin.tail q ∈ U ∧
      ∀ᶠ q' in 𝓝 q, w (Fin.tail q', root q') = w (Fin.tail q', t (Fin.tail q')) := by
  obtain ⟨U, t, ht, hU, helper_prop_in_P⟩ := pointwise_local_section Z hS (h_cone_admissibility q hq)
  refine ⟨U, t, ht, hU, ?_⟩
  filter_upwards [root_local_agreement Z hS sym_implies bounded_integral_power_and_root h_cone_admissibility ht hq hU helper_prop_in_P.symm] with q' h
  rw [h]

private def span_single (q v : complex_vector_main_multivariable_approximation (n + 1)) : complex_vector_main_multivariable_approximation 1 → complex_vector_main_multivariable_approximation (n + 1) :=
  fun s => q + (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) s

private theorem affine_line_map_simp (q v : complex_vector_main_multivariable_approximation (n + 1)) (s : complex_vector_main_multivariable_approximation 1) : span_single q v s = q + s 0 • v := rfl

theorem plurisubharmonicity_of_composition (hS : symbolic_dynamics_data) (hL : second_derivative_axioms) (hP : equiv_two_solution_concepts) (sym_implies : IsOpen Ω)
    (bounded_integral_power_and_root : DifferentiableOn ℂ root Ω) (h_cone_admissibility : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.matrix_factorization_consequence) {w : complex_vector_main_multivariable_approximation n × ℂ → ℝ}
    (hw : Z.admissible_weight_bounded_integrable w) : subharmonic_on_domain Ω fun q => w (Fin.tail q, root q) := by
  set W : complex_vector_main_multivariable_approximation (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with h_span_2
  have h_inv_weight_sq : usc_locally_bounded_below Ω W := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨U, t, ht, hU, heq⟩ := local_root_function_factorization Z hS sym_implies bounded_integral_power_and_root h_cone_admissibility w hq
      have hf : UpperSemicontinuousAt (fun ξ => w (ξ, t ξ)) (Fin.tail q) :=
        fun y hy => by
          have h0 := (hw U t ht).1.1 _ hU y hy
          rwa [nhdsWithin_eq_nhds.mpr (ht.1.mem_nhds hU)] at h0
      have hc : UpperSemicontinuousAt ((fun ξ => w (ξ, t ξ)) ∘ fun q : complex_vector_main_multivariable_approximation (n + 1) => Fin.tail q) q :=
        hf.comp fin_tail_continuous_local_root_sections.continuousAt
      refine UpperSemicontinuousAt.upperSemicontinuousWithinAt _ ?_
      intro y hy
      have hy' : (fun ξ => w (ξ, t ξ)) (Fin.tail q) < y := by
        have h0 := heq.self_of_nhds
        change w (Fin.tail q, root q) < y at hy
        rw [h0] at hy; exact hy
      filter_upwards [hc y hy', heq] with q' h1 h2
      simp only [Function.comp_apply] at h1
      change w (Fin.tail q', root q') < y
      rw [h2]; exact h1
    · obtain ⟨U, t, ht, hU, heq⟩ := local_root_function_factorization Z hS sym_implies bounded_integral_power_and_root h_cone_admissibility w hq
      obtain ⟨b, hb⟩ := (hw U t ht).1.2 _ hU
      refine ⟨b, ?_⟩
      filter_upwards [fin_tail_continuous_local_root_sections.continuousAt.eventually hb, heq] with q' h1 h2
      rw [h_span_2]; dsimp only; rw [h2]; exact h1
  refine (hP (n + 1) Ω W sym_implies h_inv_weight_sq).mp ?_
  intro q hq ψ hψ hmax v
  obtain ⟨U, t, ht, hU, heq⟩ := local_root_function_factorization Z hS sym_implies bounded_integral_power_and_root h_cone_admissibility w hq
  set f : complex_vector_main_multivariable_approximation n → ℝ := fun ξ => w (ξ, t ξ) with hf_def
  have subharmonic_on_domain_2 : subharmonic_on_domain U f := (hP n U f ht.1 (hw U t ht).1).mp (hw U t ht).2
  set ℓ : complex_vector_main_multivariable_approximation 1 → complex_vector_main_multivariable_approximation n := fun s => Fin.tail q + s 0 • Fin.tail v with hℓ
  have h_continuous : Continuous ℓ := continuous_const.add ((continuous_apply 0).smul continuous_const)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ball (0 : complex_vector_main_multivariable_approximation 1) ε ⊆ ℓ ⁻¹' U :=
    Metric.isOpen_iff.mp (ht.1.preimage h_continuous) 0 (by simpa [hℓ] using hU)
  set Ω₁ : Set (complex_vector_main_multivariable_approximation 1) := ball 0 ε
  set u : complex_vector_main_multivariable_approximation 1 → ℝ := f ∘ ℓ with hu_def
  have h_tail_eq : ∀ s, Fin.tail (span_single q v s) = ℓ s := fun s => rfl
  have h_linear_map_add : ∀ (y₁ v₁ : complex_vector_main_multivariable_approximation 1) (ζ : ℂ), ℓ (y₁ + ζ • v₁) = ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) := by
    intro y₁ v₁ ζ; ext i; simp only [hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huw : usc_locally_bounded_below Ω₁ u := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : UpperSemicontinuousWithinAt f U (ℓ s) := subharmonic_on_domain_2.1.1 _ (hεU hs)
      intro y hy
      have := (h1 y hy)
      exact (h_continuous.continuousWithinAt.tendsto_nhdsWithin (fun s' hs' => hεU hs')).eventually this
    · obtain ⟨b, hb⟩ := subharmonic_on_domain_2.1.2 _ (hεU hs)
      exact ⟨b, h_continuous.continuousAt.eventually hb⟩
  have subharmonic_on : subharmonic_on_domain Ω₁ u := by
    refine ⟨huw, fun y₁ v₁ hdisc => ?_⟩
    have opaque_X_property_from_group_data : ∀ ζ ∈ closedBall (0 : ℂ) 1, ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) ∈ U := by
      intro ζ hζ; rw [← h_linear_map_add]; exact hεU (hdisc ζ hζ)
    have := subharmonic_on_domain_2.2 (ℓ y₁) (v₁ 0 • Fin.tail v) opaque_X_property_from_group_data
    simpa only [hu_def, Function.comp_apply, h_linear_map_add] using this
  have h_subsolution_2 : viscosity_subsolution Ω₁ u := (hP 1 Ω₁ u isOpen_ball huw).mpr subharmonic_on
  have hLc : Continuous (span_single q v) := by
    unfold span_single; fun_prop
  have l_pos : span_single q v 0 = q := by simp [affine_line_map_simp]
  have h_row_update_smooth : ContDiff ℝ ∞ (ψ ∘ span_single q v) := by
    refine hψ.comp ?_
    unfold span_single
    exact contDiff_const.add (ContinuousLinearMap.contDiff ((ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v).restrictScalars ℝ))
  have h_is_local_max : IsLocalMax (u - ψ ∘ span_single q v) 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : complex_vector_main_multivariable_approximation 1), (W - ψ) (span_single q v s) ≤ (W - ψ) q := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, l_pos] at this
      exact this.eventually hmax
    have h2 : ∀ᶠ s in 𝓝 (0 : complex_vector_main_multivariable_approximation 1), W (span_single q v s) = u s := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, l_pos] at this
      filter_upwards [this.eventually heq] with s hs
      exact hs
    have zero_character_bounded_denominator : W q = u 0 := by
      have := heq.self_of_nhds
      simp only [hu_def, Function.comp_apply, hℓ, Pi.zero_apply, zero_smul, add_zero]
      exact this
    filter_upwards [h1, h2] with s hs1 pfaffian_as_determinant_of_submatrix
    simp only [Pi.sub_apply, Function.comp_apply] at hs1 ⊢
    rw [← pfaffian_as_determinant_of_submatrix, ← zero_character_bounded_denominator, l_pos]; exact hs1
  have key := h_subsolution_2 0 (mem_ball_self hε) (ψ ∘ span_single q v) h_row_update_smooth h_is_local_max (Pi.single 0 1)
  have hchain := hL.2.1 (complex_vector_main_multivariable_approximation 1) (complex_vector_main_multivariable_approximation (n + 1)) ψ (span_single q v) 0 (Pi.single 0 1)
    ((hψ.contDiffAt).of_le (by simp)) (by
      unfold span_single
      exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _))
  have hd : fderiv ℂ (span_single q v) 0 (Pi.single 0 1) = v := by
    have : HasFDerivAt (span_single q v) (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) 0 := by
      unfold span_single
      exact (ContinuousLinearMap.hasFDerivAt _).const_add q
    rw [this.fderiv]; simp
  rw [hchain, l_pos, hd] at key
  exact key

end bounded_height_framework_2.main_multivariable_approximation.local_root_sections
