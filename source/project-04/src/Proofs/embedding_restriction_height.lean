import Proofs.hypothesis_chain_props

noncomputable section

open Metric Set Topology

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private def restrict_embedding_to_subalgebra {A R : Subalgebra k K} (h : A ≤ R) (φ : complex_points_of_subalgebra R) : complex_points_of_subalgebra A :=
  (show R →ₐ[k] ℂ from φ).comp (Subalgebra.inclusion h)

private lemma restrict_embedding_agrees_on_elements {A R : Subalgebra k K} (h : A ≤ R) (φ : complex_points_of_subalgebra R) {s : K} (hs : s ∈ A) :
    (restrict_embedding_to_subalgebra h φ).val s = φ.val s := by
  simp only [complex_points_of_subalgebra.val, dite_eq_left hs, dite_eq_left (h hs)]
  rfl

private lemma valuation_is_multiplicative_approximation_valuation_monotonicity {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  simp only [complex_points_of_subalgebra.val, dite_eq_left hs, dite_eq_left ht, dite_eq_left (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma alg_hom_val_one {R : Subalgebra k K} (φ : complex_points_of_subalgebra R) : φ.val (1 : K) = 1 := by
  simp only [complex_points_of_subalgebra.val, dite_eq_left R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

end Points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n d c : ℕ} {y : Fin (d + 2) → K}

private lemma existence_of_covering_families_discriminant_height_main (connected : nonvanishing_poly_dense) (space : adjoin_is_closed_embedding_with_zero_set) (inverse : local_homeomorphism_from_transcendence_basis)
    (finite : compact_cover_by_local_sections) (extend : extension_with_nonvanishing_polynomial) (projection : chart_refinement_with_valuation_condition) (A : covering_data_divisor_valuation_covering_data k y n)
    (R : Subalgebra k K) (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n) (c_construction : A.property_decomposition_potential_bounds_2 c) (structure_property_gamma : A.tendsto_cubic_bound R)
    (existence_of_subalgebra_and_chart_height_bound_conjectures_3 : main_hypotheses_bundle_discriminant_height_main U A.next_w A.D) (b : Fin A.N) (B : ℝ) :
    ∃ (V : structure_with_polynomial_data (complex_points_of_subalgebra R) n) (N : ℕ) (T : Fin N → local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n), (∀ γ, (T γ).V = V) ∧
      (∀ γ, (∃ ζ ∈ (T γ).base_preimage, (T γ).ι ζ ∈ U.Ω) → (T γ).is_valid_path U ∧ A.local_chart_compatibility b (T γ)) ∧
      (∃ γ, ∃ ζ ∈ (T γ).base_preimage, (T γ).ι ζ ∈ U.Ω) ∧
      (∀ x ∈ V.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0) ∧
      ∀ x ∈ U.Ω, x ∈ V.Ω → (∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ B) →
        ∃ γ, V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (V.p x) = x := by
  have h_coeff_bounded_2 : A.ring b ≤ R := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (structure_property_gamma.1 i) (structure_property_gamma.2.2 b).1)
  have : IsFractionRing (A.ring b) K := (c_construction.2 b).2.2.1
  have hFG : (A.ring b).FG := Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩
  have product_valuation_bound_relation_valuation_construction : IsTranscendenceBasis k (A.z b) := (c_construction.2 b).2.1
  have h_z_in_analytic : ∀ i, A.z b i ∈ A.ring b := fun i => ((A.invert_coordinate b).2.mem i).1
  have hloc := inverse k K n (d + 2) y (A.ring b) (A.z b) (A.a b) hFG (A.invert_coordinate b) product_valuation_bound_relation_valuation_construction
  have : Nonempty (complex_points_of_subalgebra R) := ⟨existence_of_subalgebra_and_chart_height_bound_conjectures_3.prime_homogeneous_ideal_from_evaluation.2.nonempty.some⟩
  obtain ⟨H, e, hH, valued_unique_under_divisibility, he⟩ := extend k K n (A.ring b) R (A.z b) h_coeff_bounded_2 existence_of_subalgebra_and_chart_height_bound_conjectures_3.fg h_z_in_analytic product_valuation_bound_relation_valuation_construction
  obtain ⟨V, J, hch, h_extra_bound_6, h_v_le_sub, h_pullback_eq⟩ := (projection k K n R U A.next_w (A.z b) A.D existence_of_subalgebra_and_chart_height_bound_conjectures_3
    (fun i => h_coeff_bounded_2 (h_z_in_analytic i)) (c_construction.2 b).1 (structure_property_gamma.2.2 b).2.2.1).2 H hH
  obtain ⟨x₀, hx₀⟩ := hch.2.1
  obtain ⟨h_next_component, -⟩ := space k K (Fin A.M) (A.ring b) (fun i => A.w i / A.σ b) rfl
  set h_iso_2 := restrict_embedding_to_subalgebra h_coeff_bounded_2 x₀
  set Q : Set (complex_points_of_subalgebra (A.ring b)) :=
    complex_points_of_subalgebra.to_int_finsupp (fun i => A.w i / A.σ b) ⁻¹' univ.pi (fun _ => closedBall 0 B) ∪ {h_iso_2} with q_zero_eq
  have hQ : IsCompact Q :=
    (h_next_component.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_closedBall 0 B)).union isCompact_singleton
  obtain ⟨M, cc, r, Φ, hΦ, h_finite_result⟩ := finite n _ (complex_points_of_subalgebra.to_int_finsupp (A.z b)) Q hloc hQ
  have h_span_membership_3 : ∀ φ ∈ V.Ω, φ ∈ U.Ω ∧ MvPolynomial.eval (φ.to_int_finsupp (A.z b)) V.Δ ≠ 0 := fun φ hφ => by
    rw [h_extra_bound_6] at hφ
    exact hφ
  have group_morphism_eq_of_hom_eq : ∀ ψ : complex_points_of_subalgebra (A.ring b), MvPolynomial.eval (ψ.to_int_finsupp (A.z b)) H ≠ 0 →
      ∀ s ∈ A.ring b, (e ψ).val s = ψ.val s := fun ψ h => (he ψ h (e ψ)).1 rfl
  have coefficient_vector_from_roots : ∀ ψ : complex_points_of_subalgebra (A.ring b), MvPolynomial.eval (ψ.to_int_finsupp (A.z b)) H ≠ 0 →
      (e ψ).to_int_finsupp (A.z b) = ψ.to_int_finsupp (A.z b) := fun ψ h => funext fun i => group_morphism_eq_of_hom_eq ψ h _ (h_z_in_analytic i)
  have hres : ∀ φ : complex_points_of_subalgebra R, (restrict_embedding_to_subalgebra h_coeff_bounded_2 φ).to_int_finsupp (A.z b) = φ.to_int_finsupp (A.z b) := fun φ =>
    funext fun i => restrict_embedding_agrees_on_elements h_coeff_bounded_2 φ (h_z_in_analytic i)
  have huniq : ∀ φ ∈ V.Ω, e (restrict_embedding_to_subalgebra h_coeff_bounded_2 φ) = φ := by
    intro φ hφ
    have h : MvPolynomial.eval ((restrict_embedding_to_subalgebra h_coeff_bounded_2 φ).to_int_finsupp (A.z b)) H ≠ 0 := by
      rw [hres]
      exact h_v_le_sub _ (h_span_membership_3 φ hφ).2
    exact ((he _ h φ).2 fun s hs => (restrict_embedding_agrees_on_elements h_coeff_bounded_2 φ hs).symm).symm
  let T : Fin M → local_data_structure_discriminant_height_main (complex_points_of_subalgebra R) n := fun γ => ⟨V, J, cc γ, r γ, e ∘ Φ γ⟩
  have h_one_point_coords : ∀ γ, ∀ ζ ∈ (T γ).base_preimage, (Φ γ ζ).to_int_finsupp (A.z b) = ζ := fun γ ζ hζ =>
    (hΦ γ).2.2 ζ (ball_subset_closedBall hζ.1)
  have h_eval_ne_zero_7 : ∀ γ, ∀ ζ ∈ (T γ).base_preimage, MvPolynomial.eval ((Φ γ ζ).to_int_finsupp (A.z b)) H ≠ 0 := fun γ ζ hζ => by
    rw [h_one_point_coords γ ζ hζ]
    exact h_v_le_sub ζ hζ.2
  have one_point_coords_eq : ∀ γ, ∀ ζ ∈ (T γ).base_preimage, ((T γ).ι ζ).to_int_finsupp (A.z b) = ζ := fun γ ζ hζ => by
    show (e (Φ γ ζ)).to_int_finsupp (A.z b) = ζ
    rw [coefficient_vector_from_roots _ (h_eval_ne_zero_7 γ ζ hζ), h_one_point_coords γ ζ hζ]
  have hcont : ∀ γ, ContinuousOn (T γ).ι (T γ).base_preimage := fun γ =>
    valued_unique_under_divisibility.comp ((hΦ γ).2.1.mono fun ζ hζ => ball_subset_closedBall hζ.1) fun ζ hζ => h_eval_ne_zero_7 γ ζ hζ
  have hopen : ∀ γ, IsOpen (T γ).base_preimage := fun γ =>
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hpre : ∀ γ, IsPreconnected (T γ).base_preimage := fun γ =>
    (connected n (ball (cc γ) (2 * r γ)) V.Δ isOpen_ball hch.1.1).2.2 (convex_ball _ _)
  have hdom : ∀ x ∈ V.Ω, ∀ γ, x.to_int_finsupp (A.z b) ∈ ball (cc γ) (r γ) → x.to_int_finsupp (A.z b) ∈ (T γ).base_preimage :=
    fun x hx γ h => ⟨ball_subset_ball (by linarith [(hΦ γ).1]) h, (h_span_membership_3 x hx).2⟩
  refine ⟨V, M, T, fun _ => rfl, ?_, ?_, hch.1.2.1, ?_⟩
  · rintro γ ⟨h_q, h_30, hU⟩
    have hsub : (T γ).ι '' (T γ).base_preimage ⊆ U.Ω :=
      ((hpre γ).image _ (hcont γ)).subset_isClopen existence_of_subalgebra_and_chart_height_bound_conjectures_3.preconnected_zero_locus_dichotomy ⟨_, ⟨h_q, h_30, rfl⟩, hU⟩
    refine ⟨⟨hch, (hΦ γ).1, hopen γ, hcont γ, fun ζ hζ => ?_⟩,
      ⟨h_pullback_eq, Φ γ, (hΦ γ).2.1, (hΦ γ).2.2, fun ζ hζ s hs => group_morphism_eq_of_hom_eq _ (h_eval_ne_zero_7 γ ζ hζ) s hs⟩⟩
    have hV : (T γ).ι ζ ∈ V.Ω := by
      rw [h_extra_bound_6]
      exact ⟨hsub ⟨ζ, hζ, rfl⟩, by rw [one_point_coords_eq γ ζ hζ]; exact hζ.2⟩
    exact ⟨hV, by rw [(h_pullback_eq _ hV).1, one_point_coords_eq γ ζ hζ]⟩
  · obtain ⟨γ, hγ, h_gamma_prop_2⟩ := h_finite_result h_iso_2 (Or.inr rfl)
    rw [hres] at hγ h_gamma_prop_2
    refine ⟨γ, _, hdom x₀ hx₀ γ hγ, ?_⟩
    show e (Φ γ (x₀.to_int_finsupp (A.z b))) ∈ U.Ω
    rw [h_gamma_prop_2, huniq x₀ hx₀]
    exact (h_span_membership_3 x₀ hx₀).1
  · intro x hx hxV hB
    have hψ : restrict_embedding_to_subalgebra h_coeff_bounded_2 x ∈ Q := Or.inl fun i _ => by
      rw [mem_closedBall, dist_zero_right]
      show ‖(restrict_embedding_to_subalgebra h_coeff_bounded_2 x).val (A.w i / A.σ b)‖ ≤ B
      rw [restrict_embedding_agrees_on_elements h_coeff_bounded_2 x (Algebra.subset_adjoin ⟨i, rfl⟩)]
      exact hB i
    obtain ⟨γ, hγ, h_gamma_prop_2⟩ := h_finite_result _ hψ
    rw [hres] at hγ h_gamma_prop_2
    rw [(h_pullback_eq x hxV).1]
    refine ⟨γ, hγ, ?_⟩
    show e (Φ γ (x.to_int_finsupp (A.z b))) = x
    rw [h_gamma_prop_2, huniq x hxV]

theorem long_chain_three_main_result : long_chain_implies_finite_decomposition_property := by
  intro connected _ space inverse finite extend projection k K _ _ _ _ n d c y A R U _ _ _ c_construction structure_property_gamma existence_of_subalgebra_and_chart_height_bound_conjectures_3
  have hbound : ∀ i, ∃ C : ℝ, ∀ φ : complex_points_of_subalgebra R, ‖φ.val (A.w i)‖ ^ 2 ≤ C * squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp A.σ) := fun i =>
    existence_of_subalgebra_and_chart_height_bound_conjectures_3.lift_growth_bounds_height_bound_implication_chain (Fin A.N) A.σ (A.w i) (fun b' => structure_property_gamma.1 (A.s b')) (structure_property_gamma.1 i) (A.dom i).2
  choose C hC using hbound
  choose V N T hV cone_satisfaction h_frame_cond hΔ hcov using fun b =>
    existence_of_covering_families_discriminant_height_main connected space inverse finite extend projection A R U c_construction structure_property_gamma existence_of_subalgebra_and_chart_height_bound_conjectures_3 b
      (Real.sqrt ((∑ i, |C i|) * A.N))
  classical
  let ι := {p : Σ b, Fin (N b) // ∃ ζ ∈ (T p.1 p.2).base_preimage, (T p.1 p.2).ι ζ ∈ U.Ω}
  let f := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun γ => (f.symm γ).1.1, fun γ => T (f.symm γ).1.1 (f.symm γ).1.2,
    ⟨fun γ => (cone_satisfaction _ _ (f.symm γ).2).1, ?_⟩, fun γ => (cone_satisfaction _ _ (f.symm γ).2).2⟩
  intro x hx cubic_diophantine_bound_for_helper_fn
  have hxV : ∀ b, x ∈ (V b).Ω := by
    intro b
    obtain ⟨γ, hγ⟩ := h_frame_cond b
    have h := cubic_diophantine_bound_for_helper_fn (f ⟨⟨b, γ⟩, hγ⟩)
    rw [hV, Equiv.symm_apply_apply] at h
    exact h
  have : Nonempty (Fin A.N) := by
    obtain ⟨b, -⟩ := c_construction.1 ⊤ fun _ => trivial
    exact ⟨b⟩
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖x.val (A.σ b)‖) Finset.univ_nonempty
  have h_sigma_prop : A.σ b ∈ R := structure_property_gamma.1 (A.s b)
  have sigma_nonzero : A.σ b ≠ 0 := A.ne b
  have hσ : x.val (A.σ b) ≠ 0 := by
    intro h0
    have h1 := valuation_is_multiplicative_approximation_valuation_monotonicity x h_sigma_prop (structure_property_gamma.2.2 b).1
    rw [mul_inv_cancel₀ sigma_nonzero, alg_hom_val_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hs : 0 < ‖x.val (A.σ b)‖ := norm_pos_iff.2 hσ
  have h_ratio_in_oval : ∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ Real.sqrt ((∑ i, |C i|) * A.N) := by
    intro i
    have hmul : x.val (A.w i / A.σ b) * x.val (A.σ b) = x.val (A.w i) := by
      have h_partial_choice : A.w i / A.σ b ∈ R := by
        rw [div_eq_mul_inv]
        exact R.mul_mem (structure_property_gamma.1 i) (structure_property_gamma.2.2 b).1
      rw [← valuation_is_multiplicative_approximation_valuation_monotonicity x h_partial_choice h_sigma_prop,
        div_mul_cancel₀ _ sigma_nonzero]
    have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.σ) ≤ A.N * ‖x.val (A.σ b)‖ ^ 2 := by
      calc squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.σ) = ∑ b', ‖x.val (A.σ b')‖ ^ 2 := rfl
        _ ≤ ∑ _b' : Fin A.N, ‖x.val (A.σ b)‖ ^ 2 :=
          Finset.sum_le_sum fun b' _ => pow_le_pow_left₀ (norm_nonneg _) (hb b' (Finset.mem_univ _)) 2
        _ = A.N * ‖x.val (A.σ b)‖ ^ 2 := by simp
    have h_coeff_bound_5 : |C i| ≤ ∑ j, |C j| := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have hwi : ‖x.val (A.w i)‖ ^ 2 ≤ (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 :=
      calc ‖x.val (A.w i)‖ ^ 2 ≤ C i * squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.σ) := hC i x
        _ ≤ |C i| * squared_norm_sum_main_multivariable_approximation (x.to_int_finsupp A.σ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold squared_norm_sum_main_multivariable_approximation; positivity)
        _ ≤ |C i| * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_left analytic_at_squared_norm (abs_nonneg _)
        _ ≤ (∑ j, |C j|) * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_right h_coeff_bound_5 (by positivity)
        _ = (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 := by ring
    apply Real.le_sqrt_of_sq_le
    rw [← hmul, norm_mul, mul_pow] at hwi
    exact le_of_mul_le_mul_right hwi (by positivity)
  obtain ⟨γ, h_continuous_3, h_cov_result⟩ := hcov b x hx (hxV b) h_ratio_in_oval
  have hk : ∃ ζ ∈ (T b γ).base_preimage, (T b γ).ι ζ ∈ U.Ω := by
    refine ⟨(V b).p x, ⟨ball_subset_ball ?_ h_continuous_3, ?_⟩, by rw [h_cov_result]; exact hx⟩
    · linarith [pos_of_mem_ball h_continuous_3]
    · rw [hV]
      exact hΔ b x (hxV b)
  let p : ι := ⟨⟨b, γ⟩, hk⟩
  refine ⟨f p, ?_⟩
  show (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x ∈
      ball (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).c (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).r ∧
    (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).ι ((T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x) = x
  rw [Equiv.symm_apply_apply, hV]
  exact ⟨h_continuous_3, h_cov_result⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
