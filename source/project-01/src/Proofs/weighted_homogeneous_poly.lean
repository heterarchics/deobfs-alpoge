module
public import Proofs.gauss_sum_poly_pit
public import Proofs.gauss_summability_theta_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

private theorem eval_is_homogeneous {g M j l : ℕ}
    {G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    (hG : G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l)) : G.IsHomogeneous (j + l) := by
  intro d hd
  have h1 := congrArg (fun p : ℕ × ℕ => p.1 + p.2) (hG hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum] at h1 ⊢
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with c | c <;> simp [weight_homogeneous_pair]

private theorem weighted_homogeneous_vars_in_left_sum {g M j : ℕ}
    {G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    (hG : G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, 0)) :
    (G.vars : Set (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M)) ⊆ Set.range Sum.inl := by
  intro v ratio_le_sum_cross
  rcases v with c | c
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨d, hd, h_forall_k_j⟩ := (mem_vars_iff_mem_support _).mp ratio_le_sum_cross
    have h : ∑ i ∈ d.support, (d i • weight_homogeneous_pair g M i).2 = 0 := by
      have h0 := hG (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum] at h0
      rw [← Prod.snd_sum, h0]
    have hle : (d (Sum.inr c) • weight_homogeneous_pair g M (Sum.inr c)).2 ≤
        ∑ i ∈ d.support, (d i • weight_homogeneous_pair g M i).2 :=
      Finset.single_le_sum (f := fun i => (d i • weight_homogeneous_pair g M i).2)
        (fun i _ => Nat.zero_le _) h_forall_k_j
    have ratio_le_sum_cross : (d (Sum.inr c) • weight_homogeneous_pair g M (Sum.inr c)).2 = d (Sum.inr c) := by
      simp [weight_homogeneous_pair]
    have hpos := Finsupp.mem_support_iff.mp h_forall_k_j
    omega

private def rename_left_to_frame (g M : ℕ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ →ₐ[ℂ]
      MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ :=
  rename (Sum.elim Sum.inl Sum.inl)

private theorem weighted_homogeneous_restriction_preserves_degree {g M j : ℕ}
    {G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    (hG : G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, 0)) :
    (rename_left_to_frame g M G).IsWeightedHomogeneous (multiplicity_on_sum_type g M) j ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
        aeval (evaluation_map_gaussian_theta_transformations_2 M τ z) G = aeval (combined_theta_on_sum_type M τ) (rename_left_to_frame g M G) := by
  obtain ⟨G', rfl⟩ :=
    exists_rename_eq_of_vars_subset_range G Sum.inl Sum.inl_injective (weighted_homogeneous_vars_in_left_sum hG)
  have hG' : G'.IsHomogeneous j := by
    have := eval_is_homogeneous hG
    rw [add_zero] at this
    exact (IsHomogeneous.rename_isHomogeneous_iff Sum.inl_injective).mp this
  have hasFDeriv_re_of_hasDerivAt : rename_left_to_frame g M (rename Sum.inl G') = rename Sum.inl G' := by
    simp only [rename_left_to_frame, rename_rename, Sum.elim_comp_inl]
  refine ⟨?_, fun τ z => ?_⟩
  · rw [hasFDeriv_re_of_hasDerivAt]
    intro d hd
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    have hw := hG' hu
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rw [Finsupp.weight_apply] at hw
    simpa [multiplicity_on_sum_type] using hw
  · rw [hasFDeriv_re_of_hasDerivAt, aeval_rename, aeval_rename]
    congr 1

private theorem constant_function_linear_independence_bound {P D : Type*} (F : P → D → ℂ) (s : Finset P)
    (hli : LinearIndependent ℂ (fun G : s => F G.1)) (hF : ∀ G ∈ s, ∀ p p', F G p = F G p') :
    s.card ≤ 1 := by
  classical
  by_cases hD : Nonempty D
  · obtain ⟨p₀⟩ := hD
    let W : Submodule ℂ (D → ℂ) := ℂ ∙ (fun _ => (1 : ℂ))
    have hmem : ∀ G : s, F G.1 ∈ W := fun G => by
      refine Submodule.mem_span_singleton.mpr ⟨F G.1 p₀, ?_⟩
      ext p
      simp [hF G.1 G.2 p₀ p]
    have h_ring_extension : LinearIndependent ℂ (fun G : s => (⟨F G.1, hmem G⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hli
    have h1 := h_ring_extension.fintype_card_le_finrank
    have hW := finrank_span_le_card (R := ℂ) ({fun _ => (1 : ℂ)} : Set (D → ℂ))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hW
    rw [Fintype.card_coe] at h1
    exact h1.trans hW
  · rcases s.eq_empty_or_nonempty with h | ⟨G, hG⟩
    · simp [h]
    · exact absurd (funext fun p => (hD ⟨p⟩).elim) (hli.ne_zero ⟨G, hG⟩)

private theorem inductive_degree_bound_for_weighted_homogeneous {g M j : ℕ} (hj : 1 ≤ j) {quaternion_lie_algebra_lift : ℝ}
    (hS : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (multiplicity_on_sum_type g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} =>
        aeval (combined_theta_on_sum_type M τ.1) G.1) →
      (s.card : ℝ) ≤ quaternion_lie_algebra_lift * (k : ℝ) ^ (g * (g + 1) / 2))
    (s : Finset (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, 0))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ) =>
          aeval (evaluation_map_gaussian_theta_transformations_2 M p.1.1 p.2) G.1)) :
    (s.card : ℝ) ≤ quaternion_lie_algebra_lift * (j : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  set v : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ →
      {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} → ℂ :=
    fun H τ => aeval (combined_theta_on_sum_type M τ.1) H with ratio_le_sum_cross
  have h_lin_indep_14 : LinearIndependent ℂ (fun G : s => v (rename_left_to_frame g M G.1)) := by
    apply LinearIndependent.of_comp
      (LinearMap.funLeft ℂ ℂ (Prod.fst : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} ×
        (Fin g → ℂ) → {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ}))
    convert hli using 1
    funext G p
    simp [LinearMap.funLeft_apply, ratio_le_sum_cross, (weighted_homogeneous_restriction_preserves_degree (hs G.1 G.2)).2]
  have hinj : Set.InjOn (rename_left_to_frame g M) s := by
    intro G₁ h₁ G₂ h₂ h
    have := h_lin_indep_14.injective (a₁ := ⟨G₁, h₁⟩) (a₂ := ⟨G₂, h₂⟩) (by simp [h])
    exact congrArg Subtype.val this
  have h_linear_independent_5 : LinearIndependent ℂ (fun H : s.image (rename_left_to_frame g M) => v H.1) := by
    have := LinearIndepOn.image_of_comp (s := (s : Set _)) (rename_left_to_frame g M) v
      (show LinearIndepOn ℂ (v ∘ rename_left_to_frame g M) (s : Set _) from h_lin_indep_14)
    rw [← Finset.coe_image] at this
    exact this
  have h := hS j hj (s.image (rename_left_to_frame g M)) (by
    intro H hH
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
    exact (weighted_homogeneous_restriction_preserves_degree (hs G hG)).1) h_linear_independent_5
  rwa [Finset.card_image_of_injOn hinj] at h

private theorem restriction_is_continuous {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ)
    (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    Continuous (eval_multivariate_poly_on_matrix M τ G) := by
  have hp : Continuous fun z => evaluation_map_gaussian_theta_transformations_2 M τ z := by
    refine continuous_pi fun v => ?_
    rcases v with c | c
    · exact continuous_const
    · exact (gaussian_integral_analysis.differentiability_of_complex_matrix_function hτ.2 c).continuous
  exact (MvPolynomial.continuous_eval G).comp hp

private theorem restriction_is_linear_map {g M l : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ)
    {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (G : ι → MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    gauss_sum_poly_eval M l τ (∑ i ∈ t, c i • G i) =
      ∑ i ∈ t, c i • gauss_sum_poly_eval M l τ (G i) := by
  funext a
  have key : ∀ e : (Fin g → ℝ) → ℂ, Continuous e →
      ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          eval_multivariate_poly_on_matrix M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x =
        ∑ i ∈ t, c i * ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          eval_multivariate_poly_on_matrix M τ (G i) (fun k => (M : ℂ) * x k) * e x := by
    intro e he
    have hint : ∀ i, IntegrableOn (fun x : Fin g → ℝ =>
        eval_multivariate_poly_on_matrix M τ (G i) (fun k => (M : ℂ) * x k) * e x)
        (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) := by
      intro i
      refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
      refine Continuous.continuousOn (((restriction_is_continuous hτ (G i)).comp ?_).mul he)
      exact continuous_pi fun k => continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k))
    have group_action_jet_smoothness : ∀ z, eval_multivariate_poly_on_matrix M τ (∑ i ∈ t, c i • G i) z =
        ∑ i ∈ t, c i * eval_multivariate_poly_on_matrix M τ (G i) z := by
      intro z
      simp [eval_multivariate_poly_on_matrix, map_sum, smul_eq_mul]
    have h_sum_elim_eq : (fun x : Fin g → ℝ =>
        eval_multivariate_poly_on_matrix M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x) =
        fun x => ∑ i ∈ t, c i * (eval_multivariate_poly_on_matrix M τ (G i) (fun k => (M : ℂ) * x k) * e x) := by
      funext x
      rw [group_action_jet_smoothness, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [h_sum_elim_eq, integral_finsetSum _ fun i _ => (hint i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have he : Continuous fun x : Fin g → ℝ => Complex.exp (-(2 * Real.pi * Complex.I) *
      ∑ k, (((a k : ℕ) : ℤ) : ℂ) * x k) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun k _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k))))
  have := key _ he
  simp only [gauss_sum_poly_eval, gauss_integral, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

private theorem linear_independence_preserved_under_restriction {g M j l : ℕ} (hM : 0 < M) (hl : 1 ≤ l)
    (morphism_evaluation_at_points : weighted_homog_vanishing_prop)
    (s : Finset (MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ) =>
          aeval (evaluation_map_gaussian_theta_transformations_2 M p.1.1 p.2) G.1)) :
    LinearIndependent ℂ (fun G : s =>
      fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} =>
        gauss_sum_poly_eval M l τ.1 G.1) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  funext p
  obtain ⟨⟨τ, hτ⟩, z⟩ := p
  have hG : (∑ i : s, c i • i.1).IsWeightedHomogeneous (weight_homogeneous_pair g M) (j, l) := by
    rw [← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hs i.1 i.2))
  have h_deg : gauss_sum_poly_eval M l τ (∑ i : s, c i • i.1) = 0 := by
    rw [restriction_is_linear_map hτ]
    have := congrFun hc ⟨τ, hτ⟩
    simpa [Finset.sum_apply] using this
  have := congrFun (morphism_evaluation_at_points g M j l _ τ hM hl hG hτ h_deg) z
  simpa [eval_multivariate_poly_on_matrix, map_sum, Finset.sum_apply] using this

theorem main_degree_bound_result_gaussian_theta_transformations : pit_main_proposition := by
  intro hS morphism_evaluation_at_points hC g M
  obtain ⟨quaternion_lie_algebra_lift, k_subset_s⟩ := hS g M
  obtain ⟨bounded_degree_property_approximation_growth_bounds, hKC⟩ := hC g M
  refine ⟨max 1 (max quaternion_lie_algebra_lift bounded_degree_property_approximation_growth_bounds), fun j l s hs hli => ?_⟩
  have hbase : (1 : ℝ) ≤ ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) :=
    one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
  have hconst : s.card ≤ 1 →
      (s.card : ℝ) ≤ max 1 (max quaternion_lie_algebra_lift bounded_degree_property_approximation_growth_bounds) * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
    intro h
    have h' : (s.card : ℝ) ≤ 1 := by exact_mod_cast h
    have := le_max_left (1 : ℝ) (max quaternion_lie_algebra_lift bounded_degree_property_approximation_growth_bounds)
    nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine hconst (constant_function_linear_independence_bound
      (fun (G : MvPolynomial (derivation_rank_kernel_structure g 0 ⊕ derivation_rank_kernel_structure g 0) ℂ)
        (p : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ)) =>
          aeval (evaluation_map_gaussian_theta_transformations_2 0 p.1.1 p.2) G) s hli fun G _ p p' => ?_)
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hp : p = p' :=
        Prod.ext (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)) (funext fun i => Fin.elim0 i)
      rw [hp]
    · have existence_special_eigenvector : evaluation_map_gaussian_theta_transformations_2 0 p.1.1 p.2 = evaluation_map_gaussian_theta_transformations_2 0 p'.1.1 p'.2 := by
        funext v
        rcases v with c | c <;> exact (c.1 ⟨0, hg⟩).elim0
      rw [existence_special_eigenvector]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine hconst (constant_function_linear_independence_bound
        (fun (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
          (p : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} × (Fin g → ℂ)) =>
            aeval (evaluation_map_gaussian_theta_transformations_2 M p.1.1 p.2) G) s hli fun G hG p p' => ?_)
      have valuation_compat_3 : G = C (G.coeff 0) := by
        by_cases h0 : G = 0
        · simp [h0]
        · exact totalDegree_eq_zero_iff_eq_C.mp
            ((eval_is_homogeneous (hs G hG)).totalDegree h0)
      rw [valuation_compat_3]
      simp
    · have h := inductive_degree_bound_for_weighted_homogeneous hj (fun k hk => k_subset_s k hk) s hs hli
      have hj1 :
          (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
        calc (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
          _ ≤ _ :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 _) (Nat.le_add_right _ _)
      have h_nonneg : (0 : ℝ) ≤ (j : ℝ) ^ (g * (g + 1) / 2) := by positivity
      have hK : quaternion_lie_algebra_lift ≤ max 1 (max quaternion_lie_algebra_lift bounded_degree_property_approximation_growth_bounds) := (le_max_left _ _).trans (le_max_right _ _)
      have hK0 : (0 : ℝ) ≤ max 1 (max quaternion_lie_algebra_lift bounded_degree_property_approximation_growth_bounds) := le_trans zero_le_one (le_max_left _ _)
      calc (s.card : ℝ) ≤ quaternion_lie_algebra_lift * (j : ℝ) ^ (g * (g + 1) / 2) := h
        _ ≤ max 1 (max quaternion_lie_algebra_lift bounded_degree_property_approximation_growth_bounds) * (j : ℝ) ^ (g * (g + 1) / 2) :=
            mul_le_mul_of_nonneg_right hK h_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left hj1 hK0
  · have h := hKC j l hl s hs (linear_independence_preserved_under_restriction hM hl morphism_evaluation_at_points s hs hli)
    have hK : bounded_degree_property_approximation_growth_bounds ≤ max 1 (max quaternion_lie_algebra_lift bounded_degree_property_approximation_growth_bounds) := (le_max_right _ _).trans (le_max_right _ _)
    calc (s.card : ℝ) ≤ bounded_degree_property_approximation_growth_bounds * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := h
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)

end bounded_height_framework_2.gaussian_theta_transformations
