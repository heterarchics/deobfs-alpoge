module
public import Proofs.fourier_vanishing_ideal

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology extended_evaluation_vanishing_ideal

private theorem unitary_subset_of_domain {g : ℕ} :
    {τ : Matrix (Fin g) (Fin g) ℂ | symmetric_positive_definite_complex_matrix τ} ⊆ positive_definite_imaginary_set g := by
  intro τ hτ
  have hT : τᵀ = τ := hτ.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hT, Matrix.map_add _ Complex.add_im]
  exact hτ.2.add hτ.2

private theorem imaginary_diagonal_has_property (g : ℕ) :
    symmetric_positive_definite_complex_matrix (Matrix.diagonal fun _ : Fin g => Complex.I) := by
  refine ⟨Matrix.isSymm_diagonal _, ?_⟩
  rw [Matrix.diagonal_map (by simp)]
  convert (Matrix.PosDef.one : (1 : Matrix (Fin g) (Fin g) ℝ).PosDef) using 1
  simp [Matrix.diagonal_one]

variable {g : ℕ} {σ : Type}

private theorem aeval_subtype_eq_coeval (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) (τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ}) :
    aeval (R := ℚ) (fun s (τ' : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ}) => F s τ'.1) P τ =
      aeval (fun s => F s τ.1) P := by
  change (Pi.evalAlgHom ℚ (fun _ => ℂ) τ) (aeval _ P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem ideal_membership_iff_vanishing_gaussian_theta_transformations_2 (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (P : MvPolynomial σ ℚ) :
    P ∈ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F ↔ ∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (fun s => F s τ) P = 0 := by
  unfold evaluation_kernel_ideal_extended_evaluation_vanishing_ideal
  rw [RingHom.mem_ker]
  constructor
  · intro h τ hτ
    have := congrFun h ⟨τ, hτ⟩
    rwa [aeval_subtype_eq_coeval] at this
  · intro h
    funext τ
    rw [aeval_subtype_eq_coeval]
    exact h τ.1 τ.2

private theorem aeval_continuous_on_domain (analyticity_hyp : polynomial_combination_analyticity)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complex_differentiability_on_positive_definite (F s) ∧ ContinuousOn (F s) (positive_definite_imaginary_set g))
    (P : MvPolynomial σ ℚ) :
    complex_differentiability_on_positive_definite (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (positive_definite_imaginary_set g) := by
  simpa only [aeval_map_algebraMap] using analyticity_hyp g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem vanishing_near_implies_ideal_membership (analyticity_hyp : polynomial_combination_analyticity)
    (hSI : analytic_identity_on_upper_half_plane) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complex_differentiability_on_positive_definite (F s) ∧ ContinuousOn (F s) (positive_definite_imaginary_set g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀)
    (h : ∀ᶠ τ in 𝓝[{τ | symmetric_positive_definite_complex_matrix τ}] τ₀, aeval (fun s => F s τ) P = 0) :
    P ∈ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F :=
  (ideal_membership_iff_vanishing_gaussian_theta_transformations_2 F P).2 (hSI g _ (aeval_continuous_on_domain analyticity_hyp hF P).1 τ₀ h_tau0_nonneg h)

private theorem nonideal_membership_gives_nonvanishing (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ)
    {P : MvPolynomial σ ℚ} (hP : P ∉ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F) :
    ∃ τ, symmetric_positive_definite_complex_matrix τ ∧ aeval (fun s => F s τ) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP ((ideal_membership_iff_vanishing_gaussian_theta_transformations_2 F P).2 h)

private theorem nonvanishing_eventually_near_zero (analyticity_hyp : polynomial_combination_analyticity)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complex_differentiability_on_positive_definite (F s) ∧ ContinuousOn (F s) (positive_definite_imaginary_set g))
    (P : MvPolynomial σ ℚ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀)
    (h : aeval (fun s => F s τ₀) P ≠ 0) :
    ∀ᶠ τ in 𝓝[{τ | symmetric_positive_definite_complex_matrix τ}] τ₀, aeval (fun s => F s τ) P ≠ 0 :=
  Filter.Tendsto.eventually_ne
    (((aeval_continuous_on_domain analyticity_hyp hF P).2.mono unitary_subset_of_domain) τ₀ h_tau0_nonneg) h

private theorem ideal_is_prime_gaussian_theta_transformations_2 (analyticity_hyp : polynomial_combination_analyticity)
    (hSI : analytic_identity_on_upper_half_plane) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complex_differentiability_on_positive_definite (F s) ∧ ContinuousOn (F s) (positive_definite_imaginary_set g)) :
    (evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F).IsPrime := by
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ ℚ) ∈ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F := htop ▸ Submodule.mem_top
    have := (ideal_membership_iff_vanishing_gaussian_theta_transformations_2 F 1).1 h1 _ (imaginary_diagonal_has_property g)
    simp at this
  · by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨τ₀, h_tau0_nonneg, prod_monic⟩ := nonideal_membership_gives_nonvanishing F hQ
    refine hP (vanishing_near_implies_ideal_membership analyticity_hyp hSI hF P h_tau0_nonneg ?_)
    filter_upwards [nonvanishing_eventually_near_zero analyticity_hyp hF Q h_tau0_nonneg prod_monic, self_mem_nhdsWithin] with τ hτ h_tau_in_s
    have := (ideal_membership_iff_vanishing_gaussian_theta_transformations_2 F (P * Q)).1 hPQ τ h_tau_in_s
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hτ

private theorem nonvanishing_set_dense_in_domain (analyticity_hyp : polynomial_combination_analyticity)
    (hSI : analytic_identity_on_upper_half_plane) {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complex_differentiability_on_positive_definite (F s) ∧ ContinuousOn (F s) (positive_definite_imaginary_set g))
    (Q : MvPolynomial σ ℚ) (hQ : Q ∉ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : symmetric_positive_definite_complex_matrix τ) :
    τ ∈ closure {τ' | symmetric_positive_definite_complex_matrix τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := by
  by_contra nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  rw [mem_closure_iff_nhds] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  push Not at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨t, ht, hempty⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  refine hQ (vanishing_near_implies_ideal_membership analyticity_hyp hSI hF Q hτ ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with τ' h1 h2
  by_contra h3
  have : τ' ∈ t ∩ {τ' | symmetric_positive_definite_complex_matrix τ' ∧ aeval (fun s => F s τ') Q ≠ 0} := ⟨h1, h2, h3⟩
  rw [hempty] at this
  exact this

private theorem integral_extension_gives_continuous_quotient [Finite σ] (h_div_analytic : division_of_analytic_functions)
    {F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ s, complex_differentiability_on_positive_definite (F s) ∧ ContinuousOn (F s) (positive_definite_imaginary_set g))
    (hprime : (evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F).IsPrime) (P Q : MvPolynomial σ ℚ)
    (hQ : Q ∉ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F)
      (algebraMap (MvPolynomial σ ℚ ⧸ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F)
          (FractionRing (MvPolynomial σ ℚ ⧸ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F))
          (Ideal.Quotient.mk _ P) /
        algebraMap (MvPolynomial σ ℚ ⧸ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F)
          (FractionRing (MvPolynomial σ ℚ ⧸ evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F))
          (Ideal.Quotient.mk _ Q))) :
    ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | symmetric_positive_definite_complex_matrix τ} ∧ ∀ τ, symmetric_positive_definite_complex_matrix τ →
      aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P := by
  have := hprime
  set I := evaluation_kernel_ideal_extended_evaluation_vanishing_ideal F
  set K := FractionRing (MvPolynomial σ ℚ ⧸ I)
  set φ : MvPolynomial σ ℚ →+* K :=
    (algebraMap (MvPolynomial σ ℚ ⧸ I) K).comp (Ideal.Quotient.mk I) with hφ
  obtain ⟨p, pm_intertwining_2, hp⟩ := hint
  obtain ⟨p₀, hp₀⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
  obtain ⟨block_projection_clm, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, -, h_nat_degree_bound_3⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts p |>.2 ⟨p₀, hp₀⟩) pm_intertwining_2
  have hpL : block_projection_clm.eval₂ φ (φ P / φ Q) = 0 := by
    rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, Polynomial.eval₂_map] at hp
    exact hp
  have existence_of_differentiable_determinant_function : ∀ R, φ R = 0 → R ∈ I := fun R hR => by
    rw [hφ, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.1 hR
  have h_rat_in_o : φ Q ≠ 0 := fun h => hQ (existence_of_differentiable_determinant_function Q h)
  have hrel : (block_projection_clm.scaleRoots Q).eval P ∈ I := by
    apply existence_of_differentiable_determinant_function
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ P) h_rat_in_o, Polynomial.scaleRoots_eval₂_mul,
      hpL, mul_zero]
  have bounded_integral_power_and_root : ∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (fun s => F s τ) Q ≠ 0 →
      block_projection_clm.eval₂ (aeval (fun s => F s τ)).toRingHom
        (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0 := by
    intro τ hτ algebra_map_in_graded_ideal
    set ψ : MvPolynomial σ ℚ →+* ℂ := (aeval (fun s => F s τ)).toRingHom with hψ
    have h0 : ψ ((block_projection_clm.scaleRoots Q).eval P) = 0 := (ideal_membership_iff_vanishing_gaussian_theta_transformations_2 F _).1 hrel τ hτ
    have psi_q_ne_zero : ψ Q ≠ 0 := algebra_map_in_graded_ideal
    rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (ψ P) psi_q_ne_zero,
      Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ psi_q_ne_zero)
  obtain ⟨τ₀, h_tau0_nonneg, prod_monic⟩ := nonideal_membership_gives_nonvanishing F hQ
  obtain ⟨v, ratio_le_sum_cross, h_zmod2⟩ := h_div_analytic g σ F hF (MvPolynomial.map (algebraMap ℚ ℂ) P)
    (MvPolynomial.map (algebraMap ℚ ℂ) Q) (block_projection_clm.map (MvPolynomial.map (algebraMap ℚ ℂ)))
    (h_nat_degree_bound_3.map _) ⟨τ₀, h_tau0_nonneg, by rwa [aeval_map_algebraMap]⟩ (fun τ hτ algebra_map_in_graded_ideal => by
      rw [aeval_map_algebraMap] at algebra_map_in_graded_ideal
      rw [Polynomial.map_map, Polynomial.eval_map, aeval_map_algebraMap, aeval_map_algebraMap]
      convert bounded_integral_power_and_root τ hτ algebra_map_in_graded_ideal using 2
      ext <;> simp)
  refine ⟨v, ratio_le_sum_cross, fun τ hτ => ?_⟩
  simpa only [aeval_map_algebraMap] using h_zmod2 τ hτ

private theorem weighted_homogeneous_component_monomial_gaussian_theta_transformations_2 {α R : Type} [CommSemiring R]
    (w : α → ℕ) (m : ℕ) (d : α →₀ ℕ) (c : R) :
    weightedHomogeneousComponent w m (monomial d c) =
      if Finsupp.weight w d = m then monomial d c else 0 := by
  classical
  ext d'
  rw [coeff_weightedHomogeneousComponent, apply_ite (fun p : MvPolynomial α R => p.coeff d')]
  by_cases hd : d = d' <;> split_ifs <;> simp_all [coeff_monomial]

private theorem weight_map_domain_formula {α β : Type} (ρ : α → β) (w : β → ℕ) (d : α →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain ρ d) = Finsupp.weight (w ∘ ρ) d := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index] <;> simp [add_mul]

private theorem rename_commutes_with_weighted_homogeneous_component {α β : Type} (ρ : α → β) (w : α → ℕ)
    (w' : β → ℕ) (hw : ∀ a, w' (ρ a) = w a) (m : ℕ) (P : MvPolynomial α ℚ) :
    rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) (weightedHomogeneousComponent w m P)) =
      weightedHomogeneousComponent w' m (rename ρ (MvPolynomial.map (algebraMap ℚ ℂ) P)) := by
  have hw' : w' ∘ ρ = w := funext hw
  refine MvPolynomial.induction_on' P (fun d c => ?_) (fun p q hp hq => ?_)
  · by_cases h : Finsupp.weight w d = m
    · simp [weighted_homogeneous_component_monomial_gaussian_theta_transformations_2, h, weight_map_domain_formula, hw', rename_monomial,
        map_monomial]
    · simp [weighted_homogeneous_component_monomial_gaussian_theta_transformations_2, h, weight_map_domain_formula, hw', rename_monomial,
        map_monomial]
  · simp only [map_add, hp, hq]

variable {M : ℕ}

private theorem sum_elim_extension_identity (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ Empty)) :
    combined_theta_on_sum_type M τ (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      extended_evaluation_map_extended_evaluation_vanishing_ideal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem weight_function_sum_elim_identity (s : derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ Empty)) :
    multiplicity_on_sum_type g M (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) s) =
      extended_weight_function_extended_evaluation_vanishing_ideal g M (Empty.elim : Empty → ℕ) s := by
  rcases s with c | f | e
  · rfl
  · rfl
  · exact e.elim

private theorem weighted_homogeneous_component_in_ideal (h_tau_3 : weighted_homogeneous_components_vanish) (hg : 1 ≤ g)
    (h2 : 2 ∣ M) (hM : 0 < M) (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ Empty)) ℚ)
    (hP : P ∈ extended_evaluation_vanishing_ideal.extended_vanishing_ideal M
      (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ)) (m : ℕ) :
    weightedHomogeneousComponent (extended_weight_function_extended_evaluation_vanishing_ideal g M (Empty.elim : Empty → ℕ)) m P ∈
      extended_evaluation_vanishing_ideal.extended_vanishing_ideal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  have complex_sign_to_zmod2 : ∀ τ (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ Empty)) ℚ),
      aeval (combined_theta_on_sum_type M τ) (rename (Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim))
          (MvPolynomial.map (algebraMap ℚ ℂ) G)) =
        aeval (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M
          (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ) G := by
    intro τ G
    rw [aeval_rename, aeval_map_algebraMap,
      show combined_theta_on_sum_type M τ ∘ Sum.elim Sum.inl (Sum.elim Sum.inr Empty.elim) = _ from
        funext (sum_elim_extension_identity τ)]
  have hP' := (ideal_membership_iff_vanishing_gaussian_theta_transformations_2 _ P).1 hP
  refine (ideal_membership_iff_vanishing_gaussian_theta_transformations_2 _ _).2 fun τ hτ => ?_
  rw [← complex_sign_to_zmod2, rename_commutes_with_weighted_homogeneous_component _ _ _ weight_function_sum_elim_identity]
  exact h_tau_3 g M hg h2 hM _ (fun τ' hτ' => by rw [complex_sign_to_zmod2]; exact hP' τ' hτ') m τ hτ

private theorem evaluation_satisfies_algebraic_and_continuous (all_evals_vanish_4 : frame_function_analyticity)
    (s : derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ Empty)) :
    complex_differentiability_on_positive_definite (extended_evaluation_map_extended_evaluation_vanishing_ideal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s) ∧
      ContinuousOn (extended_evaluation_map_extended_evaluation_vanishing_ideal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s)
        (positive_definite_imaginary_set g) := by
  rcases s with c | f | e
  · exact (all_evals_vanish_4 g M).1 c
  · exact (all_evals_vanish_4 g M).2 f
  · exact e.elim

private theorem frame_element_polynomial_in_ideal {f : Frame g M}
    {q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ)}
    (hq : ∀ τ, symmetric_positive_definite_complex_matrix τ →
      (q.map (aeval (R := ℚ) (theta_series_zero_linear_term M τ)).toRingHom).eval (extended_frame_determinant M τ f) = 0) :
    q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (Sum.inl f))) ∈
      extended_evaluation_vanishing_ideal.extended_vanishing_ideal M (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) := by
  refine (ideal_membership_iff_vanishing_gaussian_theta_transformations_2 _ _).2 fun τ hτ => ?_
  have h := hq τ hτ
  rw [Polynomial.eval_map] at h
  change (aeval (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M
    (Empty.elim : Empty → Matrix (Fin g) (Fin g) ℂ → ℂ) s τ)).toRingHom _ = 0
  rw [Polynomial.hom_eval₂]
  convert h using 2
  · ext <;> simp [extended_evaluation_map_extended_evaluation_vanishing_ideal]
  · simp [extended_evaluation_map_extended_evaluation_vanishing_ideal]

public theorem main_result_instance_gaussian_theta_transformations_2 : seven_step_implication_chain_for_frame_dependence := by
  intro h_frame_nonvanishing_2 h_tau_3 hSI all_evals_vanish_4 analyticity_hyp h_div_analytic g hg
  obtain ⟨M₀, h_continuous_bound, h_m0_bound⟩ := h_frame_nonvanishing_2 g hg
  refine ⟨M₀ * 2, by positivity, fun M hM hdvd => ?_⟩
  have map_dvd_map_2 : M₀ ∣ M := dvd_of_mul_right_dvd hdvd
  have h_dvd_trans_5 : 2 ∣ M := dvd_of_mul_left_dvd hdvd
  have hF := evaluation_satisfies_algebraic_and_continuous (g := g) (M := M) all_evals_vanish_4
  have hprime := ideal_is_prime_gaussian_theta_transformations_2 analyticity_hyp hSI hF
  refine ⟨hprime, fun P hP m => weighted_homogeneous_component_in_ideal h_tau_3 (by omega) h_dvd_trans_5 hM P hP m,
    ?_, fun s => (hF s).2.mono unitary_subset_of_domain,
    fun Q hQ τ hτ => nonvanishing_set_dense_in_domain analyticity_hyp hSI hF Q hQ τ hτ,
    fun P Q hQ hint => integral_extension_gives_continuous_quotient h_div_analytic hF hprime P Q hQ hint⟩
  rintro (f | e)
  · obtain ⟨q, hqm, -, hq⟩ := h_m0_bound M hM map_dvd_map_2 f
    exact ⟨q, hqm, frame_element_polynomial_in_ideal hq⟩
  · exact e.elim

end bounded_height_framework_2.gaussian_theta_transformations
