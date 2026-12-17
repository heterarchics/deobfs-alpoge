module
public import Proofs.gaussian_theta_height_bound_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma eval2Hom_eq_eval2 {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X', eval₂_mul, eval₂_X]

private lemma eval2_continuous_gaussian_theta_transformations_2 (hAn : extended_ideal_properties) {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P := by
  have hθ : ∀ c, Continuous fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hθ c)

private lemma kernel_of_special_algebra_map {L : Type} [Field L] {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) :
    RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L i τ M (Equiv.refl _) (fun _ => 1) := by
  rw [hρ]
  simp only [extended_vanishing_ideal, evaluation_ideal_gaussian_theta_transformations_4, one_mul, Equiv.refl_apply]

private lemma ratio_approximation_existence (hAn : extended_ideal_properties) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly) (hM : 0 < M)
    {L : Type} [Field L] (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (h0 : ρ (X (zero_cocycle hM)) ≠ 0)
    (c : derivation_rank_kernel_structure g M) :
    ∃ Q : MvPolynomial (derivation_rank_kernel_structure g M) L,
      (Continuous fun z => MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q) ∧
      (∀ᵐ z, MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q ≠ 0) ∧
      ∀ z, MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q ≠ 0 →
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM) ≠ 0 →
        twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
            (ρ (X c) / ρ (X (zero_cocycle hM))) z =
          theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM) := by
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X (zero_cocycle hM)) = ρ PQ.1 / ρ PQ.2 :=
    ⟨(X c, X (zero_cocycle hM)), h0, rfl⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have not_in_vanishing_ideal_2 : hex.choose.2 ∉ extended_vanishing_ideal L i τ M := by
    rw [← hρ]; exact fun h => hQ (RingHom.mem_ker.mp h)
  have hrel : X c * hex.choose.2 - hex.choose.1 * X (zero_cocycle hM) ∈
      extended_vanishing_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    exact (div_eq_div_iff h0 hQ).mp hPQ
  refine ⟨hex.choose.2, eval2_continuous_gaussian_theta_transformations_2 hAn i hτ _, h_aeval_nonzero g M τ hτ L i _ not_in_vanishing_ideal_2,
    fun z hQz h_extra_hyp_6 => ?_⟩
  have hz := congrFun (RingHom.mem_ker.mp hrel) z
  rw [eval2Hom_eq_eval2] at hz
  simp only [eval₂_sub, eval₂_mul, eval₂_X] at hz
  simp only [twisted_rational_eval, hex, ↓reduceDIte]
  simp only [twisted_polynomial_eval, one_mul, Equiv.refl_apply]
  rw [div_eq_div_iff hQz h_extra_hyp_6]
  exact (sub_eq_zero.mp hz).symm

theorem conditional_main_implication : conditional_main_implication_gaussian_theta_transformations_3 := by
  intro field_ext_intro h_last_5 hAn h_aeval_nonzero theta_deriv_indep h_intro_var_44 g
  obtain ⟨M₁, hM₁, hS⟩ := h_last_5 g
  obtain ⟨M₂, hM₂, hI⟩ := theta_deriv_indep g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  have existence_of_differentiable_determinant_function := kernel_of_special_algebra_map hρ
  have hnorm : ∀ c : derivation_rank_kernel_structure g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => by simp
  have hsep := hS M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy F ρ hρ i τ
    (Equiv.refl _) (fun _ => 1) hτ hnorm existence_of_differentiable_determinant_function
  obtain ⟨c, hc⟩ := field_ext_intro g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m hτ hnorm existence_of_differentiable_determinant_function hsep hm
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ r : Fin g → intermediate_field_from_ratio hM ρ, ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
        ((r j : intermediate_field_from_ratio hM ρ) : F)) z (Pi.single k 1)).det = 0 := by
    intro r
    obtain ⟨J, -, left_kernel_of_one_minus_eps⟩ := h_intro_var_44 g M hM τ hτ L i F ρ hρ m r
    filter_upwards [left_kernel_of_one_minus_eps, hc] with z hz hcz
    rw [← hz, hcz, mul_zero]
  by_cases h0 : ρ (X (zero_cocycle hM)) = 0
  · have hg : g = 0 := by
      by_contra hg
      have hbot : intermediate_field_from_ratio hM ρ ≤ ⊥ := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨c, rfl⟩
        have k_nonneg_2 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
        simp only [k_nonneg_2, div_zero, SetLike.mem_coe]
        exact zero_mem _
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1
        (hbot (m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : intermediate_field_from_ratio hM ρ).2)
      apply m.isTranscendenceBasis.1.transcendental ⟨0, Nat.pos_of_ne_zero hg⟩
      have hk : ((m.coord ⟨0, Nat.pos_of_ne_zero hg⟩ : intermediate_field_from_ratio hM ρ)) =
          algebraMap L (intermediate_field_from_ratio hM ρ) a := Subtype.ext ha.symm
      rw [hk]
      exact isAlgebraic_algebraMap a
    have : IsEmpty (Fin g) := by rw [hg]; infer_instance
    obtain ⟨z, -, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) (ae_restrict_of_ae (house_zero_eq_zero_house_function_and_theta_polynomials isEmptyElim))
    simp [Matrix.det_isEmpty] at hz
  have hθ : ∀ c, Continuous fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := fun c =>
    continuous_iff_continuousAt.2 fun z => (hAn g M τ hτ c z (Set.mem_univ z)).continuousAt
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ (zero_cocycle hM) ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    apply h0
    have hX : X (zero_cocycle hM) ∈ RingHom.ker ρ := by
      rw [hρ, extended_vanishing_ideal, RingHom.mem_ker]
      funext z
      rw [eval2Hom_eq_eval2]
      simpa using cubic_diophantine_bound_for_helper_fn z
    exact RingHom.mem_ker.mp hX
  obtain ⟨I, hI⟩ :=
    hI M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ (zero_cocycle hM) z₀ hz₀
  choose Q one_minus_eps_commutes_with_ad one_minus_eps_commutes hQ using fun j => ratio_approximation_existence hAn h_aeval_nonzero hM i hτ hρ h0 (I j)
  have hdc_2 : ContinuousAt (fun z => (Matrix.of fun j k : Fin g => fderiv ℂ
      (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM)) z
        (Pi.single k 1)).det) z₀ := by
    have h_matrix_def : ContinuousAt (fun z => Matrix.of fun j k : Fin g => fderiv ℂ
        (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z (zero_cocycle hM)) z
          (Pi.single k 1)) z₀ :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
        (((hAn g M τ hτ (I j) z₀ (Set.mem_univ _)).fun_div
          (hAn g M τ hτ _ z₀ (Set.mem_univ _)) hz₀).fderiv.continuousAt).clm_apply
          continuousAt_const
    exact continuous_id.matrix_det.continuousAt.comp h_matrix_def
  obtain ⟨U, hU, hUo, h_open_condition⟩ :=
    eventually_nhds_iff.1 (((hθ _).continuousAt.eventually_ne hz₀).and (hdc_2.eventually_ne hI))
  obtain ⟨z, h_mem_u, h_measure_mem, h_eventually_eq_2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hUo.measure_ne_zero volume ⟨z₀, h_open_condition⟩)
    (ae_restrict_of_ae ((house_zero_eq_zero_house_function_and_theta_polynomials fun j => normalized_evaluation hM ρ (I j)).and (ae_all_iff.2 one_minus_eps_commutes)))
  obtain ⟨norm_nonneg_z, hDz⟩ := hU z h_mem_u
  refine hDz (Eq.trans ?_ h_measure_mem)
  congr 1
  ext j k
  simp only [Matrix.of_apply]
  congr 1
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((hθ _).continuousAt.eventually_ne norm_nonneg_z).and
    ((one_minus_eps_commutes_with_ad j).continuousAt.eventually_ne (h_eventually_eq_2 j))] with w hw
  exact (hQ j w hw.2 hw.1).symm

end bounded_height_framework_2.gaussian_theta_transformations
