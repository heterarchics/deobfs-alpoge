module
public import Proofs.theta_function_analyticity

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ}

private lemma eval2_hom_comp_const_ring_hom_eq_eval2 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P z =
      MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, eval₂_add] at *; rw [hp, hq]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, eval₂_mul, eval₂_X] at *; rw [hp]; simp

private lemma alg_hom_eq_zero_iff_eval2_vanishes {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} (hρ : kernel_equals_evaluation_ideal L i τ M F ρ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    ρ P = 0 ↔ ∀ z, MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  rw [← RingHom.mem_ker, hρ, extended_vanishing_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval2_hom_comp_const_ring_hom_eq_eval2, Pi.zero_apply]

private lemma eval2_continuous_gaussian_theta_transformations_3 (hAn : extended_ideal_properties) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) {L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    Continuous fun z => MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P := by
  have h : (fun z => MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P) =
      fun z => MvPolynomial.eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) (MvPolynomial.map i P) := by
    funext z
    rw [MvPolynomial.eval_map]
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun c => continuousOn_univ.mp (hAn g M τ hτ c).continuousOn)

private lemma eval2_ratio_eventually_eq (hAn : extended_ideal_properties) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {L : Type} [Field L] (i : L →+* ℂ)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (P₀ Q₀ : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P₀ / ρ Q₀) =ᶠ[𝓝 z]
      fun w => MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) P₀ /
        MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) Q₀ := by
  have complex_sign_to_zmod2 : ∀ P w, twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => (1 : ℂ)) P w =
      MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c) P := by
    intro P w
    simp [twisted_polynomial_eval]
  by_cases prod_monic : ρ Q₀ = 0
  · have h0 := (alg_hom_eq_zero_iff_eval2_vanishes hρ Q₀).1 prod_monic
    refine Eventually.of_forall fun z => Eventually.of_forall fun w => ?_
    beta_reduce
    rw [prod_monic, div_zero, h0 w, div_zero]
    unfold twisted_rational_eval
    split_ifs with h
    · obtain ⟨hQ, hk⟩ := h.choose_spec
      have hP : ρ h.choose.1 = 0 := (div_eq_zero_iff.mp hk.symm).resolve_right hQ
      rw [complex_sign_to_zmod2, complex_sign_to_zmod2, (alg_hom_eq_zero_iff_eval2_vanishes hρ _).1 hP w, zero_div]
    · rfl
  · have hrep : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
        ρ PQ.2 ≠ 0 ∧ ρ P₀ / ρ Q₀ = ρ PQ.1 / ρ PQ.2 := ⟨(P₀, Q₀), prod_monic, rfl⟩
    obtain ⟨hQ, hk⟩ := hrep.choose_spec
    have h_shift_degree_eq : ρ (P₀ * hrep.choose.2 - hrep.choose.1 * Q₀) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff prod_monic hQ).mp hk
    have hcz := (alg_hom_eq_zero_iff_eval2_vanishes hρ _).1 h_shift_degree_eq
    have hnot : ∀ Q, ρ Q ≠ 0 → Q ∉ extended_vanishing_ideal L i τ M := by
      intro Q hQ' hmem
      rw [← hρ, RingHom.mem_ker] at hmem
      exact hQ' hmem
    filter_upwards [h_aeval_nonzero g M τ hτ L i _ (hnot _ hQ), h_aeval_nonzero g M τ hτ L i _ (hnot _ prod_monic)]
      with z hz hz₀
    filter_upwards [(eval2_continuous_gaussian_theta_transformations_3 hAn hτ i _).continuousAt.eventually_ne hz,
      (eval2_continuous_gaussian_theta_transformations_3 hAn hτ i _).continuousAt.eventually_ne hz₀] with w hw hw₀
    have e := hcz w
    simp only [eval₂_sub, eval₂_mul] at e
    unfold twisted_rational_eval
    simp only [hrep, ↓reduceDIte, complex_sign_to_zmod2]
    rw [div_eq_div_iff hw hw₀]
    linear_combination -e

private lemma alg_hom_X_nonzero {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (hg : 0 < g) :
    ρ (X (zero_cocycle hM)) ≠ 0 := by
  intro h0
  have hbot : intermediate_field_from_ratio hM ρ = ⊥ := by
    rw [intermediate_field_from_ratio, IntermediateField.adjoin_eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    have k_nonneg_2 : ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M)) = 0 := h0
    simp only [k_nonneg_2, div_zero]
    exact zero_mem _
  have hmem : ((m.coord ⟨0, hg⟩ : intermediate_field_from_ratio hM ρ) : F) ∈ (⊥ : IntermediateField L F) :=
    hbot ▸ (m.coord ⟨0, hg⟩ : intermediate_field_from_ratio hM ρ).2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  have hxa : (m.coord ⟨0, hg⟩ : intermediate_field_from_ratio hM ρ) =
      algebraMap L (intermediate_field_from_ratio hM ρ) a := Subtype.ext ha.symm
  apply m.isTranscendenceBasis.1.transcendental ⟨0, hg⟩
  show IsAlgebraic L ((m.coord ⟨0, hg⟩ : intermediate_field_from_ratio hM ρ))
  rw [hxa]
  exact isAlgebraic_algebraMap a

private lemma alg_hom_ratio_eq_eval_ratio {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (hd : ρ (X (zero_cocycle hM)) ≠ 0) (c b : derivation_rank_kernel_structure g M) :
    ((normalized_evaluation hM ρ c / normalized_evaluation hM ρ b : intermediate_field_from_ratio hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  rw [IntermediateField.coe_div]
  simp only [normalized_evaluation, normalized_evaluation]
  exact div_div_div_cancel_right₀ hd _ _

private lemma jacobian_det_analytic_on_nhd (hAn : extended_ideal_properties) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (b : derivation_rank_kernel_structure g M) (I : Fin g → derivation_rank_kernel_structure g M) :
    AnalyticOnNhd ℂ (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
        (Pi.single k 1)).det) {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} := by
  intro z hz
  have h_p_divides : ∀ j k : Fin g, AnalyticAt ℂ (fun z =>
      fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
        (Pi.single k 1)) z := by
    intro j k
    have hf : AnalyticOnNhd ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b)
        {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} :=
      ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
        ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun _ h => h
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ))).analyticAt _).comp
      (hf.fderiv z hz)
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => h_p_divides (σ j) j)

public theorem main_theorem_public_alias : chain_to_gaussian_theta_transformations_2 := by
  intro hAn h_aeval_nonzero h_intro_var_44 h_density_property field_ext_intro g
  obtain ⟨M₁, hM₁, hD⟩ := h_density_property g
  obtain ⟨M₂, hM₂, hR⟩ := field_ext_intro g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm
  obtain ⟨c, hc, h_remainder_4⟩ :=
    hD M hM (dvd_trans (dvd_mul_right _ _) hdvd) τ hτ L i y hy F ρ hρ m hm
  refine ⟨c, hc, fun b I => ?_⟩
  obtain ⟨J, ideal_existence, h_witness_76⟩ := h_intro_var_44 g M hM τ hτ L i F ρ hρ m
    (fun j => normalized_evaluation hM ρ (I j) / normalized_evaluation hM ρ b)
  have det_bound_divisibility : ∀ᵐ z, (Matrix.of fun j k : Fin g =>
      fderiv ℂ (twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
        (((normalized_evaluation hM ρ (I j) / normalized_evaluation hM ρ b : intermediate_field_from_ratio hM ρ)) : F))
        z (Pi.single k 1)).det =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
          (Pi.single k 1)).det := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      exact Eventually.of_forall fun z => by simp [Matrix.det_isEmpty]
    have hd := alg_hom_X_nonzero hM ρ m hg
    have cubic_diophantine_bound_for_helper_fn : ∀ᵐ z, ∀ j, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
        (((normalized_evaluation hM ρ (I j) / normalized_evaluation hM ρ b : intermediate_field_from_ratio hM ρ)) : F)
          =ᶠ[𝓝 z] fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b := by
      rw [ae_all_iff]
      intro j
      rw [alg_hom_ratio_eq_eval_ratio hM ρ hd]
      simpa using eval2_ratio_eventually_eq hAn h_aeval_nonzero hτ i ρ hρ (X (I j)) (X b)
    filter_upwards [cubic_diophantine_bound_for_helper_fn] with z hz
    congr 1
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv_eq]
  have key : ∀ᵐ z, c * twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
      (((J : intermediate_field_from_ratio hM ρ)) : F) z =
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
          (Pi.single k 1)).det := by
    filter_upwards [h_remainder_4, h_witness_76, det_bound_divisibility] with z h1 h2 h3
    rw [← h3, ← h2, h1, mul_comm]
  refine ⟨J, hR M hM (dvd_trans (dvd_mul_left _ _) hdvd) τ hτ L i y hy F ρ hρ b J
    ⟨fun z => (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
          (Pi.single k 1)).det / c,
      fun z hz => (jacobian_det_analytic_on_nhd hAn hτ b I z hz).div_const, ?_⟩, ideal_existence, key⟩
  filter_upwards [key] with z hz
  rw [← hz, mul_div_cancel_left₀ _ hc]

end bounded_height_framework_2.gaussian_theta_transformations
