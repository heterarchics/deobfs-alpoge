import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace implication_j_theorem

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

theorem valuation_point_uniqueness (ad_module_type : evaluation_at_maximal_ideal) {L K : Type} [Field L] [Field K] [Algebra L K]
    {X : auxiliary_polynomial_system_height_bound_transcendence L K} {y : Fin (X.M + 1) → L} {b : Fin (X.M + 1)} (hy : is_special_point_height_valuation_transfer X y) (hb : y b ≠ 0)
    {r : K} {v v' : L} (h : maps_to_approximation_maps X r y v) (h' : maps_to_approximation_maps X r y v') : v = v' := by
  obtain ⟨q, ev, -, hiff⟩ := ad_module_type L K X y b hy hb
  obtain ⟨h1, rfl⟩ := (hiff r v).1 h
  obtain ⟨h2, rfl⟩ := (hiff r v').1 h'
  rfl

theorem homogeneous_aeval_scaling_polynomial_evaluation_smoothness {R S : Type} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    {φ : MvPolynomial (Fin m) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : S) (v : Fin m → S) :
    aeval (fun l => c * v l) φ = c ^ e * aeval v φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    rw [hφ.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (D : Derivation ℂ K K)
    (u : Fin m → K) (P : MvPolynomial (Fin m) ℂ) :
    D (aeval u P) = ∑ l, aeval u (pderiv l P) * D (u l) := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  next p n hp =>
    have h_weierstrass_eval : ∀ x, aeval u (if n = x then p else 0) = if n = x then aeval u p else 0 :=
      fun x => by split_ifs <;> simp
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
      Pi.single_apply]
    simp [h_weierstrass_eval, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf

theorem polynomial_fred_derivative {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (y : Fin m → ℂ) :
    ∃ P' : (Fin m → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => aeval y P) P' y ∧
      ∀ v, P' v = ∑ l, aeval y (pderiv l P) * v l := by
  induction P using MvPolynomial.induction_on
  next a => exact ⟨0, (hasFDerivAt_const a y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => by simp), by simp⟩
  next p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    exact ⟨p' + q', (h1.add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp),
      fun v => by simp [h2, h4, add_mul, Finset.sum_add_distrib]⟩
  next p n hp =>
    obtain ⟨p', h1, h2⟩ := hp
    refine ⟨aeval y p • ContinuousLinearMap.proj n + y n • p', ?_, fun v => ?_⟩
    · exact (h1.fun_mul (hasFDerivAt_apply n y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp)
    · have h_weierstrass_eval : ∀ x, eval y (if n = x then p else 0) = if n = x then eval y p else 0 :=
        fun x => by split_ifs <;> simp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, h2, pderiv_mul, pderiv_X, Pi.single_apply]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp [h_weierstrass_eval, ite_mul]
      ring_nf

theorem polynomial_smooth {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun y : Fin m → ℂ => aeval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const (c := a)
  next p q hp hq => simpa using hp.add hq
  next p n hp => simpa using hp.mul (contDiff_apply ℂ ℂ n)


theorem implicit_function_smoothness (ad_module_type : evaluation_at_maximal_ideal) {K : Type} [Field K] [Algebra ℂ K] {X : auxiliary_polynomial_system_height_bound_transcendence ℂ K} {n : ℕ}
    {b : Fin (X.M + 1)} {D : Fin n → Derivation ℂ K K} {z : Fin n → K} {U : Set (Fin n → ℂ)}
    {W : Set (Fin (X.M + 1) → ℂ)} {ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ} {S : Set (Fin n → ℂ)}
    {r : K} {g : (Fin n → ℂ) → ℂ} (hc : good_parametrization_structure X b D z U W ψ) (hS : IsOpen S) (hSU : S ⊆ U)
    (frame_derivative_formula : ∀ w ∈ S, maps_to_approximation_maps X r (ψ w) (g w)) {kronecker_delta_index : Fin n → ℂ} (hw0 : kronecker_delta_index ∈ S) :
    ContDiffAt ℂ 1 g kronecker_delta_index ∧ ∀ i, maps_to_approximation_maps X (D i r) (ψ kronecker_delta_index) (fderiv ℂ g kronecker_delta_index (Pi.single i 1)) := by
  obtain ⟨h_height_bound_28, corollary_Q, -⟩ := hc.point kronecker_delta_index (hSU hw0)
  obtain ⟨G, H, e, hG, hH, h_alg_indep_apply, hr, -⟩ := frame_derivative_formula kronecker_delta_index hw0
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℂ) → ℂ, F = fun w => aeval (ψ w) G * (aeval (ψ w) H)⁻¹ :=
    ⟨_, rfl⟩
  have is_open_n : IsOpen (S ∩ ψ ⁻¹' {y | aeval y H ≠ 0}) :=
    (hc.smooth.continuousOn.mono hSU).isOpen_inter_preimage hS
      (isOpen_ne_fun (polynomial_smooth H (k := 0)).continuous continuous_const)
  have hloc : g =ᶠ[nhds kronecker_delta_index] F := by
    filter_upwards [is_open_n.mem_nhds ⟨hw0, h_alg_indep_apply⟩] with w hw
    obtain ⟨existence_special_eigenvector, hb, -⟩ := hc.point w (hSU hw.1)
    rw [hF]
    exact valuation_point_uniqueness ad_module_type existence_special_eigenvector (by rw [hb]; exact one_ne_zero) (frame_derivative_formula w hw.1)
      ⟨G, H, e, hG, hH, hw.2, hr, div_eq_mul_inv _ _⟩
  have h_diff_on_ball_3 : ContDiffAt ℂ 1 ψ kronecker_delta_index := hc.smooth.contDiffAt (hc.isOpen.1.mem_nhds (hSU hw0))
  have h_finsupp_weight : HasFDerivAt ψ (fderiv ℂ ψ kronecker_delta_index) kronecker_delta_index := (h_diff_on_ball_3.differentiableAt one_ne_zero).hasFDerivAt
  have hFc : ContDiffAt ℂ 1 F kronecker_delta_index := by
    rw [hF]
    exact ((polynomial_smooth G).comp_contDiffAt kronecker_delta_index h_diff_on_ball_3).mul
      (((polynomial_smooth H).comp_contDiffAt kronecker_delta_index h_diff_on_ball_3).inv h_alg_indep_apply)
  refine ⟨hFc.congr_of_eventuallyEq hloc, fun i => ?_⟩
  obtain ⟨G', h_le_mul_2, h_aeval_fderiv⟩ := polynomial_fred_derivative G (ψ kronecker_delta_index)
  obtain ⟨H', h_fderiv_3, hd_remainder⟩ := polynomial_fred_derivative H (ψ kronecker_delta_index)
  have h_comp_kronecker := h_le_mul_2.comp kronecker_delta_index h_finsupp_weight
  have comp_kronecker_delta := h_fderiv_3.comp kronecker_delta_index h_finsupp_weight
  have hinv := (hasFDerivAt_inv h_alg_indep_apply).comp kronecker_delta_index comp_kronecker_delta
  have h_exists_f_3 := h_comp_kronecker.fun_mul hinv
  set h_pderiv_analytic : Fin (X.M + 1) → ℂ := fderiv ℂ ψ kronecker_delta_index (Pi.single i 1) with hdψ
  have complex_sign_to_zmod2 : fderiv ℂ g kronecker_delta_index (Pi.single i 1) =
      (∑ l, aeval (ψ kronecker_delta_index) (pderiv l G) * h_pderiv_analytic l) * (aeval (ψ kronecker_delta_index) H)⁻¹ + aeval (ψ kronecker_delta_index) G *
        (-((aeval (ψ kronecker_delta_index) H)⁻¹ ^ 2) * ∑ l, aeval (ψ kronecker_delta_index) (pderiv l H) * h_pderiv_analytic l) := by
    have h_strict_fderiv := h_exists_f_3.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun w => by
      rw [hF]; rfl)
    rw [hloc.fderiv_eq, h_strict_fderiv.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_apply, h_aeval_fderiv, hd_remainder, hdψ]
    ring
  obtain ⟨q, ev, -, hiff⟩ := ad_module_type ℂ K X (ψ kronecker_delta_index) b h_height_bound_28 (by rw [corollary_Q]; exact one_ne_zero)
  have hxb := X.x_ne b
  obtain ⟨u, hu⟩ : ∃ u : Fin (X.M + 1) → K, u = fun l => X.x l / X.x b := ⟨_, rfl⟩
  have hxu : (fun l => X.x b * u l) = X.x := by
    funext l; rw [hu]; field_simp
  have hA : aeval X.x G = X.x b ^ e * aeval u G := by
    rw [← homogeneous_aeval_scaling_polynomial_evaluation_smoothness hG, hxu]
  have hB : aeval X.x H = X.x b ^ e * aeval u H := by
    rw [← homogeneous_aeval_scaling_polynomial_evaluation_smoothness hH, hxu]
  have hr' : r = aeval u G * (aeval u H)⁻¹ := by
    rw [hr, hA, hB, mul_div_mul_left _ _ (pow_ne_zero _ hxb), div_eq_mul_inv]
  have hvu : ∀ l, maps_to_approximation_maps X (u l) (ψ kronecker_delta_index) (ψ kronecker_delta_index l) := fun l =>
    ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [corollary_Q],
      by simp [hu], by simp [corollary_Q]⟩
  have h_val_lt_one_12 : ∀ l, maps_to_approximation_maps X (D i (u l)) (ψ kronecker_delta_index) (h_pderiv_analytic l) := fun l => by
    rw [hu]; exact hc.deriv kronecker_delta_index (hSU hw0) i l
  have hvb : maps_to_approximation_maps X (aeval u H)⁻¹ (ψ kronecker_delta_index) (aeval (ψ kronecker_delta_index) H)⁻¹ := by
    refine ⟨MvPolynomial.X b ^ e, H, e, by simpa using (isHomogeneous_X ℂ b).pow e, hH, h_alg_indep_apply, ?_, ?_⟩
    · rw [map_pow, aeval_X, hB, div_mul_cancel_left₀ (pow_ne_zero _ hxb)]
    · simp [corollary_Q]
  choose h_mu_bound_2 evaluation_exists using fun l => (hiff _ _).1 (hvu l)
  choose h_half_dim tendsto_eventually using fun l => (hiff _ _).1 (h_val_lt_one_12 l)
  obtain ⟨hmb, h_iff_direction⟩ := (hiff _ _).1 hvb
  let valuation_subalgebra_well_defined : Fin (X.M + 1) → center_subring q := fun l => ⟨u l, h_mu_bound_2 l⟩
  let dq : Fin (X.M + 1) → center_subring q := fun l => ⟨D i (u l), h_half_dim l⟩
  let geometric_sum_def : center_subring q := ⟨_, hmb⟩
  let E : center_subring q := (∑ l, aeval valuation_subalgebra_well_defined (pderiv l G) * dq l) * geometric_sum_def +
    aeval valuation_subalgebra_well_defined G * (-(geometric_sum_def ^ 2) * ∑ l, aeval valuation_subalgebra_well_defined (pderiv l H) * dq l)
  have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ((aeval valuation_subalgebra_well_defined P : center_subring q) : K) = aeval u P :=
    fun P => comp_aeval_apply valuation_subalgebra_well_defined (center_subring q).val P
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ev (aeval valuation_subalgebra_well_defined P) = aeval (ψ kronecker_delta_index) P := by
    intro P; rw [comp_aeval_apply, show (fun l => ev (valuation_subalgebra_well_defined l)) = ψ kronecker_delta_index from funext evaluation_exists]
  have hE : D i r = (E : K) := by
    rw [hr', Derivation.leibniz, Derivation.leibniz_inv, derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations, derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations]
    simp only [E, smul_eq_mul]
    push_cast [hcoe]
    ring
  refine (hiff _ _).2 ⟨hE ▸ E.2, ?_⟩
  have hsub : (⟨D i r, hE ▸ E.2⟩ : center_subring q) = E := Subtype.ext hE
  rw [hsub, complex_sign_to_zmod2]
  simp only [E, map_add, map_mul, map_neg, map_pow, map_sum, homogeneous_form_eval_diophantine_approximation_main_2]
  rw [h_iff_direction]
  simp only [dq, tendsto_eventually]

end implication_j_theorem

theorem implication_j_theorem : evaluation_implies_differentiation_rule := by
  intro ad_module_type K _ _ X n b D z U W ψ S r g hc hS hSU frame_derivative_formula
  exact ⟨fun w hw => (implication_j_theorem.implicit_function_smoothness ad_module_type hc hS hSU frame_derivative_formula hw).1.contDiffWithinAt,
    fun w hw i => (implication_j_theorem.implicit_function_smoothness ad_module_type hc hS hSU frame_derivative_formula hw).2 i⟩

end bounded_height_framework.schanuel_main
