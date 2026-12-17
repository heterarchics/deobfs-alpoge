import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace derivative_lift_properties

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

section Analysis

variable {N : ℕ}

def poly_fderivative (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) : (Fin N → ℂ) →L[ℂ] ℂ :=
  ∑ l, eval y (pderiv l P) • ContinuousLinearMap.proj l

theorem poly_fderivative_apply (P : MvPolynomial (Fin N) ℂ) (y v : Fin N → ℂ) :
    poly_fderivative P y v = ∑ l, eval y (pderiv l P) * v l := by
  simp [poly_fderivative]

theorem poly_eval_has_fderiv (P : MvPolynomial (Fin N) ℂ) (y : Fin N → ℂ) :
    HasFDerivAt (fun y => eval y P) (poly_fderivative P y) y := by
  induction P using MvPolynomial.induction_on
  next a =>
    have : poly_fderivative (C a) y = 0 := ContinuousLinearMap.ext fun v => by simp [poly_fderivative_apply]
    simpa [this] using hasFDerivAt_const a y
  next p q hp hq =>
    have : poly_fderivative (p + q) y = poly_fderivative p y + poly_fderivative q y := ContinuousLinearMap.ext fun v => by
      simp [poly_fderivative_apply, Finset.sum_add_distrib, add_mul]
    rw [this]
    exact (hp.add hq).congr_of_eventuallyEq (.of_forall fun x => by simp)
  next p k hp =>
    have : poly_fderivative (p * X k) y = eval y p • ContinuousLinearMap.proj k + y k • poly_fderivative p y :=
      ContinuousLinearMap.ext fun v => by
        have e : ∀ l, eval y (pderiv l (p * X k)) =
            (if k = l then eval y p else 0) + y k * eval y (pderiv l p) := by
          intro l
          rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
          split_ifs <;> simp
        simp only [poly_fderivative_apply, e, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    rw [this]
    exact (hp.mul (hasFDerivAt_apply k y)).congr_of_eventuallyEq (.of_forall fun x => by simp)

theorem poly_eval_cont_diff (P : MvPolynomial (Fin N) ℂ) :
    ContDiff ℂ 1 fun y : Fin N → ℂ => eval y P := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const
  next p q hp hq => simpa using hp.add hq
  next p k hp => simpa using hp.mul (contDiff_apply ℂ ℂ k)

theorem fderiv_eval_eval_bivariate {m : ℕ} {Φ : (Fin N → ℂ) → Fin m → ℂ} {x : Fin N → ℂ}
    (h : DifferentiableAt ℂ Φ x) (v : Fin N → ℂ) (k : Fin m) :
    fderiv ℂ Φ x v k = fderiv ℂ (fun x => Φ x k) x v := by
  have := ((hasFDerivAt_apply k (Φ x)).comp x h.hasFDerivAt).fderiv
  change _ = fderiv ℂ ((fun f : Fin m → ℂ => f k) ∘ Φ) x v
  rw [this]
  rfl

theorem lin_map_surjective_of_indep {m : ℕ} (f : (Fin N → ℂ) →L[ℂ] (Fin m → ℂ))
    (h : LinearIndependent ℂ fun k l => f (Pi.single l 1) k) : Function.Surjective f := by
  let A := LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  have hA : A.rank = m := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card, Fintype.card_fin]
    convert h using 1
    ext k l
    simp [A, LinearMap.toMatrix'_apply]
  have : LinearMap.range (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e : (LinearMap.toMatrix' (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ))).mulVecLin =
        (f : (Fin N → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    have hA' := hA
    simp only [A, Matrix.rank] at hA'
    rw [e] at hA'
    rw [Module.finrank_fin_fun]
    exact hA'
  exact LinearMap.range_eq_top.1 this

end Analysis

section Values

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ratio_def (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) (l : Fin (X.M + 1)) : K := X.x l / X.x b

theorem aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {m e : ℕ} {P : MvPolynomial (Fin m) L} (hP : P.IsHomogeneous e)
    (c : K) (f : Fin m → K) : aeval (fun l => c * f l) P = c ^ e * aeval f P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := hP.degree_eq_sum_deg_support hd
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← he]
  ring

theorem derivation_option_polynomial_evaluation {m : ℕ} (D : Derivation L K K) (f : Fin m → K) (P : MvPolynomial (Fin m) L) :
    D (aeval f P) = ∑ l, aeval f (pderiv l P) * D (f l) := by
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  next p k hp =>
    have e : ∀ l, aeval f (pderiv l (p * X k)) =
        (if k = l then aeval f p else 0) + f k * aeval f (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [e, smul_eq_mul, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

variable {X : auxiliary_polynomial_system_height_bound_transcendence L K} {b : Fin (X.M + 1)} {y : Fin (X.M + 1) → L} {q : PrimeSpectrum (X.local_deriv_bound b)}
  {ev : center_subring q →ₐ[L] L}

theorem lift_algebra_map_derivative_lift_properties (c : L) : maps_to_approximation_maps X (algebraMap L K c) y c :=
  ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp, by simp⟩

theorem lift_ratio_at_unit (hb : y b = 1) (l : Fin (X.M + 1)) : maps_to_approximation_maps X (ratio_def X b l) y (y l) :=
  ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hb],
    by simp [ratio_def], by simp [hb]⟩

section set_indicator_representation

variable (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r v, maps_to_approximation_maps X r y v ↔ ∃ h : r ∈ center_subring q, ev ⟨r, h⟩ = v)
include homogeneous_form_eval_diophantine_approximation_main_2

theorem lift_unique_derivative_lift_properties {r : K} {v v' : L} (h1 : maps_to_approximation_maps X r y v) (h2 : maps_to_approximation_maps X r y v') : v = v' := by
  obtain ⟨_, e1⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r v).1 h1
  obtain ⟨_, e2⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r v').1 h2
  exact e1.symm.trans e2

theorem lift_additive_derivative_lift_properties {r s : K} {a c : L} (h1 : maps_to_approximation_maps X r y a) (h2 : maps_to_approximation_maps X s y c) :
    maps_to_approximation_maps X (r + s) y (a + c) := by
  obtain ⟨m1, e1⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r a).1 h1
  obtain ⟨double_poly_map, e2⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 s c).1 h2
  exact (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨add_mem m1 double_poly_map, by rw [← e1, ← e2, ← map_add]; rfl⟩

theorem valuation_mul_compat {r s : K} {a c : L} (h1 : maps_to_approximation_maps X r y a) (h2 : maps_to_approximation_maps X s y c) :
    maps_to_approximation_maps X (r * s) y (a * c) := by
  obtain ⟨m1, e1⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 r a).1 h1
  obtain ⟨double_poly_map, e2⟩ := (homogeneous_form_eval_diophantine_approximation_main_2 s c).1 h2
  exact (homogeneous_form_eval_diophantine_approximation_main_2 _ _).2 ⟨mul_mem m1 double_poly_map, by rw [← e1, ← e2, ← map_mul]; rfl⟩

theorem valuation_finset_sum_compat {ι : Type} (s : Finset ι) (f : ι → K) (g : ι → L)
    (h : ∀ i ∈ s, maps_to_approximation_maps X (f i) y (g i)) : maps_to_approximation_maps X (∑ i ∈ s, f i) y (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lift_algebra_map_derivative_lift_properties (X := X) (y := y) (0 : L)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact lift_additive_derivative_lift_properties homogeneous_form_eval_diophantine_approximation_main_2 (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem aeval_eval_compat (hb : y b = 1) (P : MvPolynomial (Fin (X.M + 1)) L) :
    maps_to_approximation_maps X (aeval (ratio_def X b) P) y (eval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using lift_algebra_map_derivative_lift_properties (X := X) (y := y) a
  next p q hp hq => simpa using lift_additive_derivative_lift_properties homogeneous_form_eval_diophantine_approximation_main_2 hp hq
  next p k hp => simpa using valuation_mul_compat homogeneous_form_eval_diophantine_approximation_main_2 hp (lift_ratio_at_unit hb k)

end set_indicator_representation

end Values

end derivative_lift_properties

theorem derivative_lift_properties : prop_implication_i_schanuel_main := by
  intro equations implicit main_result_279 h_homogeneous_vanishing K _ _ X n b y D z T pred_trace pred_trace_hyp hy hyb h_matrix_identity_2 hz rep_zero_witness hT
  obtain ⟨s, r, G, hdim, hhom, h_cone_admissibility, hloc⟩ := equations K X n pred_trace pred_trace_hyp
  obtain ⟨μ, hind, h, hh, h_deformation⟩ := hloc y hy
  simp only [maps_to_approximation_maps] at hz rep_zero_witness hT
  choose embed_residue_class good_rank_condition bounded_integral_element_conjecture_hypothesis_coercions int_mv_polynomial_eval h_last_component_5 h_coeff_degree_3 h_integral_bound_4 hzeq h_val_bound_6 using hz
  choose digit_pair_map computably_presentable_predicate_closure HD scaled_product_param h_cast_nonneg_2 comp_matrix_eq h_scaled_product h_integrality_5 h_denominator_one using rep_zero_witness
  choose h_theta_vanishing GT number_theoretic_transfer eT subordinate_pair_2 hHT h_transfer_10 h_t_filter_eq h_intro_100 using hT
  let eisenstein_series_bounds_2 : Set (Fin (X.M + 1) → ℂ) := {y' | MvPolynomial.eval y' h ≠ 0 ∧
    (∀ i, MvPolynomial.eval y' (bounded_integral_element_conjecture_hypothesis_coercions i) ≠ 0) ∧ (∀ i l, MvPolynomial.eval y' (HD i l) ≠ 0) ∧
    ∀ t : T, MvPolynomial.eval y' (number_theoretic_transfer t.1 t.2) ≠ 0}
  have h_w_nonneg : IsOpen eisenstein_series_bounds_2 := by
    have c := fun P : MvPolynomial (Fin (X.M + 1)) ℂ => MvPolynomial.continuous_eval P
    simp only [eisenstein_series_bounds_2, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_ne_fun (c h) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_ne_fun (c _) continuous_const).inter
      ((isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
        isOpen_ne_fun (c _) continuous_const).inter
      (isOpen_iInter_of_finite fun t => isOpen_ne_fun (c _) continuous_const)))
  have h_eisenstein_bound : y ∈ eisenstein_series_bounds_2 := ⟨hh, h_integral_bound_4, h_scaled_product, fun t => h_transfer_10 t.1 t.2⟩
  let Φ : Fin (r + 1) → (Fin (X.M + 1) → ℂ) → ℂ :=
    Fin.cons (fun y' => y' b - 1) fun a y' => MvPolynomial.eval y' (G (μ a))
  let F : (Fin (X.M + 1) → ℂ) → Fin (r + 1) → ℂ := fun y' k => Φ k y'
  let ζ : (Fin (X.M + 1) → ℂ) → Fin n → ℂ :=
    fun y' j => MvPolynomial.eval y' (good_rank_condition j) / MvPolynomial.eval y' (bounded_integral_element_conjecture_hypothesis_coercions j)
  have hΦ : ∀ k y', HasFDerivAt (Φ k) ((Fin.cons (ContinuousLinearMap.proj b)
      (fun a => derivative_lift_properties.poly_fderivative (G (μ a)) y') :
        Fin (r + 1) → ((Fin (X.M + 1) → ℂ) →L[ℂ] ℂ)) k) y' := by
    intro k y'
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [Φ] using (hasFDerivAt_apply b y').sub_const 1
    · simpa [Φ] using derivative_lift_properties.poly_eval_has_fderiv (G (μ a)) y'
  have h_cont_diff_10 : ContDiff ℂ 1 F := by
    refine contDiff_pi.2 fun k => ?_
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa [F, Φ] using (contDiff_apply ℂ ℂ b).sub contDiff_const
    · simpa [F, Φ] using derivative_lift_properties.poly_eval_cont_diff (G (μ a))
  have cont_diff_eisenstein : ContDiffOn ℂ 1 ζ eisenstein_series_bounds_2 := contDiffOn_pi.2 fun j =>
    (derivative_lift_properties.poly_eval_cont_diff (good_rank_condition j)).contDiffOn.div
      (derivative_lift_properties.poly_eval_cont_diff (bounded_integral_element_conjecture_hypothesis_coercions j)).contDiffOn fun y' hy' => hy'.2.1 j
  have hF0 : ∀ y', F y' = 0 ↔ y' b = 1 ∧ ∀ a, MvPolynomial.eval y' (G (μ a)) = 0 := by
    intro y'
    simp [F, Φ, funext_iff, Fin.forall_fin_succ, sub_eq_zero]
  have existence_special_eigenvector : ∀ y' ∈ eisenstein_series_bounds_2, F y' = 0 → is_special_point_height_valuation_transfer X y' := by
    intro y' hy' hF
    obtain ⟨hb', hG⟩ := (hF0 y').1 hF
    refine (h_cone_admissibility y').2 ⟨fun h0 => by simp [h0] at hb', fun j => ?_⟩
    have hle : Ideal.span (Set.range fun a => G (μ a)) ≤ RingHom.ker (MvPolynomial.eval y') :=
      Ideal.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hG a)
    have := (RingHom.mem_ker).1 (hle (h_deformation j))
    rw [MvPolynomial.eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hy'.1
  have key : ∀ y' ∈ eisenstein_series_bounds_2, is_special_point_height_valuation_transfer X y' → y' b = 1 → ∀ i, ∃ v : Fin (X.M + 1) → ℂ,
      fderiv ℂ F y' v = 0 ∧ fderiv ℂ ζ y' v = Pi.single i 1 ∧
        ∀ l, maps_to_approximation_maps X (D i (X.x l / X.x b)) y' (v l) := by
    intro y' hy' h_witt_cond hb' i
    obtain ⟨q, ev, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := main_result_279 ℂ K X y' b h_witt_cond (by rw [hb']; exact one_ne_zero)
    have hx : X.x = fun l => X.x b * derivative_lift_properties.ratio_def X b l :=
      funext fun l => (mul_div_cancel₀ _ (X.x_ne b)).symm
    have homogeneous_scaling_identity : ∀ (P : MvPolynomial (Fin (X.M + 1)) ℂ) e, P.IsHomogeneous e →
        MvPolynomial.aeval X.x P =
          X.x b ^ e * MvPolynomial.aeval (derivative_lift_properties.ratio_def X b) P := by
      intro P e hP
      conv_lhs => rw [hx]
      exact derivative_lift_properties.aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hP _ _
    let v : Fin (X.M + 1) → ℂ := fun l =>
      MvPolynomial.eval y' (computably_presentable_predicate_closure i l) / MvPolynomial.eval y' (HD i l)
    have frame_derivative_formula : ∀ l, maps_to_approximation_maps X (D i (derivative_lift_properties.ratio_def X b l)) y' (v l) := fun l =>
      ⟨computably_presentable_predicate_closure i l, HD i l, scaled_product_param i l, h_cast_nonneg_2 i l, comp_matrix_eq i l, by simpa using hy'.2.2.1 i l, h_integrality_5 i l,
        by simp [v]⟩
    have coefficients_realizable_as_mvpolynomials := derivative_lift_properties.aeval_eval_compat homogeneous_form_eval_diophantine_approximation_main_2 hb'
    have hchain : ∀ P, maps_to_approximation_maps X (D i (MvPolynomial.aeval (derivative_lift_properties.ratio_def X b) P)) y'
        (∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l P) * v l) := fun P => by
      rw [derivative_lift_properties.derivation_option_polynomial_evaluation]
      exact derivative_lift_properties.valuation_finset_sum_compat homogeneous_form_eval_diophantine_approximation_main_2 _ _ _ fun l _ =>
        derivative_lift_properties.valuation_mul_compat homogeneous_form_eval_diophantine_approximation_main_2 (coefficients_realizable_as_mvpolynomials _) (frame_derivative_formula l)
    have house_zero_eq_zero_house_function_and_theta_polynomials : maps_to_approximation_maps X (0 : K) y' 0 := by
      simpa using derivative_lift_properties.lift_algebra_map_derivative_lift_properties (X := X) (y := y') (0 : ℂ)
    have ha : ∀ a, ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (G (μ a))) * v l = 0 := by
      intro a
      obtain ⟨e, he⟩ := hhom (μ a)
      have h0 : MvPolynomial.aeval X.x (G (μ a)) = 0 :=
        (h_homogeneous_vanishing K X).1 _ e he fun y'' h_destructured_2 => by
        simpa using ((h_cone_admissibility y'').1 h_destructured_2).2 (μ a)
      have h1 : MvPolynomial.aeval (derivative_lift_properties.ratio_def X b) (G (μ a)) = 0 := by
        rw [homogeneous_scaling_identity _ e he] at h0
        exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (X.x_ne b))
      have := hchain (G (μ a))
      rw [h1, map_zero] at this
      exact derivative_lift_properties.lift_unique_derivative_lift_properties homogeneous_form_eval_diophantine_approximation_main_2 this house_zero_eq_zero_house_function_and_theta_polynomials
    have hvb : v b = 0 := by
      have : derivative_lift_properties.ratio_def X b b = 1 := div_self (X.x_ne b)
      have h2 := frame_derivative_formula b
      rw [this, Derivation.map_one_eq_zero] at h2
      exact derivative_lift_properties.lift_unique_derivative_lift_properties homogeneous_form_eval_diophantine_approximation_main_2 h2 house_zero_eq_zero_house_function_and_theta_polynomials
    have hc : ∀ j, (if i = j then 1 else 0) * MvPolynomial.eval y' (bounded_integral_element_conjecture_hypothesis_coercions j) +
        ζ y' j * ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (bounded_integral_element_conjecture_hypothesis_coercions j)) * v l =
          ∑ l, MvPolynomial.eval y' (MvPolynomial.pderiv l (good_rank_condition j)) * v l := by
      intro j
      have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : maps_to_approximation_maps X (z j) y' (ζ y' j) :=
        ⟨good_rank_condition j, bounded_integral_element_conjecture_hypothesis_coercions j, int_mv_polynomial_eval j, h_last_component_5 j, h_coeff_degree_3 j, by simpa using hy'.2.1 j, hzeq j, by simp [ζ]⟩
      have h_eval_bound_4 : MvPolynomial.aeval (derivative_lift_properties.ratio_def X b) (bounded_integral_element_conjecture_hypothesis_coercions j) ≠ 0 := fun h0 =>
        hy'.2.1 j (derivative_lift_properties.lift_unique_derivative_lift_properties homogeneous_form_eval_diophantine_approximation_main_2 (coefficients_realizable_as_mvpolynomials (bounded_integral_element_conjecture_hypothesis_coercions j)) (h0 ▸ house_zero_eq_zero_house_function_and_theta_polynomials))
      have heq : z j * MvPolynomial.aeval (derivative_lift_properties.ratio_def X b) (bounded_integral_element_conjecture_hypothesis_coercions j) =
          MvPolynomial.aeval (derivative_lift_properties.ratio_def X b) (good_rank_condition j) := by
        rw [hzeq j, homogeneous_scaling_identity _ _ (h_last_component_5 j), homogeneous_scaling_identity _ _ (h_coeff_degree_3 j),
          mul_div_mul_left _ _ (pow_ne_zero _ (X.x_ne b)), div_mul_cancel₀ _ h_eval_bound_4]
      have hδ : maps_to_approximation_maps X (D i (z j)) y' (if i = j then 1 else 0) := by
        rw [h_matrix_identity_2.1 i j]
        split_ifs
        · simpa using derivative_lift_properties.lift_algebra_map_derivative_lift_properties (X := X) (y := y') (1 : ℂ)
        · exact house_zero_eq_zero_house_function_and_theta_polynomials
      have hL := derivative_lift_properties.lift_additive_derivative_lift_properties homogeneous_form_eval_diophantine_approximation_main_2 (derivative_lift_properties.valuation_mul_compat homogeneous_form_eval_diophantine_approximation_main_2 evaluation_degree_bound_weighted_homogeneity_evaluation_integral (hchain (bounded_integral_element_conjecture_hypothesis_coercions j)))
        (derivative_lift_properties.valuation_mul_compat homogeneous_form_eval_diophantine_approximation_main_2 (coefficients_realizable_as_mvpolynomials (bounded_integral_element_conjecture_hypothesis_coercions j)) hδ)
      have hD := congrArg (D i) heq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
      rw [hD] at hL
      have := derivative_lift_properties.lift_unique_derivative_lift_properties homogeneous_form_eval_diophantine_approximation_main_2 hL (hchain (good_rank_condition j))
      linear_combination this
    refine ⟨v, ?_, ?_, frame_derivative_formula⟩
    · have differentiable_on : DifferentiableAt ℂ F y' := h_cont_diff_10.differentiable one_ne_zero y'
      funext k
      rw [derivative_lift_properties.fderiv_eval_eval_bivariate differentiable_on]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y' v = 0
        rw [(hΦ 0 y').fderiv]
        simpa using hvb
      · show fderiv ℂ (Φ a.succ) y' v = 0
        rw [(hΦ _ y').fderiv]
        simpa [derivative_lift_properties.poly_fderivative_apply] using ha a
    · have zeta_m : DifferentiableAt ℂ ζ y' :=
        (cont_diff_eisenstein.differentiableOn one_ne_zero).differentiableAt (h_w_nonneg.mem_nhds hy')
      funext j
      rw [derivative_lift_properties.fderiv_eval_eval_bivariate zeta_m]
      have hd : HasFDerivAt (fun x => ζ x j) (fderiv ℂ (fun x => ζ x j) y') y' :=
        (differentiableAt_pi.1 zeta_m j).hasFDerivAt
      have h1 := hd.mul (derivative_lift_properties.poly_eval_has_fderiv (bounded_integral_element_conjecture_hypothesis_coercions j) y')
      have h2 : HasFDerivAt (fun x => MvPolynomial.eval x (good_rank_condition j))
          (ζ y' j • derivative_lift_properties.poly_fderivative (bounded_integral_element_conjecture_hypothesis_coercions j) y' +
            MvPolynomial.eval y' (bounded_integral_element_conjecture_hypothesis_coercions j) • fderiv ℂ (fun x => ζ x j) y') y' := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [h_w_nonneg.mem_nhds hy'] with x hx
        exact (div_mul_cancel₀ _ (hx.2.1 j)).symm
      have h3 := congrArg (· v) (h2.unique (derivative_lift_properties.poly_eval_has_fderiv (good_rank_condition j) y'))
      simp only [add_apply, smul_apply, smul_eq_mul,
        derivative_lift_properties.poly_fderivative_apply] at h3
      have h4 := hc j
      have hH := hy'.2.1 j
      have h5 : MvPolynomial.eval y' (bounded_integral_element_conjecture_hypothesis_coercions j) *
          (fderiv ℂ (fun x => ζ x j) y' v - if i = j then 1 else 0) = 0 := by
        linear_combination h3 - h4
      rcases mul_eq_zero.1 h5 with h0 | h0
      · exact absurd h0 hH
      rw [sub_eq_zero] at h0
      rw [h0, Pi.single_apply]
      simp [eq_comm]
  have hsurj : Function.Surjective (fderiv ℂ F y) := by
    apply derivative_lift_properties.lin_map_surjective_of_indep
    have hrows : (fun k l => fderiv ℂ F y (Pi.single l 1) k) =
        Fin.cons (fun l => (Pi.single l (1 : ℂ) : Fin (X.M + 1) → ℂ) b)
          (fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))) := by
      funext k l
      rw [derivative_lift_properties.fderiv_eval_eval_bivariate (h_cont_diff_10.differentiable one_ne_zero y)]
      refine Fin.cases ?_ (fun a => ?_) k
      · show fderiv ℂ (Φ 0) y _ = _
        rw [(hΦ 0 y).fderiv]
        simp
      · show fderiv ℂ (Φ a.succ) y _ = _
        rw [(hΦ _ y).fderiv]
        simp [derivative_lift_properties.poly_fderivative_apply, Pi.single_apply]
    rw [hrows, linearIndependent_finCons]
    refine ⟨hind, fun hmem => ?_⟩
    have hE : ∀ u ∈ Submodule.span ℂ
        (Set.range fun a l => MvPolynomial.eval y (MvPolynomial.pderiv l (G (μ a)))),
        ∑ l, u l * y l = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨a, rfl⟩ := hu
        obtain ⟨e, he⟩ := hhom (μ a)
        have := congrArg (MvPolynomial.eval y) he.sum_X_mul_pderiv
        simpa [map_sum, mul_comm, ((h_cone_admissibility y).1 hy).2 (μ a)] using this
      | zero => simp
      | add u w _ _ hu hw => simp [add_mul, Finset.sum_add_distrib, hu, hw]
      | smul c u _ hu => simp [mul_assoc, ← Finset.mul_sum, hu]
    have := hE _ hmem
    simp [Pi.single_apply, hyb] at this
  obtain ⟨U, W, ψ, hU, hW, hy_witness, h_subspace_prop, hψ, h_normal_form, log_height_div⟩ :=
    implicit (X.M + 1) (r + 1) n F ζ y eisenstein_series_bounds_2 (by omega) h_w_nonneg h_eisenstein_bound h_cont_diff_10.contDiffOn cont_diff_eisenstein hsurj
      (fun i => let ⟨v, h1, h2, _⟩ := key y h_eisenstein_bound hy hyb i; ⟨v, h1, h2⟩)
  have point : ∀ w ∈ U, is_special_point_height_valuation_transfer X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W := fun w hw =>
    ⟨existence_special_eigenvector _ (h_subspace_prop (log_height_div w hw).1) (log_height_div w hw).2.1, ((hF0 _).1 (log_height_div w hw).2.1).1, (log_height_div w hw).1⟩
  refine ⟨U, W, ψ, ⟨h_matrix_identity_2, ⟨hU, hW⟩, hψ, point, ?_, ?_, ?_, ?_⟩, hy_witness, ?_⟩
  · intro y' h_y_mem h_witt_cond hb'
    exact h_normal_form y' h_y_mem ((hF0 y').2 ⟨hb', fun a => ((h_cone_admissibility y').1 h_witt_cond).2 _⟩)
  · intro C h_extend_w hC
    have h_set_eq_singleton : {w ∈ U | ψ w ∈ C} = ζ '' (C ∩ {y' | F y' = 0}) := by
      ext w
      constructor
      · rintro ⟨h_intro_91, h_cont_diff_11⟩
        exact ⟨ψ w, ⟨h_cont_diff_11, (log_height_div w h_intro_91).2.1⟩, (log_height_div w h_intro_91).2.2.1⟩
      · rintro ⟨y', ⟨h_in_comp, hF⟩, rfl⟩
        obtain ⟨w, hw, rfl⟩ := h_normal_form y' (h_extend_w h_in_comp) hF
        rw [(log_height_div w hw).2.2.1]
        exact ⟨hw, h_in_comp⟩
    rw [h_set_eq_singleton]
    exact (hC.inter_right (isClosed_eq h_cont_diff_10.continuous continuous_const)).image_of_continuousOn
      (cont_diff_eisenstein.continuousOn.mono fun y' hy' => h_subspace_prop (h_extend_w hy'.1))
  · intro w hw i
    have h1 := congrFun (log_height_div w hw).2.2.1 i
    exact ⟨good_rank_condition i, bounded_integral_element_conjecture_hypothesis_coercions i, int_mv_polynomial_eval i, h_last_component_5 i, h_coeff_degree_3 i, by simpa using (h_subspace_prop (log_height_div w hw).1).2.1 i, hzeq i,
      by rw [← h1]; simp [ζ]⟩
  · intro w hw i l
    obtain ⟨v, h_f, h_v_zeta_eq_one, frame_derivative_formula⟩ := key (ψ w) (h_subspace_prop (log_height_div w hw).1) (point w hw).1 (point w hw).2.1 i
    rw [(log_height_div w hw).2.2.2 (Pi.single i 1) v h_f h_v_zeta_eq_one]
    exact frame_derivative_formula l
  · intro t ht w hw
    exact ⟨_, GT t ht, number_theoretic_transfer t ht, eT t ht, subordinate_pair_2 t ht, hHT t ht,
      by simpa using (h_subspace_prop (log_height_div w hw).1).2.2.2 ⟨t, ht⟩, h_t_filter_eq t ht, rfl⟩

end bounded_height_framework.schanuel_main
