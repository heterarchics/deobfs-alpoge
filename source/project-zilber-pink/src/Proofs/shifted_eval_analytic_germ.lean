import Mathlib
import Proofs.analytic_matrix_cocycle

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_adjoint_and_bilinear_forms.ideal_saturation_main_theorems
open Filter Topology MvPolynomial

variable {n : ℕ} (K : Subfield ℂ) (a : Fin n → ℂ)

abbrev period_domain_seminorm_axiom_bundle (n : ℕ) (K : Subfield ℂ) := FractionRing (MvPolynomial (Fin n) K)

def eval_shifted (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : ℂ := eval₂ K.subtype (fun i => a i + w i) p

def eval_shifted_ring_hom (w : Fin n → ℂ) : MvPolynomial (Fin n) K →+* ℂ := eval₂Hom K.subtype (fun i => a i + w i)

theorem eval_shifted_hom_eq_eval (w : Fin n → ℂ) (p : MvPolynomial (Fin n) K) : eval_shifted_ring_hom K a w p = eval_shifted K a p w := rfl

theorem eval_shifted_zero_eq_aeval (p : MvPolynomial (Fin n) K) : eval_shifted K a p 0 = aeval a p := by
  show eval₂ K.subtype (fun i => a i + 0) p = eval₂ (algebraMap K ℂ) a p
  simp only [add_zero]; rfl

theorem eval_shifted_continuous (p : MvPolynomial (Fin n) K) : Continuous (eval_shifted K a p) := by
  have e : eval_shifted K a p = (fun v => eval v (map K.subtype p)) ∘ (fun w => a + w) := by
    funext w; simp only [Function.comp, eval_map]; rfl
  rw [e]; exact (continuous_eval _).comp (continuous_const.add continuous_id)

theorem eval_shifted_analytic (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : AnalyticAt ℂ (eval_shifted K a p) w := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : eval_shifted K a (C c) = fun _ => (c : ℂ) := funext fun w => by simp [eval_shifted]
    rw [e]; exact analyticAt_const
  | add p q hp hq =>
    have e : eval_shifted K a (p + q) = fun w => eval_shifted K a p w + eval_shifted K a q w := funext fun w => by simp [eval_shifted]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : eval_shifted K a (p * X i) = fun w => eval_shifted K a p w * (a i + w i) := funext fun w => by simp [eval_shifted]
    rw [e]
    exact hp.mul (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt w))

def evaluation_equivariance : MvPolynomial (Fin n) K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => eval_shifted_ring_hom K a w)

theorem germ_hom_eq_germ_of_function (p : MvPolynomial (Fin n) K) : evaluation_equivariance K a p = ((eval_shifted K a p : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := rfl

variable {K a}

theorem algebraic_independent_nonvanishing_analytic_germ_polynomial_evaluation (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : eval_shifted K a p 0 ≠ 0 := by
  rw [eval_shifted_zero_eq_aeval]; intro h; exact hp (hind (by rw [h, map_zero]))

theorem germ_hom_is_unit_for_algebraic_independent (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : IsUnit (evaluation_equivariance K a p) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval_shifted K a p w ≠ 0 := (eval_shifted_continuous K a p).continuousAt.eventually_ne (algebraic_independent_nonvanishing_analytic_germ_polynomial_evaluation hind hp)
  refine isUnit_iff_exists_inv.2 ⟨((fun w => (eval_shifted K a p w)⁻¹ : (Fin n → ℂ) → ℂ) : Germ _ ℂ), ?_⟩
  rw [germ_hom_eq_germ_of_function, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with w hw
  simp [hw]

def spec (hind : AlgebraicIndependent K a) : period_domain_seminorm_axiom_bundle n K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) K)) (g := evaluation_equivariance K a)
    fun y => germ_hom_is_unit_for_algebraic_independent hind (nonZeroDivisors.ne_zero y.2)

theorem spec_eq_eval_on_algebraMap (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    spec hind (algebraMap _ _ p) = evaluation_equivariance K a p := IsLocalization.lift_eq _ _

def min_gap_nnreal (hind : AlgebraicIndependent K a) : period_domain_seminorm_axiom_bundle n K →+* ℂ :=
  (IntermediateField.val _).toRingHom.comp hind.aevalEquivField.toRingEquiv.toRingHom

theorem ring_hom_to_complex_eq_aeval (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    min_gap_nnreal hind (algebraMap _ _ p) = aeval a p := hind.aevalEquivField_algebraMap_apply_coe p

theorem rep (hind : AlgebraicIndependent K a) (t : period_domain_seminorm_axiom_bundle n K) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = min_gap_nnreal hind t ∧ spec hind t = ↑f := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) t
  have hs : (s : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have h0 := algebraic_independent_nonvanishing_analytic_germ_polynomial_evaluation hind hs
  have homogeneous_form_eval_diophantine_approximation_main_2 := (eval_shifted_continuous K a s).continuousAt.eventually_ne h0
  have key := IsLocalization.mk'_spec (period_domain_seminorm_axiom_bundle n K) p s
  refine ⟨fun w => eval_shifted K a p w / eval_shifted K a s w, (eval_shifted_analytic K a p 0).div (eval_shifted_analytic K a s 0) h0, ?_, ?_⟩
  · have h1 := congrArg (min_gap_nnreal hind) key
    rw [map_mul, ring_hom_to_complex_eq_aeval, ring_hom_to_complex_eq_aeval] at h1
    show eval_shifted K a p 0 / eval_shifted K a s 0 = _
    rw [eval_shifted_zero_eq_aeval] at h0 ⊢; rw [eval_shifted_zero_eq_aeval]
    exact (eq_div_of_mul_eq h0 h1).symm
  · have h1 := congrArg (spec hind) key
    rw [map_mul, spec_eq_eval_on_algebraMap, spec_eq_eval_on_algebraMap] at h1
    have h2 : ((fun w => eval_shifted K a p w / eval_shifted K a s w : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * evaluation_equivariance K a s = evaluation_equivariance K a p := by
      rw [germ_hom_eq_germ_of_function, germ_hom_eq_germ_of_function, ← Germ.coe_mul, Germ.coe_eq]
      filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with w hw
      simp [hw]
    exact (germ_hom_is_unit_for_algebraic_independent hind hs).mul_left_inj.1 (h1.trans h2.symm)

theorem spec_comp_algebraMap_eq (hind : AlgebraicIndependent K a) :
    (spec hind).comp (algebraMap (MvPolynomial (Fin n) K) (period_domain_seminorm_axiom_bundle n K)) = evaluation_equivariance K a := IsLocalization.lift_comp _

variable (K a) in
def height_realization_at_t (y : (Fin n → ℂ) → ℂ) : Polynomial (MvPolynomial (Fin n) K) →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => (Polynomial.evalRingHom (y w)).comp (Polynomial.mapRingHom (eval_shifted_ring_hom K a w)))

theorem eval2_eq_germ_ring_hom (y : (Fin n → ℂ) → ℂ) :
    Polynomial.eval₂RingHom (evaluation_equivariance K a) (y : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = height_realization_at_t K a y := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    show ((fun w => eval_shifted_ring_hom K a w c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (eval_shifted_ring_hom K a w) (Polynomial.C c)) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    show ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (eval_shifted_ring_hom K a w) Polynomial.X) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp

theorem analytic_extension_preserves_relations (valuation_compat_2 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set) {κ : Type} [Fintype κ] (x : κ → ℂ) (j : Fin n → κ) (ha : ∀ i, x (j i) = a i)
    (hind : AlgebraicIndependent K a)
    (halg : ∀ k, ∃ P : Polynomial (period_domain_seminorm_axiom_bundle n K), P ≠ 0 ∧ P.eval₂ (min_gap_nnreal hind) (x k) = 0) :
    ∃ Y : (Fin n → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
      (∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Y w (j i) = x (j i) + w i) ∧
      ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 →
        ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval₂ K.subtype (Y w) P = 0 := by
  classical
  letI : Algebra (period_domain_seminorm_axiom_bundle n K) ℂ := (min_gap_nnreal hind).toAlgebra
  have h_alg_map_eq_4 : algebraMap (period_domain_seminorm_axiom_bundle n K) ℂ = min_gap_nnreal hind := rfl
  haveI : CharZero (period_domain_seminorm_axiom_bundle n K) := RingHom.charZero (min_gap_nnreal hind)
  have hint : ∀ k, IsIntegral (period_domain_seminorm_axiom_bundle n K) (x k) := fun k => by
    obtain ⟨P, hP, h⟩ := halg k
    exact IsAlgebraic.isIntegral (show IsAlgebraic (period_domain_seminorm_axiom_bundle n K) (x k) from ⟨P, hP, by rw [Polynomial.aeval_def]; exact h⟩)
  set E := IntermediateField.adjoin (period_domain_seminorm_axiom_bundle n K) (Set.range x) with hE
  haveI : FiniteDimensional (period_domain_seminorm_axiom_bundle n K) E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨k, rfl⟩; exact hint k)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (period_domain_seminorm_axiom_bundle n K) E
  set α' : ℂ := (α : ℂ) with hα'
  have h_delta_in_span : IsIntegral (period_domain_seminorm_axiom_bundle n K) α := IsIntegral.of_finite (period_domain_seminorm_axiom_bundle n K) α
  have alpha_eq_zero : IsIntegral (period_domain_seminorm_axiom_bundle n K) α' := h_delta_in_span.map (IntermediateField.val E)
  have hR : ∀ k, ∃ finite_generation_bound : Polynomial (period_domain_seminorm_axiom_bundle n K), Polynomial.aeval α' finite_generation_bound = x k := by
    intro k
    have hk : (⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ : E) ∈
        IntermediateField.adjoin (period_domain_seminorm_axiom_bundle n K) ({α} : Set E) := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      h_delta_in_span.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨finite_generation_bound, h_intro_var_66⟩ := hk
    refine ⟨finite_generation_bound, ?_⟩
    have h2 := congrArg (fun z : E => (z : ℂ)) h_intro_var_66
    simp only at h2
    rw [← h2]
    exact Polynomial.aeval_algHom_apply (IntermediateField.val E) α finite_generation_bound
  choose R hR using hR
  set m := minpoly (period_domain_seminorm_axiom_bundle n K) α' with hm
  have hsep : m.Separable := (minpoly.irreducible alpha_eq_zero).separable
  have house_bound : Polynomial.aeval α' m = 0 := minpoly.aeval _ _
  have hdm : Polynomial.aeval α' (Polynomial.derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero house_bound
  obtain ⟨b, bm_def, main_result_assembled_ultrametric_germ_davenport⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin n) K)) m
  set right_mul_end := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) K)) m with h_abs_m_eq
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero bm_def
  have h_base_param_eq : right_mul_end.map (algebraMap _ (period_domain_seminorm_axiom_bundle n K)) = Polynomial.C (algebraMap _ (period_domain_seminorm_axiom_bundle n K) b) * m := by
    rw [main_result_assembled_ultrametric_germ_davenport, ← algebraMap_smul (period_domain_seminorm_axiom_bundle n K) b m, Polynomial.smul_eq_C_mul]
  let sh : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom (MvPolynomial.C.comp K.subtype) fun i => MvPolynomial.C (a i) + MvPolynomial.X i
  have h_approx_cond_3 : ∀ w, (MvPolynomial.eval w).comp sh = eval_shifted_ring_hom K a w := by
    intro w
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [sh, eval_shifted_ring_hom]
    · simp [sh, eval_shifted_ring_hom]
  set mt := right_mul_end.map sh with hmt
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ w y, matrix_quadratic_form_bounds.good_uniformization_hypotheses.eval_mod_p mt w y = (right_mul_end.map (eval_shifted_ring_hom K a w)).eval y := by
    intro w y; simp only [matrix_quadratic_form_bounds.good_uniformization_hypotheses.eval_mod_p, hmt, Polynomial.map_map, h_approx_cond_3]
  have h_val_bound_10 : eval_shifted_ring_hom K a 0 = (min_gap_nnreal hind).comp (algebraMap (MvPolynomial (Fin n) K) (period_domain_seminorm_axiom_bundle n K)) := by
    refine RingHom.ext fun p => ?_
    rw [eval_shifted_hom_eq_eval, eval_shifted_zero_eq_aeval, RingHom.comp_apply, ring_hom_to_complex_eq_aeval]
  have h_map_ne_bot : right_mul_end.map (eval_shifted_ring_hom K a 0) = Polynomial.C (min_gap_nnreal hind (algebraMap _ _ b)) * m.map (min_gap_nnreal hind) := by
    rw [h_val_bound_10, ← Polynomial.map_map, h_base_param_eq, Polynomial.map_mul, Polynomial.map_C]
  have h_energy_ne_zero : min_gap_nnreal hind (algebraMap _ (period_domain_seminorm_axiom_bundle n K) b) ≠ 0 := by
    rw [ring_hom_to_complex_eq_aeval]; intro h; exact corollary_Q (hind (by rw [h, map_zero]))
  have h_c0_ne_zero_2 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eval_mod_p mt 0 α' = 0 := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, h_map_ne_bot, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← h_alg_map_eq_4,
      ← Polynomial.aeval_def, house_bound, mul_zero]
  have eval_nonzero_7 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eval_mod_p (Polynomial.derivative mt) 0 α' ≠ 0 := by
    have e : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eval_mod_p (Polynomial.derivative mt) 0 α' = (Polynomial.derivative (right_mul_end.map (eval_shifted_ring_hom K a 0))).eval α' := by
      simp only [matrix_quadratic_form_bounds.good_uniformization_hypotheses.eval_mod_p, hmt, Polynomial.derivative_map, Polynomial.map_map, h_approx_cond_3]
    rw [e, h_map_ne_bot, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map, ← h_alg_map_eq_4, ← Polynomial.aeval_def]
    exact mul_ne_zero h_energy_ne_zero hdm
  obtain ⟨y, choose_bound, hy0, h_eventually_dual_zero, -⟩ := valuation_compat_2 (Fin n) mt 0 α' h_c0_ne_zero_2 eval_nonzero_7
  set def_family_of_subgroups := Polynomial.eval₂RingHom (spec hind) ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) with hSP
  have antisym_form_zero : def_family_of_subgroups m = 0 := by
    have h1 : def_family_of_subgroups (right_mul_end.map (algebraMap _ (period_domain_seminorm_axiom_bundle n K))) = height_realization_at_t K a y right_mul_end := by
      rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, spec_comp_algebraMap_eq, ← Polynomial.coe_eval₂RingHom,
        eval2_eq_germ_ring_hom]
    have h2 : height_realization_at_t K a y right_mul_end = 0 := by
      show ((fun w => (right_mul_end.map (eval_shifted_ring_hom K a w)).eval (y w) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 0
      rw [← Germ.coe_zero, Germ.coe_eq]
      filter_upwards [h_eventually_dual_zero] with w hw
      rw [homogeneous_form_eval_diophantine_approximation_main_2] at hw; simpa using hw
    have h4 : def_family_of_subgroups (Polynomial.C (algebraMap _ (period_domain_seminorm_axiom_bundle n K) b)) * def_family_of_subgroups m = 0 := by rw [← map_mul, ← h_base_param_eq, h1, h2]
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, spec_eq_eval_on_algebraMap, ← Polynomial.coe_eval₂RingHom, ← hSP] at h4
    exact (germ_hom_is_unit_for_algebraic_independent hind corollary_Q).mul_right_eq_zero.1 h4
  have key : ∀ G : Polynomial (period_domain_seminorm_axiom_bundle n K), Polynomial.aeval α' G = 0 → def_family_of_subgroups G = 0 := by
    intro G hG
    obtain ⟨H, rfl⟩ := minpoly.dvd (period_domain_seminorm_axiom_bundle n K) α' hG
    rw [map_mul, antisym_form_zero, zero_mul]
  choose f bound_exists rational_in_zmultiples_implies_zero bilinear_form_sub_left using rep hind
  let Y : (Fin n → ℂ) → κ → ℂ := fun w k =>
    ∑ i ∈ Finset.range ((R k).natDegree + 1), f ((R k).coeff i) w * y w ^ i
  have h_w_exists : ∀ k, AnalyticAt ℂ (fun w => Y w k) 0 := fun k => by
    have h := Finset.analyticAt_sum (Finset.range ((R k).natDegree + 1))
      (fun i _ => (bound_exists ((R k).coeff i)).mul (choose_bound.pow i))
    convert h using 1
    funext w
    simp [Y, Finset.sum_apply]
  have log_height_nonneg_2 : Y 0 = x := by
    funext k
    simp only [Y, rational_in_zmultiples_implies_zero, hy0]
    rw [← hR k, Polynomial.aeval_def, h_alg_map_eq_4, Polynomial.eval₂_eq_sum_range]
  have h_residual_2 : ∀ k, ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = def_family_of_subgroups (R k) := by
    intro k
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have e : (fun w => Y w k) = ∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i) := by
      funext w; simp [Y, Finset.sum_apply]
    calc ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i)) := by
          rw [e]; rfl
      _ = ∑ i ∈ Finset.range ((R k).natDegree + 1), Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (f ((R k).coeff i)) *
            Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) y ^ i := by simp only [map_sum, map_mul, map_pow]
      _ = _ := by simp only [bilinear_form_sub_left]; rfl
  have h_sum_elim_eq : ∀ P : MvPolynomial κ K, (fun w => eval₂ K.subtype (Y w) P) =
      eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) (fun k w => Y w k) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => funext w; simp
    | add p q hp hq => rw [eval₂_add, ← hp, ← hq]; funext w; simp [eval₂_add]
    | mul_X p k hp => rw [eval₂_mul, eval₂_X, ← hp]; funext w; simp [eval₂_mul]
  set φ : K →+* Polynomial (period_domain_seminorm_axiom_bundle n K) :=
    (Polynomial.C).comp ((algebraMap (MvPolynomial (Fin n) K) (period_domain_seminorm_axiom_bundle n K)).comp MvPolynomial.C) with hφ
  have hrel : ∀ P : MvPolynomial κ K, ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = def_family_of_subgroups (eval₂ φ R P) := by
    intro P
    have e1 : (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))).comp ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) =
        def_family_of_subgroups.comp φ := by
      ext1 c
      show ((fun _ => (c : ℂ) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = def_family_of_subgroups (φ c)
      rw [hφ, hSP]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, spec_eq_eval_on_algebraMap, germ_hom_eq_germ_of_function]
      congr 1
      funext w
      simp [eval_shifted]
    have e2 : (⇑(Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) ∘ fun k w => Y w k) = ⇑def_family_of_subgroups ∘ R := funext h_residual_2
    calc ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype)
            (fun k w => Y w k) P) := by rw [← h_sum_elim_eq]; rfl
      _ = _ := by rw [MvPolynomial.eval₂_comp_left, e1, e2, ← MvPolynomial.eval₂_comp_left]
  refine ⟨Y, h_w_exists, log_height_nonneg_2, fun i => ?_, fun P hP => ?_⟩
  · have hG : Polynomial.aeval α' (R (j i) - Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (period_domain_seminorm_axiom_bundle n K) (MvPolynomial.X i))) = 0 := by
      rw [map_sub, hR, Polynomial.aeval_C, h_alg_map_eq_4, ring_hom_to_complex_eq_aeval, aeval_X, ha, sub_self]
    have h1 := key _ hG
    rw [map_sub, sub_eq_zero, ← h_residual_2, hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, spec_eq_eval_on_algebraMap, germ_hom_eq_germ_of_function,
      Germ.coe_eq] at h1
    filter_upwards [h1] with w hw
    rw [hw]; simp [eval_shifted, ha]
  · have hG : Polynomial.aeval α' (eval₂ φ R P) = 0 := by
      have e := MvPolynomial.eval₂_comp_left (Polynomial.aeval α').toRingHom φ R P
      have e1 : (Polynomial.aeval α').toRingHom.comp φ = K.subtype := by
        ext1 c
        show Polynomial.aeval α' (φ c) = (c : ℂ)
        rw [hφ, RingHom.comp_apply, RingHom.comp_apply, Polynomial.aeval_C, h_alg_map_eq_4, ring_hom_to_complex_eq_aeval, MvPolynomial.aeval_C]
        rfl
      have e2 : (⇑(Polynomial.aeval α').toRingHom ∘ R) = x := funext hR
      rw [e1, e2] at e
      exact e.trans hP
    have h1 := key _ hG
    rw [← hrel, ← Germ.coe_zero, Germ.coe_eq] at h1
    exact h1

end theta_series_lie_algebra.lie_adjoint_and_bilinear_forms.ideal_saturation_main_theorems
