import Proofs.cone_bound_implication_chain

noncomputable section

open Set MeasureTheory intervalIntegral

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.integral_operator_and_ode_map

variable {N R : ℕ}

private theorem continuous_restriction_to_Icc (f : C(Icc (0 : ℝ) 1, ℂ)) :
    Continuous fun s : ℝ => f (projIcc 0 1 zero_le_one s) :=
  f.continuous.comp continuous_projIcc

private def integral_primitive (f : C(Icc (0 : ℝ) 1, ℂ)) : C(Icc (0 : ℝ) 1, ℂ) where
  toFun t := ∫ s in (0 : ℝ)..t, f (projIcc 0 1 zero_le_one s)
  continuous_toFun :=
    (continuous_primitive (fun a b => (continuous_restriction_to_Icc f).intervalIntegrable a b) 0).comp
      continuous_subtype_val

private theorem norm_integral_primitive_le_norm (f : C(Icc (0 : ℝ) 1, ℂ)) : ‖integral_primitive f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
  have h := norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := ‖f‖)
    (f := fun s => f (projIcc 0 1 zero_le_one s)) fun s _ => ContinuousMap.norm_coe_le_norm f _
  have ht : |(t : ℝ) - 0| ≤ 1 := by
    rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  calc ‖integral_primitive f t‖ ≤ ‖f‖ * |(t : ℝ) - 0| := h
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = ‖f‖ := mul_one _

def integral_operator : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun := integral_primitive
      map_add' := fun f g => by
        ext t
        simp only [integral_primitive, ContinuousMap.coe_mk, ContinuousMap.add_apply]
        exact integral_add ((continuous_restriction_to_Icc f).intervalIntegrable _ _)
          ((continuous_restriction_to_Icc g).intervalIntegrable _ _)
      map_smul' := fun a f => by
        ext t
        simp only [integral_primitive, ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        exact integral_smul a _ }
    1 fun f => by simpa using norm_integral_primitive_le_norm f

theorem integral_operator_apply (f : C(Icc (0 : ℝ) 1, ℂ)) (t : Icc (0 : ℝ) 1) :
    integral_operator f t = ∫ s in (0 : ℝ)..t, f (projIcc 0 1 zero_le_one s) :=
  rfl

theorem integral_operator_norm_le_one (f : C(Icc (0 : ℝ) 1, ℂ)) : ‖integral_operator f‖ ≤ ‖f‖ :=
  norm_integral_primitive_le_norm f

theorem mvpolynomial_aeval_first_component (P : MvPolynomial (Fin N) ℂ) (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (t : Icc (0 : ℝ) 1) :
    MvPolynomial.aeval x P t = MvPolynomial.eval (fun l => x l t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

def integral_ode_map (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R)
    (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) : Fin N → C(Icc (0 : ℝ) 1, ℂ) :=
  fun l => ContinuousMap.const _ (p.1 l) + integral_operator (∑ i, p.2 i • MvPolynomial.aeval x (F i l))

theorem integral_ode_map_apply (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R)
    (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (l : Fin N) (t : Icc (0 : ℝ) 1) :
    integral_ode_map F p x l t =
      p.1 l + ∫ s in (0 : ℝ)..t, eval_polynomial_family F (fun m => x m (projIcc 0 1 zero_le_one s)) p.2 l := by
  simp only [integral_ode_map, ContinuousMap.add_apply, ContinuousMap.const_apply, integral_operator_apply, eval_polynomial_family]
  congr 1
  refine integral_congr fun s _ => ?_
  simp [ContinuousMap.sum_apply, mvpolynomial_aeval_first_component]

theorem integral_ode_map_analytic (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ))) :
    AnalyticAt ℂ (fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => integral_ode_map F q.1 q.2) q := by
  rw [analyticAt_pi_iff]
  intro l
  have hy : AnalyticAt ℂ (fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => q.1.1 l) q :=
    (((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.fst ℂ _ _)).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt q
  have hc : ∀ i, AnalyticAt ℂ (fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => q.1.2 i) q :=
    fun i => (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt q
  have hx : ∀ m, AnalyticAt ℂ (fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => q.2 m) q :=
    fun m => ((ContinuousLinearMap.proj m).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt q
  have hconst : (fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) =>
      ContinuousMap.const (Icc (0 : ℝ) 1) (q.1.1 l)) = fun q => q.1.1 l • (1 : C(Icc (0 : ℝ) 1, ℂ)) := by
    funext q; ext t; simp
  have h1 : AnalyticAt ℂ (fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) =>
      ContinuousMap.const (Icc (0 : ℝ) 1) (q.1.1 l)) q := by
    rw [hconst]; exact hy.smul (analyticAt_const (v := (1 : C(Icc (0 : ℝ) 1, ℂ))))
  have h2 : AnalyticAt ℂ (fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) =>
      ∑ i, q.1.2 i • MvPolynomial.aeval q.2 (F i l)) q := by
    have ha : ∀ i, AnalyticAt ℂ (fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) =>
        MvPolynomial.aeval q.2 (F i l)) q := fun i =>
      AnalyticAt.aeval_mvPolynomial (f := fun q : (complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R) × (Fin N → C(Icc (0 : ℝ) 1, ℂ)) => q.2)
        hx (F i l)
    have := Finset.analyticAt_sum Finset.univ fun i _ => (hc i).smul (ha i)
    convert this using 1
    funext q
    simp
  exact h1.add (integral_operator.analyticAt _ |>.comp h2)

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.integral_operator_and_ode_map
