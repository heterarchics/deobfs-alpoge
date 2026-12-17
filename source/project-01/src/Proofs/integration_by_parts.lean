import Proofs.spectral_sl2_analytic_2
set_option autoImplicit false

open MeasureTheory Complex
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace lie_adjugation_intertwining
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (q : V →L⋆[ℂ] V →L[ℂ] ℂ) {f g : (Fin n → ℂ) → V}
theorem one_2 (P : V →L[ℂ] V) (X : Fin n → ℂ) (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (k : HasCompactSupport f) : Integrable (fun y => q (fderiv ℝ f y X) (P (g y))) ∧
    Integrable (fun y => q (f y) (P (fderiv ℝ g y X))) ∧ ∫ y, q (f y) (P (fderiv ℝ g y X)) = -∫ y, q (fderiv ℝ f y X) (P (g y)) := by
  let B : V →L[ℝ] V →L[ℝ] ℂ := (LinearMap.mk₂ ℝ (fun u v => q u (P v)) (by simp) (fun c u v => by rw [← Complex.coe_smul, map_smulₛₗ]; simp) (by simp)
    fun c u v => by rw [← Complex.coe_smul, map_smul, map_smul]; simp).mkContinuous₂ (‖q‖ * ‖P‖) fun u v =>
      (q.le_opNorm₂ u (P v)).trans ((mul_le_mul_of_nonneg_left (P.le_opNorm v) (by positivity)).trans_eq (by ring))
  have i {u v : (Fin n → ℂ) → V} (curry_pair : Continuous u) (embed_real_vector : Continuous v) (k : HasCompactSupport u) : Integrable fun y => B (u y) (v y) :=
    ((B.continuous.comp curry_pair).clm_apply embed_real_vector).integrable_of_hasCompactSupport (k.mono fun y h z => h (by simp [z]))
  have choice_I2_lower_bound := i ((a.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := X))) b.continuous (k.fderiv_apply ℝ X)
  have choice_alpha_exponential_bound := i a.continuous ((b.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := X))) k
  exact ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, integral_bilinear_fderiv_right_eq_neg_left_of_integrable choice_I2_lower_bound choice_alpha_exponential_bound (i a.continuous b.continuous k) (fun y _ => a.differentiable one_ne_zero y) fun y _ => b.differentiable one_ne_zero y⟩
theorem all {ι : Type} [Fintype ι] (P : ι → V →L[ℂ] V) (s : ∀ i u v, q (P i u) v = q u (P i v)) (X : ι → Fin n → ℂ) (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (k : HasCompactSupport f) :
    ∫ y, q (∑ i, P i (fderiv ℝ f y (X i))) (g y) = -∫ y, q (f y) (∑ i, P i (fderiv ℝ g y (X i))) := by
  simp only [map_sum, ContinuousLinearMap.sum_apply, s]
  rw [integral_finsetSum _ fun i _ => (one_2 q (P i) (X i) a b k).1, integral_finsetSum _ fun i _ => (one_2 q (P i) (X i) a b k).2.1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (neg_eq_iff_eq_neg.2 (one_2 q (P i) (X i) a b k).2.2).symm
theorem from_avg (A B : Fin n → V →L[ℂ] V) (s : ∀ j u v, q (A j u) v = q u (B j v)) (s' : ∀ j u v, q (B j u) v = q u (A j v)) (d : ((Fin n → ℂ) → V) → (Fin n → ℂ) → V)
    (e : ∀ f y, d f y = ∑ j, A j ((1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))) + ∑ j, B j ((1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))))
    (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (k : HasCompactSupport f) : ∫ y, q (d f y) (g y) = -∫ y, q (f y) (d g y) := by
  have e' (f y) : d f y = ∑ i : Fin n ⊕ Fin n, Sum.elim (fun j => (1 / 2 : ℂ) • (A j + B j)) (fun j => (1 / 2 : ℂ) • I • (B j - A j)) i
      (fderiv ℝ f y (Sum.elim (fun j => Pi.single j 1) (fun j => Pi.single j I) i)) := by
    rw [e, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp; module
  simp only [e']
  refine all q _ ?_ _ a b k
  rintro (j | j) u v <;> simp [s, s', map_ofNat] <;> ring
end lie_adjugation_intertwining
theorem integration_by_parts_base_case : integration_by_parts_axiom := fun _ _ _ _ _ G _ _ _ _ a b => lie_adjugation_intertwining.from_avg G.q G.a G.b (fun _ => G.root_of_unity_map _) (fun j u v => (G.root_of_unity_map _ u v).trans (by
  rw [show conjugate_clm (conjugate_clm (eval_composed_with_w_is_zero j)) = eval_composed_with_w_is_zero j from ContinuousLinearMap.ext fun _ => Complex.conj_conj _]; rfl)) G.vec_val_eq_is_prop (fun _ _ => rfl) (a.2.1.of_le (by exact_mod_cast le_top))
    (b.2.1.of_le (by exact_mod_cast le_top)) (.intro a.1 a.2.2)
end ideal_saturation_main_theorems.spectral_sl2_analytic
