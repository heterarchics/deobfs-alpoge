import Proofs.homogeneous_form_derivations
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology

namespace derivation_frame_existence.spectral_sl2_analytic
namespace height_bound_thue_siegel
variable {n : ℕ}

theorem completion_additive (p q : hermitian_complex_structure n) (α : Fin n →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp

theorem one_2 (G : hermitian_complex_structure n) : subst 1 G = G := by
  have : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) * X j : Fin n → hermitian_complex_structure n) = X := funext fun i => by
    rw [Finset.sum_eq_single i (fun j _ h => by rw [Matrix.one_apply_ne h.symm, map_zero, zero_mul]) (by simp), Matrix.one_apply_eq, map_one, one_mul]
  rw [subst, this, aeval_X_left_apply]

theorem padic_alg_cl_nat_cast {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial.map φ (subst g F) = subst (g.map φ) (MvPolynomial.map φ F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X, map_sum, map_C, Matrix.map_apply]

theorem height_aeval_T (G : hermitian_complex_structure n) (α : Fin n →₀ ℕ) : ∃ Q : MvPolynomial (Fin n × Fin n) ℂ, ∀ g : Matrix (Fin n) (Fin n) ℂ,
    (subst g G).coeff α = eval (fun p => g p.1 p.2) Q := by
  refine ⟨(subst (Matrix.of fun i j => X (i, j)) (MvPolynomial.map C G)).coeff α, fun g => ?_⟩
  have e := padic_alg_cl_nat_cast (eval fun p : Fin n × Fin n => g p.1 p.2) (Matrix.of fun i j => X (i, j)) (MvPolynomial.map C G)
  have e1 : (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) ℂ)).map (eval fun p => g p.1 p.2) = g := by
    ext i j
    simp
  have e2 : (eval fun p : Fin n × Fin n => g p.1 p.2).comp C = RingHom.id ℂ := RingHom.ext fun a => eval_C a
  rw [← coeff_map, e, e1, MvPolynomial.map_map, e2, MvPolynomial.map_id]

theorem dehomogenization (L : hermitian_complex_structure n →ₗ[ℂ] hermitian_complex_structure n) {s : Finset (Fin n →₀ ℕ)} {F : hermitian_complex_structure n} (h : F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ)) (α : Fin n →₀ ℕ) :
    (L F).coeff α = ∑ β ∈ s, F.coeff β * (L (monomial β 1)).coeff α := by
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, coeff_sum, coeff_smul, smul_eq_mul]

theorem subst_coeff_expansion (g : Matrix (Fin n) (Fin n) ℂ) {s : Finset (Fin n →₀ ℕ)} {F : hermitian_complex_structure n} (h : F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ)) (α : Fin n →₀ ℕ) :
    (subst g F).coeff α = ∑ β ∈ s, F.coeff β * (subst g (monomial β 1)).coeff α :=
  dehomogenization (aeval fun i => ∑ j, C (g i j) * X j : hermitian_complex_structure n →ₐ[ℂ] hermitian_complex_structure n).toLinearMap h α

theorem has_deriv_at_mul_rule {Φ Ψ : ℂ → hermitian_complex_structure n} {ξ ζ : hermitian_complex_structure n} {t₀ : ℂ} (h : coefficientwise_derivative Φ ξ t₀) (h' : coefficientwise_derivative Ψ ζ t₀) :
    coefficientwise_derivative (fun t => Φ t * Ψ t) (ξ * Ψ t₀ + Φ t₀ * ζ) t₀ := by
  intro α
  simp only [completion_additive, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun p _ => (h p.1).mul (h' p.2)

theorem tuple_l_a_P_Q_R (Y : Matrix (Fin n) (Fin n) ℂ) (t₀ : ℂ) (G : hermitian_complex_structure n) :
    coefficientwise_derivative (fun t => subst (1 + (t - t₀) • Y) G) (∑ i, ∑ j, Y i j • (X j * pderiv i G)) t₀ := by
  have one : ∀ G : hermitian_complex_structure n, subst (1 + (t₀ - t₀) • Y) G = G := fun G => by
    rw [sub_self, zero_smul, add_zero, height_bound_thue_siegel.one_2]
  induction G using MvPolynomial.induction_on with
  | C a =>
    intro α
    simpa [subst] using hasDerivAt_const t₀ ((C a : hermitian_complex_structure n).coeff α)
  | add p q hp hq =>
    intro α
    have := (hp α).add (hq α)
    simp only [subst, map_add (aeval _), map_add (pderiv _), mul_add, smul_add, Finset.sum_add_distrib, completion_additive] at this ⊢
    exact this
  | mul_X p i hp =>
    have hx : coefficientwise_derivative (fun t => subst (1 + (t - t₀) • Y) (X i : hermitian_complex_structure n)) (∑ j, Y i j • X j) t₀ := by
      intro α
      simp only [subst, aeval_X, coeff_sum, coeff_C_mul, coeff_smul, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
      refine HasDerivAt.fun_sum fun j _ => ?_
      simpa using ((((hasDerivAt_id t₀).sub_const t₀).mul_const (Y i j)).const_add ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).mul_const ((X j : hermitian_complex_structure n).coeff α)
    have := has_deriv_at_mul_rule hp hx
    simp only [one] at this
    convert this using 1
    · exact funext fun t => map_mul (aeval _) _ _
    · simp only [pderiv_mul, mul_add, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_assoc, mul_smul_comm]
      congr 1
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp [mul_comm]

variable {s : Finset (Fin n →₀ ℕ)} {d : ℕ} (hs : ∀ F : hermitian_complex_structure n, F.IsHomogeneous d → F = ∑ β ∈ s, F.coeff β • monomial β (1 : ℂ))
include hs
theorem and_of_pred {g : ℂ → Matrix (Fin n) (Fin n) ℂ} {Φ : ℂ → hermitian_complex_structure n} {t₀ : ℂ} (hg : ∀ i j, AnalyticAt ℂ (fun t => g t i j) t₀) (h : derivation_frame_structure d Φ t₀) (α : Fin n →₀ ℕ) :
    AnalyticAt ℂ (fun t => (subst (g t) (Φ t)).coeff α) t₀ := by
  choose Q hQ using height_aeval_T (n := n)
  refine AnalyticAt.congr ?_ (h.2.mono fun t a => (subst_coeff_expansion (g t) (hs _ a) α).symm)
  refine Finset.analyticAt_fun_sum _ fun β _ => (h.1 β).mul ?_
  simp only [hQ]
  exact AnalyticAt.aeval_mvPolynomial (f := fun t (p : Fin n × Fin n) => g t p.1 p.2) (fun p => hg p.1 p.2) _

theorem limsup_ratio {T : Type} {l : Filter T} {g : T → Matrix (Fin n) (Fin n) ℂ} {g₀ : Matrix (Fin n) (Fin n) ℂ} {Φ : T → hermitian_complex_structure n} {F : hermitian_complex_structure n} (hg : Tendsto g l (𝓝 g₀))
    (h : limit_of_homogeneous_family d l Φ F) (α : Fin n →₀ ℕ) : Tendsto (fun t => (subst (g t) (Φ t)).coeff α) l (𝓝 ((subst g₀ F).coeff α)) := by
  choose Q hQ using height_aeval_T (n := n)
  refine Tendsto.congr' (h.2.1.mono fun t a => (subst_coeff_expansion (g t) (hs _ a) α).symm) ?_
  rw [subst_coeff_expansion g₀ (hs _ h.1) α]
  refine tendsto_finsetSum _ fun β _ => (h.2.2 β).mul ?_
  simp only [hQ]
  exact ((MvPolynomial.continuous_eval _).tendsto _).comp (tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hg p.1) p.2)

theorem shift_deriv (g Y : Matrix (Fin n) (Fin n) ℂ) {Φ : ℂ → hermitian_complex_structure n} {η : hermitian_complex_structure n} {t₀ : ℂ} (h : derivation_frame_structure d Φ t₀) (v : coefficientwise_derivative Φ η t₀) (hη : η.IsHomogeneous d) :
    coefficientwise_derivative (fun t => subst g (Φ t)) (subst g η) t₀ ∧
    coefficientwise_derivative (fun t => subst (1 + (t - t₀) • Y) (Φ t)) (η + ∑ i, ∑ j, Y i j • (X j * pderiv i (Φ t₀))) t₀ := by
  refine ⟨fun α => ?_, fun α => ?_⟩
  · rw [subst_coeff_expansion g (hs _ hη) α]
    exact (HasDerivAt.fun_sum fun β _ => (v β).mul_const _).congr_of_eventuallyEq (h.2.mono fun t a => subst_coeff_expansion g (hs _ a) α)
  · have e1 := subst_coeff_expansion (1 + (t₀ - t₀) • Y) (hs _ hη) α
    have e2 := dehomogenization (∑ i, ∑ j, Y i j • (LinearMap.mulLeft ℂ (X j : hermitian_complex_structure n) ∘ₗ (pderiv i : Derivation ℂ (hermitian_complex_structure n) (hermitian_complex_structure n)).toLinearMap)) (hs _ h.2.self_of_nhds) α
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe] at e2
    have phi_preserves_sum_condition : subst (1 + (t₀ - t₀) • Y) η = η := by rw [sub_self, zero_smul, add_zero, height_bound_thue_siegel.one_2]
    rw [phi_preserves_sum_condition] at e1
    rw [completion_additive, e1, e2, ← Finset.sum_add_distrib]
    exact (HasDerivAt.fun_sum fun β _ => (v β).mul (tuple_l_a_P_Q_R Y t₀ (monomial β 1) α)).congr_of_eventuallyEq (h.2.mono fun t a => subst_coeff_expansion _ (hs _ a) α)
end height_bound_thue_siegel
end derivation_frame_existence.spectral_sl2_analytic
