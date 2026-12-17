import Proofs.local_root_factorization
import Proofs.homogeneous_norm_bounds
import Proofs.polynomial_transcendence_criterion
import Proofs.homogeneous_eval_inverse

namespace multivariable_power_series_bounds

open MvPolynomial Module Filter Topology

theorem homogeneous_polynomial_vanishing_on_cone {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ} {C : ℝ}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T)
    (fin2_decompose : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧ (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    {o : Option κ} (hf : ∃ p ∈ T, p o ≠ 0)
    (closed : ∀ p ∈ closure T, p o ≠ 0 → p ∈ T) (bound : ∀ p ∈ T, ‖p none‖ ≤ C * ‖p ∘ some‖)
    (identity : ∀ G : MvPolynomial (Option κ) ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T, eval q G = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧ P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous r ∧ G.coeff (Finsupp.single none r) ≠ 0 ∧
      ∀ p ∈ T, eval p G = 0 := by
  classical
  let π : (Option κ → ℂ) →ₗ[ℂ] (κ → ℂ) := LinearMap.funLeft ℂ ℂ some
  obtain ⟨p₀, hp₀, -⟩ := id hf
  obtain ⟨φ₀, e₀, teich_nonzero, -, mem₀, term_yrtrne⟩ := fin2_decompose p₀ hp₀
  obtain ⟨u, C', inj, prop⟩ := compl_gives_graph_of_linear_map (T := π '' T) (A := π ∘ₗ (fderiv ℂ φ₀ e₀).toLinearMap) hτ
    ((injective_iff_map_eq_zero _).2 term_yrtrne) (r := r) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := dep (L ∘ₗ π)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  let w := u ∘ₗ π
  have card_fin_func_bound : Continuous w := w.continuous_of_finiteDimensional
  have free : ∀ q : MvPolynomial τ ℂ, (∀ p ∈ T, eval (w p) q = 0) → q = 0 := fun q hq => by
    obtain ⟨s, h₁, h₂, h₃⟩ := null_stellate_factorization w hτ teich_nonzero ((injective_iff_map_eq_zero _).1 inj)
    have h₄ : ∀ᶠ x in 𝓝 (w (φ₀ e₀)), φ₀ (s x) ∈ T := h₁.continuousAt.eventually (h₂.symm ▸ mem₀)
    refine MvPolynomial.funext fun x => ?_
    refine (AnalyticOnNhd.eval_mvPolynomial q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (z₀ := w (φ₀ e₀)) trivial ?_ trivial
    filter_upwards [h₃, h₄] with z a b
    simpa [a] using hq _ b
  obtain ⟨D, P, norm_quotient_bound, deg, root, simple⟩ := polynomial_independence_transcendence_criterion w (fun G H h => by
    refine or_iff_not_imp_left.2 fun hG => ?_
    push Not at hG
    obtain ⟨p, hp, hG⟩ := hG
    refine identity H p hp ?_
    filter_upwards [((MvPolynomial.continuous_eval G).continuousAt.eventually_ne hG).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q a b
    simpa [a] using h q b) free dep hf
  obtain ⟨p₁, hp₁, hD⟩ : ∃ p ∈ T, eval (w p) D ≠ 0 := by
    by_contra h
    push Not at h
    exact norm_quotient_bound (free D h)
  let Ψ : (Option κ → ℂ) → (τ → ℂ) × ℂ := fun p => (w p, p none)
  have h_continuous_on_12 : Continuous Ψ := card_fin_func_bound.prodMk (continuous_apply none)
  have b₁ : ∀ p ∈ T, ‖p ∘ some‖ ≤ |C'| * ‖w p‖ := fun p hp =>
    (prop _ ⟨p, hp, rfl⟩).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  obtain ⟨Q, mon, weighted_sum_with_log_term, hQ⟩ := local_monic_polynomial_factor (Z := Ψ '' T) (D := D) (P := P none) (C := |C| * |C'|)
    (by rintro _ ⟨p, hp, rfl⟩; exact root p hp none)
    (by rintro _ ⟨p, hp, rfl⟩ h; exact (simple p (subset_closure hp) h).2 none)
    (by
      rintro _ ⟨p, hp, rfl⟩ h
      obtain ⟨φ, e, and_of_pred, rfl, mem, injective_linear_preserves_rank⟩ := fin2_decompose p hp
      obtain ⟨s, h₁, h₂, h₃⟩ := null_stellate_factorization w hτ and_of_pred fun v ratio_le_sum_cross => injective_linear_preserves_rank v (funext fun i =>
        simple_root_derivative_vanishing w and_of_pred (mem.mono fun x hx => root _ hx (some i))
          ((simple _ (subset_closure hp) h).2 _) ratio_le_sum_cross)
      refine ⟨fun x => φ (s x) none, ?_, by simp only [Ψ, h₂], ?_⟩
      · exact differentiableAt_pi.1 ((h₂.symm ▸ and_of_pred.differentiableAt).comp _ h₁) none
      · filter_upwards [h₃, h₁.continuousAt.eventually (h₂.symm ▸ mem)] with x a b
        exact ⟨_, b, Prod.ext a rfl⟩)
    (fun z hz h => by
      have cp : IsCompact (Ψ '' (closure T ∩ Metric.closedBall 0 ((|C'| + 1) * (‖z‖ + 1)))) :=
        ((isCompact_closedBall _ _).inter_left isClosed_closure).image h_continuous_on_12
      have hz' : z ∈ closure (Metric.ball 0 (‖z‖ + 1) ∩ Ψ '' T) :=
        Metric.isOpen_ball.inter_closure ⟨by simp, hz⟩
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := cp.isClosed.closure_subset_iff.2 (by
        rintro _ ⟨hb, p, hp, rfl⟩
        rw [mem_ball_zero_iff] at hb
        have n₁ : ‖w p‖ ≤ ‖z‖ + 1 := (norm_fst_le (Ψ p)).trans hb.le
        have n₂ : ‖p none‖ ≤ ‖z‖ + 1 := (norm_snd_le (Ψ p)).trans hb.le
        have n₃ := mul_le_mul_of_nonneg_left n₁ (abs_nonneg C')
        have n₄ : 0 ≤ |C'| * (‖z‖ + 1) := by positivity
        refine ⟨p, ⟨subset_closure hp, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 ?_)⟩, rfl⟩
        rintro (_ | i)
        · linarith
        · linarith [norm_le_pi_norm (p ∘ some) i, b₁ p hp, norm_nonneg z, show ‖p (some i)‖ = ‖(p ∘ some) i‖ from rfl]) hz'
      exact ⟨p, closed p hp (simple p hp h).1, rfl⟩)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [mul_assoc]
      exact (bound p hp).trans (mul_le_mul (le_abs_self _) (b₁ p hp) (norm_nonneg _) (abs_nonneg _))) hD
  let l : τ → MvPolynomial (Option κ) ℂ := fun j => ∑ i, MvPolynomial.C (w (Pi.single i 1) j) * X i
  have hl : ∀ p j, eval p (l j) = w p j := fun p j => by
    conv_rhs => rw [pi_eq_sum_univ' p, map_sum]
    simp [l, mul_comm]
  have hG : ∀ p, eval p (Q.eval₂ (aeval l).toRingHom (X none)) = Q.eval₂ (eval (w p)) (p none) := fun p => by
    rw [Polynomial.hom_eval₂, eval_X]
    congr 1
    exact ringHom_ext (fun c => by simp) fun j => by simp [hl]
  refine homogeneous_vanishing_on_cone_multivariable_power_series_bounds_2 cone u mon (weighted_sum_with_log_term.trans (deg none)) fun p hp => (hG p).symm.trans ?_
  refine identity _ p₁ hp₁ ?_ p hp
  filter_upwards [(card_fin_func_bound.continuousAt.eventually hQ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q a b
  rw [hG]
  exact a _ ⟨q, b, rfl⟩

theorem homogeneous_vanishing_on_cone_set {κ τ E : Type} [Fintype κ] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (Option κ → ℂ)} {r : ℕ} {C : ℝ}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T)
    (fin2_decompose : ∀ p ∈ T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧ (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0)
    (closed : ∀ p ∈ closure T, p none ≠ 0 → p ∈ T) (bound : ∀ p ∈ T, ‖p none‖ ≤ C * ‖p ∘ some‖)
    (identity : ∀ G : MvPolynomial (Option κ) ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T, eval q G = 0)
    (dep : ∀ L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧ P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous r ∧ G.coeff (Finsupp.single none r) ≠ 0 ∧
      ∀ p ∈ T, eval p G = 0 := by
  classical
  by_cases hf : ∃ p ∈ T, p none ≠ 0
  swap
  · push Not at hf
    obtain ⟨P, P0, hP, h⟩ := dep 0
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨1, isHomogeneous_one _ _, by simp, fun p hp => absurd (h p hp) ?_⟩
      rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hP)] at P0 ⊢
      simpa using P0
    · exact ⟨X none ^ r, isHomogeneous_X_pow _ _, by simp [coeff_X_pow], fun p hp => by simp [hf p hp, hr.ne']⟩
  exact homogeneous_polynomial_vanishing_on_cone hτ cone fin2_decompose hf closed bound identity dep

end multivariable_power_series_bounds
