import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Proofs.multivariable_power_series_bounds
import Proofs.poly_nonvanishing_density

namespace multivariable_power_series_bounds

open MvPolynomial Module Filter Topology

private theorem zmodq_module_extension {κ τ : Type} [Fintype κ] [Fintype τ] {T : Set (κ → ℂ)}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T) {w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} {l : (κ → ℂ) →ₗ[ℂ] ℂ}
      {C : ℝ}
    (prop : ∀ p ∈ T, ‖p‖ ≤ C * ‖w p‖) {Q : Polynomial (MvPolynomial τ ℂ)} {D : MvPolynomial τ ℂ}
      (mon : Q.Monic)
    (norm_quotient_bound : D ≠ 0) (hQ : ∀ p ∈ T, Q.eval₂ (eval (w p)) (l p) = 0) (all : ∀ x, eval x D ≠ 0 →
      ∃ s : Finset ℂ,
      s.card = Q.natDegree ∧ ∀ v ∈ s, ∃ p ∈ T, w p = x ∧ l p = v) :
    ∃ G : MvPolynomial (Option τ) ℂ, G.IsHomogeneous Q.natDegree ∧
      G.coeff (Finsupp.single none Q.natDegree) ≠ 0 ∧
      ∀ z, eval z G = 0 ↔ ∃ q ∈ closure T, z = fun o => o.elim (l q) (w q) := by
  let Ψ : (κ → ℂ) →ₗ[ℂ] (Option τ → ℂ) :=
    LinearMap.pi fun o => o.elim l fun t => LinearMap.proj t ∘ₗ w
  have hΨ (q) : Ψ q = fun o => o.elim (l q) (w q) := funext fun o => by cases o <;> rfl
  have h_continuous_on_4 : Continuous Ψ := Ψ.continuous_of_finiteDimensional
  obtain ⟨G, hG, quaternion_complex_linear_matrix, zero⟩ := homogeneous_vanishing_on_cone_multivariable_power_series_bounds_3 (T := Ψ '' T)
    (by rintro _ ⟨p, hp, rfl⟩ c hc; exact ⟨_, cone p hp c hc,
      map_smul _ _ _⟩) LinearMap.id mon le_rfl
    (by rintro _ ⟨p, hp, rfl⟩; exact hQ p hp)
  refine ⟨G, hG, quaternion_complex_linear_matrix, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · have hz' := zero_set_in_closure hG quaternion_complex_linear_matrix zero norm_quotient_bound (fun x hx => (all x hx).imp fun s hs =>
      ⟨hs.1, fun v boolean_component_weight => by
      obtain ⟨p, hp, rfl, rfl⟩ := hs.2 v boolean_component_weight
      exact ⟨p, hp, hΨ p⟩⟩) hz
    have cp : IsCompact (Ψ '' (closure T ∩ Metric.closedBall 0 (|C| * (‖z‖ + 1)))) :=
      ((isCompact_closedBall _ _).inter_left isClosed_closure).image h_continuous_on_4
    obtain ⟨q, ⟨hq, -⟩, e⟩ := cp.isClosed.closure_subset_iff.2 (by
      rintro _ ⟨hb, p, hp, rfl⟩
      refine ⟨p, ⟨subset_closure hp,
        mem_closedBall_zero_iff.2 ((prop p hp).trans (mul_le_mul (le_abs_self C)
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun t =>
          ?_) (norm_nonneg _) (abs_nonneg _)))⟩, rfl⟩
      exact (norm_le_pi_norm (Ψ p) (some t)).trans (mem_ball_zero_iff.1 hb).le)
      (Metric.isOpen_ball.inter_closure (s := Metric.ball 0 (‖z‖ + 1)) ⟨by simp, hz'⟩)
    exact ⟨q, hq, e.symm.trans (hΨ q)⟩
  · rintro ⟨q, hq, rfl⟩
    rw [← hΨ]
    exact (isClosed_eq ((MvPolynomial.continuous_eval G).comp h_continuous_on_4)
      continuous_const).closure_subset_iff.2
      (fun p hp => zero _ ⟨p, hp, rfl⟩) hq

theorem linear_map_from_dependence {κ τ γ E : Type} [Fintype κ] [Fintype τ] [Fintype γ] [Nonempty γ]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (hτ : Fintype.card τ = finrank ℂ E) {T : Set (κ →
      ℂ)} {r : ℕ}
    (cone : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → c • p ∈ T)
    (base_change_index : ∀ p ∈ T, ∃ (φ : E → κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ T) ∧
      ∀ v, fderiv ℂ φ e v = 0 → v = 0)
    {χ : γ → κ} (hχ : ∀ c, ∃ p ∈ T, p (χ c) ≠ 0) (closed : ∀ p ∈ closure T, (∀ c, p (χ c) ≠ 0) →
      p ∈ T)
    (identity : ∀ G : MvPolynomial κ ℂ, ∀ p ∈ T, (∀ᶠ q in 𝓝[T] p, eval q G = 0) → ∀ q ∈ T,
      eval q G = 0)
    (dep : ∀ L : (κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ), ∀ l : (κ → ℂ) →ₗ[ℂ] ℂ,
      ∃ (G : MvPolynomial (Option τ) ℂ) (n : ℕ), n ≤ r ∧ G.IsHomogeneous n ∧
        G.coeff (Finsupp.single none n) ≠ 0 ∧
        ∀ z, eval z G = 0 ↔ ∃ q ∈ closure T, z = fun o => o.elim (l q) (w q) := by
  classical
  let A (l : (κ → ℂ) →ₗ[ℂ] ℂ) : (κ → ℂ) →L[ℂ] (Option κ → ℂ) :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun o => o.elim l LinearMap.proj)
  have hA (l) (p : κ → ℂ) : A l p ∘ some = p := rfl
  have val_unit_existence (l) : ∀ p ∈ A l '' T, ∃ (φ : E → Option κ → ℂ) (e : E), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ A l '' T) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨φ, e, and_of_pred, rfl, mem, derivative_injectivity⟩ := base_change_index p hp
    refine ⟨A l ∘ φ, e, ((A l).analyticAt _).comp and_of_pred, rfl, mem.mono fun x hx => ⟨_, hx, rfl⟩,
      fun v boolean_component_weight => derivative_injectivity v ?_⟩
    rwa [((A l).hasFDerivAt.comp e and_of_pred.differentiableAt.hasFDerivAt).fderiv] at boolean_component_weight
  have h_dep (l) (L : (Option κ → ℂ) →ₗ[ℂ] (Option τ → ℂ)) : ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧
      P.IsHomogeneous r ∧ ∀ p ∈ A l '' T, eval (L p) P = 0 := by
    obtain ⟨P, h₁, h₂, h₃⟩ := dep (L ∘ₗ (A l).toLinearMap)
    exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨w, C, prop, free⟩ := linear_map_with_norm_bound_and_independence hτ
    (Set.Nonempty.image _ ((hχ (Classical.arbitrary γ)).imp fun _ h => h.1)) (val_unit_existence 0) (h_dep 0)
  replace prop : ∀ p ∈ T, ‖p‖ ≤ C * ‖w p‖ := fun p hp => prop _ ⟨p, hp, rfl⟩
  refine ⟨w, fun l => ?_⟩
  have emb : IsClosedEmbedding (A l) := LinearMap.isClosedEmbedding_of_injective
    (f := (A l).toLinearMap) (LinearMap.ker_eq_bot.2 fun p q h =>
      (hA l p).symm.trans (congrArg (· ∘ some) h))
  obtain ⟨Q, D, mon, deg, norm_quotient_bound, hQ, all⟩ :=
    monic_polynomial_with_root_fiber_property hτ (val_unit_existence l) (o := fun c => some (χ c))
    (C := ‖LinearMap.toContinuousLinearMap l‖) (C' := C) (u := w)
    (fun c => (hχ c).elim fun p h => ⟨_, ⟨p, h.1, rfl⟩, h.2⟩)
    (fun p hp h => by
      obtain ⟨q, hq, rfl⟩ := emb.closure_image_eq T ▸ hp
      exact ⟨q, closed q hq h, rfl⟩)
    (by rintro _ ⟨p, -, rfl⟩; exact (LinearMap.toContinuousLinearMap l).le_opNorm p)
    (by
      rintro G _ ⟨p, hp, rfl⟩ h _ ⟨q, hq, rfl⟩
      have e (x : κ → ℂ) : eval x (aeval (fun o : Option κ => o.elim
          (∑ i, MvPolynomial.C (l (Pi.single i 1)) * X i) X) G) = eval (A l x) G := by
        rw [← coe_aeval_eq_eval, RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval,
          ← coe_aeval_eq_eval, RingHom.coe_coe]
        refine congrArg (fun y => aeval y G) (funext fun o => ?_)
        cases o with
        | none =>
          change _ = l x
          conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
          simp [mul_comm]
        | some i => exact aeval_X _ _
      rw [← e]
      refine identity _ p hp ?_ q hq
      simp only [e]
      exact ((A l).continuous.continuousWithinAt.tendsto_nhdsWithin (Set.mapsTo_image _
        _)).eventually h)
    (h_dep l) (by rintro _ ⟨p, hp, rfl⟩; exact prop p hp)
    fun q h => free q (by rintro _ ⟨p, hp, rfl⟩; exact h (A l p) ⟨p, hp, rfl⟩)
  obtain ⟨G, hG⟩ :=
    zmodq_module_extension cone (l := l) prop mon norm_quotient_bound (fun p hp => hQ (A l p) ⟨p, hp, rfl⟩) fun x hx =>
    (all x hx).imp fun s hs => ⟨hs.1, fun v boolean_component_weight => by
      obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := hs.2 v boolean_component_weight
      exact ⟨p, hp, h⟩⟩
  exact ⟨G, _, deg, hG⟩

end multivariable_power_series_bounds

namespace multivariable_power_series_bounds

open MvPolynomial

private theorem power_series_agreement_on_open_set_multivariable_power_series_bounds_3 {σ : Type} [Fintype σ] {H : Set (σ →
    ℂ)} {a b : MvPowerSeries σ ℂ}
    {F : (σ → ℂ) → ℂ} (ha : mv_power_series_has_sum_on_set H a F) (hb : mv_power_series_has_sum_on_set H b F) (hH : IsOpen H)
      (kernel_nonzero : H.Nonempty)
    (hs : ∀ ξ ∈ H, ∀ t : ℝ, (fun j => ξ j + t) ∈ H) : a = b := by
  refine sub_eq_zero.1 (mv_power_series_has_sum_on_set.maps_to_zero (fun ξ hξ => ?_) hH kernel_nonzero hs)
  simpa only [map_sub, sub_mul, sub_self] using (ha ξ hξ).sub (hb ξ hξ)

theorem System.polynomial_vanishing_coefficient_characterization {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B)
    (kernel_nonzero : X.domain.Nonempty) {o : S} {a : ι → MvPowerSeries σ ℂ}
    (ha : ∀ i, mv_power_series_has_sum_on_set X.domain (a i) fun ξ => X.value o ξ i)
    (lin : ∀ s i, ∃ (c : ℂ) (j : ι), ∀ ξ ∈ X.domain, X.value o ξ i = c * X.value s ξ j)
    {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) : (∀ q ∈ X.span_set, eval q G = 0) ↔
      ∀ d : σ →₀ ℕ, d.degree ≤ B ^ 3 * k → MvPowerSeries.coeff d (aeval a G) = 0 := by
  have hs : ∀ η ∈ X.domain, ∀ t : ℝ, (fun j => η j + t) ∈ X.domain :=
    fun η hη t => X.floor_scaled_value_in_interval η hη t (by simp)
  refine ⟨fun h d _ => ?_, fun h => ?_⟩
  · rw [mv_power_series_has_sum_on_set.maps_to_zero (a := aeval a G) (fun η hη => ?_) X.isOpen kernel_nonzero hs, map_zero]
    simpa only [h _ ⟨o, η, hη, 1, one_ne_zero, (one_smul _ _).symm⟩] using mv_power_series_has_sum_on_set.aeval ha G η
      hη
  classical
  choose c j e using lin
  let P : S → MvPolynomial ι ℂ := fun s => aeval (fun i => C (c s i) * MvPolynomial.X (j s i)) G
  have hP (s) : (P s).IsHomogeneous k := by
    simpa only [one_mul] using hG.aeval (fun i => C (c s i) * MvPolynomial.X (j s i)) fun i =>
      (isHomogeneous_X ℂ (j s i)).C_mul (c s i)
  have h₁ (s) : ∀ ξ ∈ X.domain, eval (X.value s ξ) (P s) = eval (X.value o ξ) G := fun ξ hξ => by
    have := aeval_bind₁ (X.value s ξ) (fun i => C (c s i) * MvPolynomial.X (j s i)) G
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
      ← e s _ ξ hξ] at this
    exact this
  have h₂ (s) : aeval (X.system_power_series s) (P s) = aeval a G := by
    refine power_series_agreement_on_open_set_multivariable_power_series_bounds_3 (mv_power_series_has_sum_on_set.aeval (X.system_component_satisfies s) (P s)) (fun ξ hξ =>
      ?_) X.isOpen kernel_nonzero hs
    simpa only [h₁ s ξ hξ] using mv_power_series_has_sum_on_set.aeval ha G ξ hξ
  have h₃ := X.eval_zero_of_aeval_zero (IsHomogeneous.prod Finset.univ P (fun _ => k) fun s _ =>
    hP s) fun s d hd => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), map_mul, h₂, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [h p.1 (le_trans ?_ (hd.trans ?_)), zero_mul]
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add]
      exact Nat.le_add_right _ _
    · rw [Finset.sum_const, smul_eq_mul, pow_succ B 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ X.finite_cardinality_bound_twist_data_group_structure)
  obtain ⟨poly_family, h₀⟩ := kernel_nonzero
  have h₄ := X.system_aeval_vanishing ⟨_, o, poly_family, h₀, 1, one_ne_zero, rfl⟩ h₃ o
  rw [map_prod, Finset.prod_eq_zero_iff] at h₄
  obtain ⟨s, -, h₄⟩ := h₄
  rintro _ ⟨t, ξ, hξ, b, -, rfl⟩
  obtain ⟨η, hη, b', -, e₁⟩ := X.conjugate t o ξ hξ
  obtain ⟨ζ, hζ, b'', -, e₂⟩ := X.conjugate s o η hη
  have h₅ := mv_power_series_has_sum_on_set.aeval (X.system_component_satisfies o) (P s) ζ hζ
  simp only [h₄, map_zero, zero_mul] at h₅
  rw [e₁, smul_smul, eval_homogeneous_smul_matrix_quadratic_forms hG, ← h₁ s η hη, e₂,
    eval_homogeneous_smul_matrix_quadratic_forms (hP s),
    h₅.unique hasSum_zero, mul_zero, mul_zero]

end multivariable_power_series_bounds
