module
public import Proofs.power_series_hom_ext
public import Proofs.transcendental_valuation_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Polynomial KaehlerDifferential IntermediateField transcendental_valuation_derivations

section Valuation
variable {E M : Type} [Field E] [CharZero E] [Field M] [CharZero M] [IsAlgClosed M] [Algebra E M]

private theorem valuation_derivation_bound_heights_valuations_kahler (alg : bounded_height_framework.V.main_implication_framework.algebraic_element_valuation_transfer) (matrix_entrywise_differentiable_analytic_growth_bounds_2 : Derivation ℚ M M)
    {O : ValuationSubring M} (hE : ∀ a : E, algebraMap E M a ∈ O) {τ : M} (hτ : τ ≠ 0)
    (hσ : O.valuation τ⁻¹ < 1) (hD0 : ∀ a : E, matrix_entrywise_differentiable_analytic_growth_bounds_2 (algebraMap E M a) = 0) (h_dual_deriv : matrix_entrywise_differentiable_analytic_growth_bounds_2 τ = τ) {m : M}
    (hm : m ∈ O) (halg : IsAlgebraic E⟮τ⟯ m) : O.valuation (τ⁻¹ * matrix_entrywise_differentiable_analytic_growth_bounds_2 m) < 1 := by
  obtain ⟨finite_subset_k0, h_stabilizer_3, himp⟩ := alg M O (fun q => by rw [← map_ratCast (algebraMap E M)]; exact hE q)
    (E⟮τ⟯.restrictScalars ℚ) m halg
  have nonvanishing_log_representation : bounded_height_framework.V.main_implication_framework.valuation_condition_on_derivation O False matrix_entrywise_differentiable_analytic_growth_bounds_2 m := himp False matrix_entrywise_differentiable_analytic_growth_bounds_2 fun z hz =>
    ⟨(O.valuation_le_one_iff _).2
      (derivation_logarithmic_derivative_in_ring hE hσ hτ matrix_entrywise_differentiable_analytic_growth_bounds_2 hD0 h_dual_deriv ((mem_restrictScalars ℚ).1 (h_stabilizer_3 z hz))),
      False.elim⟩
  by_cases hm0 : m = 0
  · simp [hm0]
  have hd : τ⁻¹ * matrix_entrywise_differentiable_analytic_growth_bounds_2 m = τ⁻¹ * (matrix_entrywise_differentiable_analytic_growth_bounds_2 m / m * m) := by rw [div_mul_cancel₀ _ hm0]
  rw [hd, map_mul, map_mul]
  have h1 := nonvanishing_log_representation.1
  have h2 := (O.valuation_le_one_iff _).2 hm
  calc _ ≤ O.valuation τ⁻¹ * (1 * 1) := by gcongr
    _ < 1 := by simpa using hσ

end Valuation

section Term
variable {F K : Type} [Field F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K)
  {E : Type} [Field E] {M : Type} [Field M] [Algebra E M]

private def lift_ring_hom_to_M (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) : K →+* M :=
  IsFractionRing.lift (g := (ιM : PowerSeries E →+* M).comp φ) fun _ _ h => hinj (hι h)

private theorem lift_ring_hom_eval (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (f : Q) :
    lift_ring_hom_to_M ιM hι φ hinj (f : K) = ιM (φ f) :=
  IsFractionRing.lift_algebraMap (g := (ιM : PowerSeries E →+* M).comp φ) _ f

private theorem lift_ring_hom_on_algebra_map [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM) {Q : ValuationSubring K} (φ : Q →+* PowerSeries E)
    (hinj : Function.Injective φ)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) (c : F) :
    lift_ring_hom_to_M ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := by
  have key : ∀ c (h : algebraMap F K c ∈ Q),
      lift_ring_hom_to_M ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := fun c h => by
    have := lift_ring_hom_eval ιM hι φ hinj ⟨_, h⟩
    rw [hc] at this
    exact this.trans (ιM.commutes _)
  rcases Q.mem_or_inv_mem (algebraMap F K c) with h | h
  · exact key c h
  · rw [← map_inv₀] at h
    have := key _ h
    rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

private theorem derivation_lift_formula [CharZero E] [CharZero M] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    (matrix_entrywise_differentiable_analytic_growth_bounds_2 : Derivation ℚ M M) (h_mult_jacobian : ∀ r, matrix_entrywise_differentiable_analytic_growth_bounds_2 (ιM r) = ιM (taylor_derivative_derivation E r)) {Q : ValuationSubring K}
    (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_subalgebra_incl : 𝓑.t ∈ Q)
    (h_diff_on_aeval : ∀ f ∈ Q, 𝓑.D f ∈ Q) (homogeneous_poly_deriv_at_zero : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, h_diff_on_aeval f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_subalgebra_incl⟩)) (u : K) :
    matrix_entrywise_differentiable_analytic_growth_bounds_2 (lift_ring_hom_to_M ιM hι φ hinj u) = ιM PowerSeries.X *
      (lift_ring_hom_to_M ιM hι φ hinj (𝓑.D u) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_subalgebra_incl⟩))) := by
  set Ψ := lift_ring_hom_to_M ιM hι φ hinj
  have hQ : ∀ f : Q, matrix_entrywise_differentiable_analytic_growth_bounds_2 (Ψ (algebraMap Q K f)) = ιM PowerSeries.X *
      (Ψ (𝓑.D (algebraMap Q K f)) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_subalgebra_incl⟩))) :=
      fun f => by
    change matrix_entrywise_differentiable_analytic_growth_bounds_2 (Ψ (f : K)) = ιM PowerSeries.X * (Ψ ((⟨_, h_diff_on_aeval f f.2⟩ : Q) : K) * _)
    rw [lift_ring_hom_eval, lift_ring_hom_eval, h_mult_jacobian, taylor_derivative_derivation_apply, homogeneous_poly_deriv_at_zero, map_mul, map_mul]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Q) u
  have corollary_Q : algebraMap Q K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have h_psi_prop : Ψ (algebraMap Q K b) ≠ 0 := (map_ne_zero Ψ).2 corollary_Q
  rw [map_div₀ Ψ, Derivation.leibniz_div, 𝓑.D.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
  rw [hQ a, hQ b]
  field_simp

private theorem is_algebraic_adic_image_element [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_subalgebra_incl : 𝓑.t ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, h_subalgebra_incl⟩) = 0)
    (u : K) :
    IsAlgebraic E⟮ιM PowerSeries.X⟯ (lift_ring_hom_to_M ιM hι φ hinj u) := by
  set Ψ := lift_ring_hom_to_M ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set A : IntermediateField E M := E⟮τ⟯
  have hτ := ratfunc_X_transcendental_over_Q E ιM hι
  have h_extra_17 : IsAlgebraic A (Ψ 𝓑.t) := by
    obtain ⟨W, h_w_nonneg, hW⟩ := halg
    let algebra_map : E[X] →+* A := (aeval (AdjoinSimple.gen E τ)).toRingHom
    have hφA : ∀ p, algebraMap A M (algebra_map p) = aeval τ p := fun p => by
      change algebraMap A M (aeval (AdjoinSimple.gen E τ) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    have h_alg_map_injective : Function.Injective algebra_map := fun p p' h => by
      apply transcendental_iff_injective.1 hτ
      have := congrArg (algebraMap A M) h
      rwa [hφA, hφA] at this
    have hcomp : (algebraMap A M).comp algebra_map =
        (ιM : PowerSeries E →+* M).comp Polynomial.coeToPowerSeries.ringHom := by
      refine RingHom.ext fun p => ?_
      change algebraMap A M (algebra_map p) = ιM (p : PowerSeries E)
      rw [hφA, alg_hom_polynomial_eval E ιM p]
    refine ⟨W.map algebra_map, (Polynomial.map_ne_zero_iff h_alg_map_injective).2 h_w_nonneg, ?_⟩
    have h0 := congrArg (ιM : PowerSeries E →+* M) hW
    rw [Polynomial.hom_eval₂, map_zero, ← hcomp, ← eval₂_map] at h0
    rw [show Ψ 𝓑.t = ιM (φ ⟨_, h_subalgebra_incl⟩) from lift_ring_hom_eval ιM hι φ hinj ⟨_, h_subalgebra_incl⟩, aeval_def]
    exact h0
  let C : IntermediateField A M := algebraicClosure A M
  have hCE : ∀ e : E, algebraMap E M e ∈ C := fun e => C.algebraMap_mem ⟨_, A.algebraMap_mem e⟩
  have h_c_le_t : Ψ 𝓑.t ∈ C := mem_algebraicClosure_iff.2 h_extra_17
  have h_aeval_eq_2 : ∀ p : F[X], Ψ (aeval 𝓑.t p) ∈ C := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add]; exact C.add_mem hp hp'
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, lift_ring_hom_on_algebra_map ιM hι φ hinj hc]
      exact C.mul_mem (hCE _) (pow_mem h_c_le_t n)
  have hCF : ∀ r : F⟮𝓑.t⟯, Ψ (algebraMap F⟮𝓑.t⟯ K r) ∈ C := fun r => by
    obtain ⟨p, p', hr⟩ := (IntermediateField.mem_adjoin_simple_iff (F := F) _).1 r.2
    change Ψ (r : K) ∈ C
    rw [hr, map_div₀]
    exact C.div_mem (h_aeval_eq_2 p) (h_aeval_eq_2 p')
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) u
  let phi_succ_le_max : F⟮𝓑.t⟯ →+* C := (Ψ.comp (algebraMap F⟮𝓑.t⟯ K)).codRestrict C hCF
  have h_unit_cofactor : IsAlgebraic C (Ψ u) := by
    refine ⟨p.map phi_succ_le_max, (Polynomial.map_ne_zero_iff phi_succ_le_max.injective).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    have : (algebraMap C M).comp phi_succ_le_max = Ψ.comp (algebraMap F⟮𝓑.t⟯ K) := rfl
    rw [this, ← Polynomial.hom_eval₂, ← aeval_def, hpu, map_zero]
  exact h_unit_cofactor.restrictScalars A

private theorem valuation_bound_derivative_image [CharZero E] [CharZero M] [IsAlgClosed M] [Algebra F E]
    (alg : bounded_height_framework.V.main_implication_framework.algebraic_element_valuation_transfer) (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    (matrix_entrywise_differentiable_analytic_growth_bounds_2 : Derivation ℚ M M) (h_mult_jacobian : ∀ r, matrix_entrywise_differentiable_analytic_growth_bounds_2 (ιM r) = ιM (taylor_derivative_derivation E r)) {O : ValuationSubring M}
    (h_existence : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation (ιM PowerSeries.X)⁻¹ < 1)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (h_subalgebra_incl : 𝓑.t ∈ Q)
    (h_diff_on_aeval : ∀ f ∈ Q, 𝓑.D f ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (homogeneous_poly_deriv_at_zero : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, h_diff_on_aeval f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_subalgebra_incl⟩))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, h_subalgebra_incl⟩) = 0)
    {s : K} (h_s_q_le_eta : s ∈ Q) (hreg : kaehler_differential_condition_heights_valuations_kahler F 𝓑.t s) :
    O.valuation (ιM (φ ⟨s, h_s_q_le_eta⟩ * PowerSeries.derivative (R := E) (φ ⟨_, h_subalgebra_incl⟩))) < 1 := by
  set Ψ := lift_ring_hom_to_M ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set w := ιM (PowerSeries.derivative (R := E) (φ ⟨_, h_subalgebra_incl⟩))
  have g_nonzero_tau : τ ≠ 0 := fun h => PowerSeries.X_ne_zero (hι (h.trans (map_zero ιM).symm))
  have hD : ∀ r, matrix_entrywise_differentiable_analytic_growth_bounds_2 (ιM r) = τ * ιM (PowerSeries.derivative (R := E) r) := fun r => by
    rw [h_mult_jacobian, taylor_derivative_derivation_apply, map_mul]
  have hD0 : ∀ a : E, matrix_entrywise_differentiable_analytic_growth_bounds_2 (algebraMap E M a) = 0 := fun a => by
    rw [← ιM.commutes, hD, Derivation.map_algebraMap, map_zero, mul_zero]
  have h_dual_deriv : matrix_entrywise_differentiable_analytic_growth_bounds_2 τ = τ := by rw [hD, PowerSeries.derivative_X, map_one, mul_one]
  have h_j_bound_2 : ∀ u : K, Ψ u ∈ O → O.valuation (Ψ (𝓑.D u) * w) < 1 := fun u hu => by
    have h := valuation_derivation_bound_heights_valuations_kahler alg matrix_entrywise_differentiable_analytic_growth_bounds_2 h_existence g_nonzero_tau hσ hD0 h_dual_deriv hu
      (is_algebraic_adic_image_element 𝓑 ιM hι φ hinj h_subalgebra_incl hc halg u)
    rwa [derivation_lift_formula 𝓑 ιM hι matrix_entrywise_differentiable_analytic_growth_bounds_2 h_mult_jacobian φ hinj h_subalgebra_incl h_diff_on_aeval homogeneous_poly_deriv_at_zero u, ← mul_assoc,
      inv_mul_cancel₀ g_nonzero_tau, one_mul] at h
  have hk : ∀ c : F, algebraMap F K c ∈ O.comap Ψ := fun c => by
    rw [ValuationSubring.mem_comap, lift_ring_hom_on_algebra_map ιM hι φ hinj hc]
    exact h_existence _
  simp only [kaehler_differential_condition_heights_valuations_kahler, kaehler_differential_submodule_heights_valuations_kahler, Submodule.mem_iInf] at hreg
  have h_deformation := hreg (O.comap Ψ) hk
  let lam : Ω[K⁄F] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have is_homogeneous_2 : lam (s • KaehlerDifferential.D F K 𝓑.t) = s := by simp [lam, 𝓑.det_t_eq_one]
  have cont_diff_eventually : Ψ s = ιM (φ ⟨s, h_s_q_le_eta⟩) := lift_ring_hom_eval ιM hι φ hinj ⟨s, h_s_q_le_eta⟩
  suffices h : ∀ ω ∈ Submodule.span F
      {r | ∃ c ∈ O.comap Ψ, ∃ u ∈ O.comap Ψ, r = c • KaehlerDifferential.D F K u},
      O.valuation (Ψ (lam ω) * w) < 1 by
    have := h _ h_deformation
    rwa [is_homogeneous_2, cont_diff_eventually, ← map_mul] at this
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc', u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D F K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, map_mul Ψ, mul_assoc, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 hc')
    calc _ ≤ 1 * O.valuation (Ψ (𝓑.D u) * w) := by gcongr
      _ < 1 := by simpa using h_j_bound_2 u (ValuationSubring.mem_comap.1 hu)
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, map_add, add_mul]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul Ψ, mul_assoc, map_mul]
    have h1 : O.valuation (Ψ (algebraMap F K c)) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hk c))
    calc _ ≤ 1 * O.valuation (Ψ (lam z) * w) := by gcongr
      _ < 1 := by simpa using hz

end Term

theorem derivation_vanishing_result : derivation_vanishing_heights_valuations_kahler := by
  intro alg F K _ _ _ _ 𝓑 E _ _ _ _ q ψ v ht hs hD aeval_homogeneous_scaling_span_integrality_transcendence hc homogeneous_poly_deriv_at_zero hinj halg hsum
  obtain ⟨M, _, _, _, _, ιM, matrix_entrywise_differentiable_analytic_growth_bounds_2, hι, h_mult_jacobian⟩ := exists_alg_closed_field_with_compatible_derivation E
  obtain ⟨O, h_existence, hσ⟩ := exists_valuation_subring_with_small_valuation (ratfunc_X_transcendental_over_Q E ιM hι)
  funext b
  change v b = 0
  by_contra hb
  have key : ∀ j, O.valuation (ιM (ψ j ⟨_, hs j b⟩ *
      PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩))) < 1 := by
    intro j
    by_cases hw : PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = 0
    · simp [hw]
    · exact valuation_bound_derivative_image 𝓑 alg ιM hι matrix_entrywise_differentiable_analytic_growth_bounds_2 h_mult_jacobian h_existence hσ (ψ j) (hinj j hw) (ht j) (hD j) (hc j)
        (homogeneous_poly_deriv_at_zero j) (halg j) (hs j b) (aeval_homogeneous_scaling_span_integrality_transcendence b)
  have hlt : O.valuation (ιM (PowerSeries.C (v b))) < 1 := by
    rw [← hsum b, map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => key j
  have hC : ιM (PowerSeries.C (v b)) = algebraMap E M (v b) := ιM.commutes (v b)
  rw [hC, algebra_map_valuation_is_one h_existence hb] at hlt
  exact lt_irrefl _ hlt

end valuation_height_bounds_4.heights_valuations_kahler
