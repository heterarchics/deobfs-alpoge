import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace order_main_result

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def fraction_representative (t y : K) : F[X][X] →+* K := eval₂RingHom (eval₂RingHom (algebraMap F K) t) y

def chart_to_affine_alg_hom (σ : F →+* ℂ) (z w : ℂ) : F[X][X] →+* ℂ := eval₂RingHom (eval₂RingHom σ z) w

def good_hypothesis (σ : F →+* ℂ) (z : ℂ) : Prop := ∀ p : F[X], p.eval₂ σ z = 0 → p = 0

theorem bivariate_eval_compat_bivariate_transcendental_evaluation (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t y : K) :
    χ.comp (fraction_representative t y) = chart_to_affine_alg_hom σ (χ t) (χ y) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [fraction_representative, chart_to_affine_alg_hom, RingHom.coe_comp, Function.comp_apply, coe_eval₂RingHom, eval₂_C]
    rw [Polynomial.hom_eval₂, hχ]
  · simp [fraction_representative, chart_to_affine_alg_hom]

theorem clear (t : K) (p : (IntermediateField.adjoin F {t})[X]) :
    ∃ (R : F[X][X]) (c : F[X]), c.eval₂ (algebraMap F K) t ≠ 0 ∧
      R.map (eval₂RingHom (algebraMap F K) t) =
        C (c.eval₂ (algebraMap F K) t) * p.map (algebraMap (IntermediateField.adjoin F {t}) K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨local_term_lattice_bound, c1, h1, e1⟩ := hp
    obtain ⟨galois_root_adjoin, c2, h2, e2⟩ := hq
    refine ⟨C c2 * local_term_lattice_bound + C c1 * galois_root_adjoin, c1 * c2, ?_, ?_⟩
    · rw [eval₂_mul]; exact mul_ne_zero h1 h2
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, Polynomial.map_add,
        map_C, map_C]
      simp only [coe_eval₂RingHom, eval₂_mul, C_mul]
      ring
  | monomial n a =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff F (a : K)).1 a.2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      have : (a : K) = 0 := by rw [hrs, hs, div_zero]
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = 0 := this
      simp [ha]
    · refine ⟨monomial n r, s, by rwa [← aeval_def], ?_⟩
      have ha : algebraMap (IntermediateField.adjoin F {t}) K a = aeval t r / aeval t s := hrs
      rw [Polynomial.map_monomial, Polynomial.map_monomial, ha, C_mul_monomial, coe_eval₂RingHom,
        ← aeval_def, ← aeval_def, mul_div_cancel₀ _ hs]

theorem exists_nonzero_poly_vanishing_bivariate_polynomial_evaluation (t w : K) (hw : IsIntegral (IntermediateField.adjoin F {t}) w) :
    ∃ R : F[X][X], R ≠ 0 ∧ fraction_representative t w R = 0 ∧ (w ≠ 0 → R.coeff 0 ≠ 0) := by
  obtain ⟨R, c, hc, e⟩ := clear t (minpoly (IntermediateField.adjoin F {t}) w)
  have hp := minpoly.ne_zero hw
  have homogeneous_form_eval_diophantine_approximation_main_2 : fraction_representative t w R = 0 := by
    have : fraction_representative t w R = (R.map (eval₂RingHom (algebraMap F K) t)).eval w := by
      rw [eval_map]; rfl
    rw [this, e, eval_mul, eval_C, eval_map]
    rw [show eval₂ (algebraMap (IntermediateField.adjoin F {t}) K) w
      (minpoly (IntermediateField.adjoin F {t}) w) = 0 from minpoly.aeval _ w, mul_zero]
  refine ⟨R, ?_, homogeneous_form_eval_diophantine_approximation_main_2, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, zero_eq_mul, C_eq_zero] at e
    rcases e with e | e
    · exact hc e
    · exact hp (Polynomial.map_injective _ (algebraMap _ K).injective (by simpa using e))
  · intro hw0 h0
    have := congrArg (fun q => q.coeff 0) e
    simp only [coeff_map, h0, map_zero, coeff_C_mul] at this
    exact mul_ne_zero hc ((_root_.map_ne_zero _).2 (minpoly.coeff_zero_ne_zero hw hw0)) this.symm

theorem existence_of_optimal_center (t y : K) (hy : IsIntegral (IntermediateField.adjoin F {t}) y) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ fraction_representative t y Q = 0 ∧
      ∀ h : F[X][X], h ≠ 0 → fraction_representative t y h = 0 → Q.natDegree ≤ h.natDegree := by
  classical
  obtain ⟨R, r_nonneg, hR, -⟩ := exists_nonzero_poly_vanishing_bivariate_polynomial_evaluation t y hy
  have hex : ∃ n, ∃ h : F[X][X], h ≠ 0 ∧ fraction_representative t y h = 0 ∧ h.natDegree = n := ⟨_, R, r_nonneg, hR, rfl⟩
  obtain ⟨Q, h_log_height_nonneg_2, hQ, h_intro_59⟩ := Nat.find_spec hex
  exact ⟨Q, h_log_height_nonneg_2, hQ, fun h h0 he => h_intro_59 ▸ Nat.find_min' hex ⟨h, h0, he, rfl⟩⟩

theorem derivative_nonzero_transcendental [CharZero F] (t y : K) (ht : Transcendental F t) (Q : F[X][X]) (h_log_height_nonneg_2 : Q ≠ 0)
    (hQ : fraction_representative t y Q = 0) (exists_orthogonal_nilpotent_element : ∀ h : F[X][X], h ≠ 0 → fraction_representative t y h = 0 → Q.natDegree ≤ h.natDegree) :
    fraction_representative t y (derivative Q) ≠ 0 := by
  intro hd
  have hn : Q.natDegree ≠ 0 := by
    intro hn
    rw [eq_C_of_natDegree_eq_zero hn] at hQ h_log_height_nonneg_2
    apply ht
    refine ⟨Q.coeff 0, fun h => h_log_height_nonneg_2 (by rw [h, C_0]), ?_⟩
    simpa [fraction_representative, aeval_def] using hQ
  have moller_character_formula : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
  exact absurd (exists_orthogonal_nilpotent_element _ moller_character_formula hd) (not_le.2 (natDegree_derivative_lt hn))

theorem kernel (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_log_height_nonneg_2 : Q ≠ 0) (hQ : fraction_representative t y Q = 0)
    (exists_orthogonal_nilpotent_element : ∀ h : F[X][X], h ≠ 0 → fraction_representative t y h = 0 → Q.natDegree ≤ h.natDegree) (z w : ℂ)
    (hz : good_hypothesis σ z) (h_lies_over : chart_to_affine_alg_hom σ z w Q = 0) (h : F[X][X]) (he : fraction_representative t y h = 0) :
    chart_to_affine_alg_hom σ z w h = 0 := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases h0 : h = 0
  · simp [h0]
  have hle := exists_orthogonal_nilpotent_element h h0 he
  set k := h.natDegree - Q.natDegree
  have h_l_bound : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_log_height_nonneg_2
  have hlh : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  set p := C Q.leadingCoeff * h
  set q := C h.leadingCoeff * Polynomial.X ^ k * Q
  have hp0 : p ≠ 0 := mul_ne_zero (by simpa using h_l_bound) h0
  have zero_character_bounded_denominator : q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) h_log_height_nonneg_2
  have hpd : p.natDegree = n := by
    rw [natDegree_mul (by simpa using h_l_bound) h0, natDegree_C, zero_add, hn]
  have h_fourth_component_3 : q.natDegree = n := by
    rw [natDegree_mul (mul_ne_zero (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero)) h_log_height_nonneg_2,
      natDegree_mul (by simpa using hlh) (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_C,
      natDegree_X_pow]
    omega
  have total_coeff_degree : (p - q).degree < p.degree := by
    apply degree_sub_lt
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree zero_character_bounded_denominator, hpd, h_fourth_component_3]
    · exact hp0
    · simp only [p, q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
      ring
  have he₁ : fraction_representative t y (p - q) = 0 := by simp [p, q, he, hQ]
  have bind1_eval_zero : chart_to_affine_alg_hom σ z w (p - q) = 0 := by
    by_cases h₁ : p - q = 0
    · rw [h₁, map_zero]
    · exact ih _ (hpd ▸ natDegree_lt_natDegree h₁ total_coeff_degree) _ he₁ rfl
  simp only [p, q, map_sub, map_mul, h_lies_over, mul_zero, sub_zero] at bind1_eval_zero
  rcases mul_eq_zero.1 bind1_eval_zero with h2 | h2
  · exact absurd (hz _ (by simpa [chart_to_affine_alg_hom] using h2)) h_l_bound
  · exact h2

theorem converse_division_property (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_log_height_nonneg_2 : Q ≠ 0) (hQ : fraction_representative t y Q = 0)
    (exists_orthogonal_nilpotent_element : ∀ h : F[X][X], h ≠ 0 → fraction_representative t y h = 0 → Q.natDegree ≤ h.natDegree)
    (hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v) (z w : ℂ)
    (hz : good_hypothesis σ z) (h_lies_over : chart_to_affine_alg_hom σ z w Q = 0) (h : F[X][X]) (he : chart_to_affine_alg_hom σ z w h = 0) :
    fraction_representative t y h = 0 := by
  by_contra kernel_nonzero
  obtain ⟨R, -, hR, r_nonneg⟩ := exists_nonzero_poly_vanishing_bivariate_polynomial_evaluation t (fraction_representative t y h) (hint _)
  have h1 : fraction_representative t y (R.comp h) = 0 := by
    simp only [fraction_representative, coe_eval₂RingHom, eval₂_comp] at hR ⊢
    exact hR
  have h2 := kernel σ t y Q h_log_height_nonneg_2 hQ exists_orthogonal_nilpotent_element z w hz h_lies_over _ h1
  simp only [chart_to_affine_alg_hom, coe_eval₂RingHom, eval₂_comp] at h2 he
  rw [he, eval₂_at_zero] at h2
  exact r_nonneg kernel_nonzero (hz _ h2)

end order_main_result

namespace order_main_result

open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem option_elim_to_sum (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (ρ : F[X][X] →+* ℂ)
    (existence_of_differentiable_determinant_function : ∀ h, fraction_representative t y h = 0 ↔ ρ h = 0) : ∃ χ : K →+* ℂ, χ.comp (fraction_representative t y) = ρ := by
  classical
  set f := (fraction_representative (F := F) t y).rangeRestrict
  have hs : Function.Surjective f := RingHom.rangeRestrict_surjective _
  let sympl_alg_hom : (fraction_representative (F := F) t y).range →+* ℂ :=
    f.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨ρ, fun h hh => by
        rw [RingHom.mem_ker] at hh ⊢
        exact (existence_of_differentiable_determinant_function h).1 (by simpa [f] using congrArg Subtype.val hh)⟩
  have h_rho_eval_nonzero : ∀ h, sympl_alg_hom (f h) = ρ h := fun h => RingHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have hinj : Function.Injective sympl_alg_hom := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨h, rfl⟩ := hs a
    rw [h_rho_eval_nonzero] at ha
    exact Subtype.ext (by simpa [f] using (existence_of_differentiable_determinant_function h).2 ha)
  have : IsFractionRing (fraction_representative (F := F) t y).range K := by
    apply IsFractionRing.of_field
    intro v
    have frame_derivative_formula : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 frame_derivative_formula
    have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (fraction_representative (F := F) t y).range := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨C Polynomial.X, by simp [fraction_representative]⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨Polynomial.X, by simp [fraction_representative]⟩
      | algebraMap r => exact ⟨C (C r), by simp [fraction_representative]⟩
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    exact ⟨⟨r, key r hr⟩, ⟨s, key s hs'⟩, rfl⟩
  refine ⟨IsFractionRing.lift (K := K) hinj, ?_⟩
  refine RingHom.ext fun h => ?_
  show IsFractionRing.lift (K := K) hinj (fraction_representative t y h) = ρ h
  rw [← h_rho_eval_nonzero, ← IsFractionRing.lift_algebraMap (K := K) hinj (f h)]
  rfl

theorem countable_polynomial_ring [Countable F] : Countable F[X] := by
  exact Function.Injective.countable (f := Polynomial.toFinsupp) Polynomial.toFinsupp_injective

theorem complement_countable [Countable F] (σ : F →+* ℂ) : {z : ℂ | ¬ good_hypothesis σ z}.Countable := by
  have hsub : {z : ℂ | ¬ good_hypothesis σ z} ⊆ ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, good_hypothesis, not_forall] at hz
    obtain ⟨p, hp, hp0⟩ := hz
    exact Set.mem_iUnion.2 ⟨⟨p, hp0⟩, by simpa [IsRoot, eval_map] using hp⟩
  have := countable_polynomial_ring (F := F)
  refine Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_)
  exact (Polynomial.finite_setOfPred_isRoot
    ((Polynomial.map_ne_zero_iff σ.injective).2 p.2)).countable

theorem dense_set_property [Countable F] (σ : F →+* ℂ) : Dense {z : ℂ | good_hypothesis σ z} := by
  have := (complement_countable σ).dense_compl ℂ
  simpa [Set.compl_ofPred] using this

theorem formally_smooth_from_ring_hom_conditions (σ : F →+* ℂ) (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (t : K)
    (ht : Transcendental F t) : good_hypothesis σ (χ t) := by
  intro p hp
  by_contra hp0
  apply ht
  refine ⟨p, hp0, ?_⟩
  apply χ.injective
  rw [map_zero, aeval_def, Polynomial.hom_eval₂, hχ, hp]

end order_main_result


namespace order_main_result

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def eval_pair_def (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) : ℂ := chart_to_affine_alg_hom σ v.1 v.2 Q

theorem factors_as_times_zeta (σ : F →+* ℂ) (Q : F[X][X]) (v : ℂ × ℂ) :
    eval_pair_def σ Q v = ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i := by
  simp [eval_pair_def, chart_to_affine_alg_hom, eval₂_eq_sum, Polynomial.sum_def, eval_map]

theorem eval_pair_smooth (σ : F →+* ℂ) (Q : F[X][X]) (n : WithTop ℕ∞) : ContDiff ℂ n (eval_pair_def σ Q) := by
  have e : eval_pair_def σ Q = fun v => ∑ i ∈ Q.support, ((Q.coeff i).map σ).eval v.1 * v.2 ^ i :=
    funext (factors_as_times_zeta σ Q)
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.mul ?_ (contDiff_snd.pow i)
  have h := Polynomial.contDiff_aeval (𝕜 := ℂ) ((Q.coeff i).map σ) n
  simp only [coe_aeval_eq_eval] at h
  exact h.comp contDiff_fst

theorem differentiable_composition_eval (σ : F →+* ℂ) (h : F[X][X]) (g : ℂ → ℂ) (U : Set ℂ)
    (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (fun z => chart_to_affine_alg_hom σ z (g z) h) U :=
  ((eval_pair_smooth σ h 1).differentiable one_ne_zero).comp_differentiableOn
    (differentiableOn_id.prodMk hg)

theorem frame_implies_derivative_nonvanishing (σ : F →+* ℂ) (Q : F[X][X]) (z₀ w₀ : ℂ) (h0 : chart_to_affine_alg_hom σ z₀ w₀ Q = 0)
    (hd : chart_to_affine_alg_hom σ z₀ w₀ (derivative Q) ≠ 0) :
    ∃ (U V : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ w₀ ∈ V ∧
      DifferentiableOn ℂ g U ∧ (∀ z ∈ U, g z ∈ V ∧ chart_to_affine_alg_hom σ z (g z) Q = 0) ∧
        ∀ z ∈ U, ∀ w ∈ V, chart_to_affine_alg_hom σ z w Q = 0 → w = g z := by
  have cdf : ContDiffAt ℂ 1 (eval_pair_def σ Q) (z₀, w₀) := (eval_pair_smooth σ Q 1).contDiffAt
  have sum_of_coefficients : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have valuation_bound_estimate_discriminant_solution_decomposition : HasDerivAt (fun w => eval_pair_def σ Q (z₀, w)) (chart_to_affine_alg_hom σ z₀ w₀ (derivative Q)) w₀ := by
    have := (Q.map (eval₂RingHom σ z₀)).hasDerivAt w₀
    simpa [eval_pair_def, chart_to_affine_alg_hom, eval_map, derivative_map] using this
  have hinv : (fderiv ℂ (eval_pair_def σ Q) (z₀, w₀) ∘SL ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have h1 : HasFDerivAt (fun w => eval_pair_def σ Q (z₀, w))
        (fderiv ℂ (eval_pair_def σ Q) (z₀, w₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) w₀ :=
      (((eval_pair_smooth σ Q 1).differentiable sum_of_coefficients) (z₀, w₀)).hasFDerivAt.comp w₀
        (hasFDerivAt_prodMk_right z₀ w₀)
    have heq := h1.unique valuation_bound_estimate_discriminant_solution_decomposition.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    rw [heq]
    ext1
    simp
  set g := cdf.implicitFunction sum_of_coefficients hinv with hg
  have hiff := cdf.eventually_apply_eq_iff_implicitFunction sum_of_coefficients hinv
  have homogeneous_component_id : g z₀ = w₀ := cdf.implicitFunction_apply_self sum_of_coefficients hinv
  have hcd : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℂ 1 g z :=
    (cdf.contDiffAt_implicitFunction sum_of_coefficients hinv).eventually (by simp)
  have hcont : ContinuousAt g z₀ := (cdf.contDiffAt_implicitFunction sum_of_coefficients hinv).continuousAt
  have hpu : eval_pair_def σ Q (z₀, w₀) = 0 := h0
  obtain ⟨U₁, V, hU₁, hz₁, hV, hw₁, hsub⟩ := mem_nhds_prod_iff'.1 hiff
  have hgV : g ⁻¹' V ∈ 𝓝 z₀ := hcont.preimage_mem_nhds (hV.mem_nhds (homogeneous_component_id ▸ hw₁))
  obtain ⟨U, h_mem_set_5, hU, h_mem_u⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hU₁.mem_nhds hz₁) hcd) hgV)
  refine ⟨U, V, g, hU, hV, h_mem_u, hw₁, fun z hz => ?_, fun z hz => ?_, fun z hz w hw hzw => ?_⟩
  · have hc : ContDiffAt ℂ 1 g z := (h_mem_set_5 hz).1.2
    exact (hc.differentiableAt one_ne_zero).differentiableWithinAt
  · refine ⟨(h_mem_set_5 hz).2, ?_⟩
    have := (hsub ⟨(h_mem_set_5 hz).1.1, (h_mem_set_5 hz).2⟩ : (z, g z) ∈ _)
    have h' := (this : eval_pair_def σ Q (z, g z) = eval_pair_def σ Q (z₀, w₀) ↔ g z = g z).2 rfl
    rw [hpu] at h'
    exact h'
  · have := (hsub ⟨(h_mem_set_5 hz).1.1, hw⟩ : (z, w) ∈ _)
    have h' := (this : eval_pair_def σ Q (z, w) = eval_pair_def σ Q (z₀, w₀) ↔ g z = w)
    exact (h'.1 (by rw [hpu]; exact hzw)).symm

end order_main_result

namespace order_main_result

open Polynomial

open Filter Topology

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem analytic_continuation_kernel [Countable F] (σ : F →+* ℂ) (t y : K) (Q : F[X][X]) (h_log_height_nonneg_2 : Q ≠ 0)
    (hQ : fraction_representative t y Q = 0)
    (exists_orthogonal_nilpotent_element : ∀ h : F[X][X], h ≠ 0 → fraction_representative t y h = 0 → Q.natDegree ≤ h.natDegree)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (h_last_hyp : ∀ z ∈ U, chart_to_affine_alg_hom σ z (g z) Q = 0) (h : F[X][X]) (he : fraction_representative t y h = 0) :
    ∀ z ∈ U, chart_to_affine_alg_hom σ z (g z) h = 0 :=
  Set.EqOn.of_subset_closure (s := U ∩ {z | good_hypothesis σ z}) (t := U)
    (f := fun z => chart_to_affine_alg_hom σ z (g z) h) (g := fun _ => (0 : ℂ))
    (fun z hz => kernel σ t y Q h_log_height_nonneg_2 hQ exists_orthogonal_nilpotent_element z (g z) hz.2 (h_last_hyp z hz.1) h he)
    (differentiable_composition_eval σ h g U hg).continuousOn continuousOn_const
    Set.inter_subset_left ((dense_set_property σ).open_subset_closure_inter hU)

theorem adjoin_root_element_decomposition (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤) (v : K) :
    ∃ p : F[X][X] × F[X][X], fraction_representative t y p.2 ≠ 0 ∧ v = fraction_representative t y p.1 / fraction_representative t y p.2 := by
  have frame_derivative_formula : v ∈ IntermediateField.adjoin F {t, y} := hadj ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs', rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 frame_derivative_formula
  have key : ∀ x ∈ Algebra.adjoin F {t, y}, x ∈ (fraction_representative (F := F) t y).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨C Polynomial.X, by simp [fraction_representative]⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨Polynomial.X, by simp [fraction_representative]⟩
    | algebraMap r => exact ⟨C (C r), by simp [fraction_representative]⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  by_cases hs0 : s = 0
  · exact ⟨(0, 1), by simp, by simp [hs0]⟩
  obtain ⟨a, rfl⟩ := key r hr
  obtain ⟨b, rfl⟩ := key s hs'
  exact ⟨(a, b), hs0, rfl⟩

theorem frame_D_transition_rule (σ : F →+* ℂ) (t y : K) (hadj : IntermediateField.adjoin F {t, y} = ⊤)
    (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (existence_of_differentiable_determinant_function : ∀ h, fraction_representative t y h = 0 → ∀ z ∈ U, chart_to_affine_alg_hom σ z (g z) h = 0)
    (χ : K →+* ℂ) (hχ : χ.comp (algebraMap F K) = σ) (h_chi_ne_zero : χ t ∈ U) (h_chi_zero : χ y = g (χ t))
    (u d : K) (hud : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (a b : F[X][X]) (hb : fraction_representative t y b ≠ 0) (hu : u = fraction_representative t y a / fraction_representative t y b) :
    χ d = deriv (fun z => chart_to_affine_alg_hom σ z (g z) a / chart_to_affine_alg_hom σ z (g z) b) (χ t) := by
  classical
  set z₁ := χ t with hz₁
  have complex_sign_to_zmod2 : ∀ h, chart_to_affine_alg_hom σ z₁ (g z₁) h = χ (fraction_representative t y h) := by
    intro h
    rw [← h_chi_zero, ← bivariate_eval_compat_bivariate_transcendental_evaluation σ χ hχ t y]
    rfl
  have hdiff : ∀ h, DifferentiableAt ℂ (fun z => chart_to_affine_alg_hom σ z (g z) h) z₁ := fun h =>
    (differentiable_composition_eval σ h g U hg).differentiableAt (hU.mem_nhds h_chi_ne_zero)
  have kernel_nonzero : ∀ b, fraction_representative t y b ≠ 0 → ∀ᶠ z in 𝓝 z₁, chart_to_affine_alg_hom σ z (g z) b ≠ 0 := fun b hb =>
    (hdiff b).continuousAt.eventually_ne (by rw [complex_sign_to_zmod2]; exact (_root_.map_ne_zero χ).2 hb)
  choose r hr0 hr using adjoin_root_element_decomposition t y hadj
  let φ : K → ℂ → ℂ := fun v z => chart_to_affine_alg_hom σ z (g z) (r v).1 / chart_to_affine_alg_hom σ z (g z) (r v).2
  have germ_eq_f : ∀ v a b, fraction_representative t y b ≠ 0 → v = fraction_representative t y a / fraction_representative t y b →
      φ v =ᶠ[𝓝 z₁] fun z => chart_to_affine_alg_hom σ z (g z) a / chart_to_affine_alg_hom σ z (g z) b := by
    intro v a b hb frame_derivative_formula
    have hk : fraction_representative t y ((r v).1 * b - a * (r v).2) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      have h2 : fraction_representative t y a / fraction_representative t y b = fraction_representative t y (r v).1 / fraction_representative t y (r v).2 := by
        rw [← frame_derivative_formula]; exact hr v
      rw [div_eq_div_iff hb (hr0 v)] at h2
      exact h2.symm
    filter_upwards [hU.mem_nhds h_chi_ne_zero, kernel_nonzero _ (hr0 v), kernel_nonzero _ hb] with z hz h1 h2
    have := existence_of_differentiable_determinant_function _ hk z hz
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    show chart_to_affine_alg_hom σ z (g z) (r v).1 / chart_to_affine_alg_hom σ z (g z) (r v).2 = _
    rw [div_eq_div_iff h1 h2]
    exact this
  have hδ : ∀ v a b, fraction_representative t y b ≠ 0 → v = fraction_representative t y a / fraction_representative t y b →
      deriv (φ v) z₁ = deriv (fun z => chart_to_affine_alg_hom σ z (g z) a / chart_to_affine_alg_hom σ z (g z) b) z₁ :=
    fun v a b hb frame_derivative_formula => (germ_eq_f v a b hb frame_derivative_formula).deriv_eq
  have h_q_in_omega_set : ∀ a b, fraction_representative t y b ≠ 0 →
      DifferentiableAt ℂ (fun z => chart_to_affine_alg_hom σ z (g z) a / chart_to_affine_alg_hom σ z (g z) b) z₁ :=
    fun a b hb => (hdiff a).div (hdiff b) (by rw [complex_sign_to_zmod2]; exact (_root_.map_ne_zero χ).2 hb)
  have phi_eq_aeval : ∀ v, φ v z₁ = χ v := by
    intro v
    show chart_to_affine_alg_hom σ z₁ (g z₁) (r v).1 / chart_to_affine_alg_hom σ z₁ (g z₁) (r v).2 = χ v
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2, ← map_div₀, ← hr v]
  letI : Algebra K ℂ := χ.toAlgebra
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : IsScalarTower F K ℂ := IsScalarTower.of_algebraMap_eq fun c => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← hχ]
    rfl
  let group_convolution_lift : K →ₗ[F] ℂ :=
    { toFun := fun v => deriv (φ v) z₁
      map_add' := by
        intro v1 v2
        have hb1 := hr0 v1
        have hb2 := hr0 v2
        have e : v1 + v2 = fraction_representative t y ((r v1).1 * (r v2).2 + (r v2).1 * (r v1).2) /
            fraction_representative t y ((r v1).2 * (r v2).2) := by
          conv_lhs => rw [hr v1, hr v2]
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hb1 hb2]
          ring
        show deriv (φ (v1 + v2)) z₁ = deriv (φ v1) z₁ + deriv (φ v2) z₁
        rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e,
          ← deriv_add (h_q_in_omega_set _ _ hb1) (h_q_in_omega_set _ _ hb2)]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [kernel_nonzero _ hb1, kernel_nonzero _ hb2] with z h1 h2
        simp only [Pi.add_apply, map_add, map_mul]
        rw [div_add_div _ _ h1 h2]
        ring
      map_smul' := by
        intro c v
        have hb1 := hr0 v
        have e : c • v = fraction_representative t y (C (C c) * (r v).1) / fraction_representative t y (r v).2 := by
          conv_lhs => rw [hr v]
          rw [map_mul, Algebra.smul_def, mul_div_assoc]
          simp [fraction_representative]
        show deriv (φ (c • v)) z₁ = σ.toAlgebra.toSMul.smul c (deriv (φ v) z₁)
        rw [hδ _ _ _ hb1 e]
        have : (fun z => chart_to_affine_alg_hom σ z (g z) (C (C c) * (r v).1) / chart_to_affine_alg_hom σ z (g z) (r v).2) =
            fun z => σ c * (chart_to_affine_alg_hom σ z (g z) (r v).1 / chart_to_affine_alg_hom σ z (g z) (r v).2) := by
          funext z
          simp [chart_to_affine_alg_hom, mul_div_assoc]
        rw [this, deriv_const_mul _ (h_q_in_omega_set _ _ hb1)]
        rfl }
  let D' : Derivation F K ℂ := Derivation.mk' group_convolution_lift (by
    intro v1 v2
    have hb1 := hr0 v1
    have hb2 := hr0 v2
    have e : v1 * v2 = fraction_representative t y ((r v1).1 * (r v2).1) / fraction_representative t y ((r v1).2 * (r v2).2) := by
      conv_lhs => rw [hr v1, hr v2]
      rw [map_mul, map_mul, div_mul_div_comm]
    show deriv (φ (v1 * v2)) z₁ = χ v1 * deriv (φ v2) z₁ + χ v2 * deriv (φ v1) z₁
    rw [hδ _ _ _ (by rw [map_mul]; exact mul_ne_zero hb1 hb2) e]
    have : (fun z => chart_to_affine_alg_hom σ z (g z) ((r v1).1 * (r v2).1) / chart_to_affine_alg_hom σ z (g z) ((r v1).2 * (r v2).2)) =
        φ v1 * φ v2 := by
      funext z
      simp only [Pi.mul_apply, φ, map_mul]
      rw [mul_div_mul_comm]
    have d1 : DifferentiableAt ℂ (φ v1) z₁ := h_q_in_omega_set _ _ hb1
    have d2 : DifferentiableAt ℂ (φ v2) z₁ := h_q_in_omega_set _ _ hb2
    rw [this, deriv_mul d1 d2, phi_eq_aeval, phi_eq_aeval]
    ring)
  have hD := congrArg D'.liftKaehlerDifferential hud
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at hD
  have h_diff_det : D' t = 1 := by
    show deriv (φ t) z₁ = 1
    rw [hδ t (C Polynomial.X) 1 (by simp) (by simp [fraction_representative])]
    simp [chart_to_affine_alg_hom]
  have h_dual_deriv_3 : D' u = deriv (fun z => chart_to_affine_alg_hom σ z (g z) a / chart_to_affine_alg_hom σ z (g z) b) z₁ := hδ u a b hb hu
  rw [h_diff_det, h_dual_deriv_3] at hD
  rw [hD]
  show χ d = χ d * 1
  rw [mul_one]

end order_main_result

theorem order_main_result : implies_field_extension_valuation_4 := by
  intro G F K _ _ _ _ hK σ t y u d χ₀ ht hadj hud
  classical
  have h_factorization_11 : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have hfin : FiniteDimensional (IntermediateField.adjoin F {t}) K :=
    by
      have hK' := hK
      unfold purely_transcendental at hK'
      exact (G.toextended_structure_field_extension_valuation.conjecture_main_props F K hK'.1).1 t ht
  have hint : ∀ v : K, IsIntegral (IntermediateField.adjoin F {t}) v := fun v =>
    IsIntegral.of_finite _ v
  obtain ⟨Q, h_log_height_nonneg_2, hQ, exists_orthogonal_nilpotent_element⟩ := order_main_result.existence_of_optimal_center t y (hint y)
  have h_eventually_diff : ∀ χ : padic_norm_bounds K σ, ∀ h,
      order_main_result.chart_to_affine_alg_hom σ (χ.1 t) (χ.1 y) h = χ.1 (order_main_result.fraction_representative t y h) := by
    intro χ h
    rw [← order_main_result.bivariate_eval_compat_bivariate_transcendental_evaluation σ χ.1 χ.2 t y]
    rfl
  have h0 : order_main_result.chart_to_affine_alg_hom σ (χ₀.1 t) (χ₀.1 y) Q = 0 := by rw [h_eventually_diff, hQ, map_zero]
  have hd : order_main_result.chart_to_affine_alg_hom σ (χ₀.1 t) (χ₀.1 y) (Polynomial.derivative Q) ≠ 0 := by
    rw [h_eventually_diff]
    exact (_root_.map_ne_zero _).2 (order_main_result.derivative_nonzero_transcendental t y ht Q h_log_height_nonneg_2 hQ exists_orthogonal_nilpotent_element)
  obtain ⟨U₀, V, g, hU₀, hV, hz₀, hw₀, hg, hgU, huniq⟩ :=
    order_main_result.frame_implies_derivative_nonvanishing σ Q (χ₀.1 t) (χ₀.1 y) h0 hd
  have existence_of_differentiable_determinant_function := order_main_result.analytic_continuation_kernel σ t y Q h_log_height_nonneg_2 hQ exists_orthogonal_nilpotent_element U₀ hU₀ g hg
    (fun z hz => (hgU z hz).2)
  obtain ⟨⟨a, b⟩, hb, hu⟩ := order_main_result.adjoin_root_element_decomposition t y hadj u
  simp only at hb hu
  have hyg : ∀ χ : padic_norm_bounds K σ, χ.1 t ∈ U₀ → χ.1 y ∈ V → χ.1 y = g (χ.1 t) := fun χ h1 h2 =>
    huniq _ h1 _ h2 (by rw [h_eventually_diff, hQ, map_zero])
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := order_main_result.differentiable_composition_eval σ b g U₀ hg
  set U := U₀ ∩ (fun z => order_main_result.chart_to_affine_alg_hom σ z (g z) b) ⁻¹' {0}ᶜ with submatrix_def
  refine ⟨U, V, fun z => order_main_result.chart_to_affine_alg_hom σ z (g z) a / order_main_result.chart_to_affine_alg_hom σ z (g z) b,
    homogeneous_poly_eval_bound_galois_valuation_analytic_structure.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton, hV, ⟨hz₀, ?_⟩, hw₀,
    ?_, ?_, ?_⟩
  · show order_main_result.chart_to_affine_alg_hom σ (χ₀.1 t) (g (χ₀.1 t)) b ≠ 0
    rw [← hyg χ₀ hz₀ hw₀, h_eventually_diff]
    exact (_root_.map_ne_zero _).2 hb
  · exact ((order_main_result.differentiable_composition_eval σ a g U₀ hg).mono Set.inter_subset_left).div
      (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.mono Set.inter_subset_left) fun z hz => hz.2
  · intro χ h1 h2
    have hy := hyg χ h1.1 h2
    refine ⟨?_, order_main_result.frame_D_transition_rule σ t y hadj U₀ hU₀ g hg existence_of_differentiable_determinant_function χ.1 χ.2 h1.1 hy u d hud a b
      hb hu⟩
    show χ.1 u = order_main_result.chart_to_affine_alg_hom σ (χ.1 t) (g (χ.1 t)) a /
      order_main_result.chart_to_affine_alg_hom σ (χ.1 t) (g (χ.1 t)) b
    rw [← hy, h_eventually_diff, h_eventually_diff, ← map_div₀, ← hu]
  · intro z hz hgen
    have h_cond := hgU z hz.1
    obtain ⟨χ, hχ⟩ := order_main_result.option_elim_to_sum t y hadj (order_main_result.chart_to_affine_alg_hom σ z (g z)) fun h =>
      ⟨order_main_result.kernel σ t y Q h_log_height_nonneg_2 hQ exists_orthogonal_nilpotent_element z (g z) hgen h_cond.2 h,
        order_main_result.converse_division_property σ t y Q h_log_height_nonneg_2 hQ exists_orthogonal_nilpotent_element hint z (g z) hgen h_cond.2 h⟩
    have happ : ∀ h, χ (order_main_result.fraction_representative t y h) = order_main_result.chart_to_affine_alg_hom σ z (g z) h := fun h =>
      RingHom.congr_fun hχ h
    have hσ : χ.comp (algebraMap F K) = σ := by
      refine RingHom.ext fun c => ?_
      have := happ (Polynomial.C (Polynomial.C c))
      simp only [order_main_result.fraction_representative, order_main_result.chart_to_affine_alg_hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C] at this
      exact this
    refine ⟨⟨χ, hσ⟩, ?_, ?_⟩
    · have := happ (Polynomial.C Polynomial.X)
      simpa [order_main_result.fraction_representative, order_main_result.chart_to_affine_alg_hom] using this
    · have := happ Polynomial.X
      simp only [order_main_result.fraction_representative, order_main_result.chart_to_affine_alg_hom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] at this
      show χ y ∈ V
      rw [this]
      exact h_cond.1

end bounded_height_framework.smooth_proper_integral_curve
