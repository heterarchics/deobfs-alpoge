import Proofs.galois_descent_vanishing_transfer
import Proofs.integral_closure_valuation_subring

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.I
open Filter Topology Complex Asymptotics Function
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
variable {d : Type} {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}

theorem upper_half_plane_is_open_abc_covering_taylor : IsOpen bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const continuous_im
theorem upper_half_plane_is_connected : IsPreconnected bounded_coefficient_condition_bounded_growth_radical := (convex_halfSpace_im_gt 0).isPreconnected
theorem eventually_in_analytic_combinatorics : ∀ᶠ u in comap im atTop, u ∈ bounded_coefficient_condition_bounded_growth_radical := tendsto_comap.eventually (eventually_gt_atTop 0)

theorem mv_polynomial_aeval_continuous {R σ : Type} [CommRing R] [Algebra R ℂ] (c : MvPolynomial σ R) :
    Continuous fun t : σ → ℂ => MvPolynomial.aeval t c := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

theorem tail_span (h : AnalyticOnNhd ℂ f bounded_coefficient_condition_bounded_growth_radical) (h0 : ∀ᶠ u in comap im atTop, f u = 0) : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f u = 0 := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (eventually_comap.1 (h0.and eventually_in_analytic_combinatorics))
  exact h.eqOn_zero_of_preconnected_of_eventuallyEq_zero upper_half_plane_is_connected (z₀ := ⟨0, A + 1⟩)
    (hA _ (le_add_of_nonneg_right zero_le_one) _ rfl).2 (mem_of_superset
      ((isOpen_lt continuous_const continuous_im).mem_nhds (lt_add_one A)) fun u hu => (hA _ (le_of_lt hu) u rfl).1)

theorem periodic_on (h : analytic_function_algebraic_dependence r y f) : ∃ e : ℕ, 0 < e ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f (u + e) = f u := by
  classical
  obtain ⟨analytic, P, hP, h⟩ := h
  have sh : ∀ (k : ℝ), ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, u + k ∈ bounded_coefficient_condition_bounded_growth_radical := fun k u hu => by simpa [bounded_coefficient_condition_bounded_growth_radical] using hu
  have a2 : ∀ k : ℕ, AnalyticOnNhd ℂ (fun u => f (u + k)) bounded_coefficient_condition_bounded_growth_radical := fun k u hu =>
    (analytic _ (sh k u hu)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
  have hI : I ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical]
  by_contra H
  obtain ⟨u, h1, hu⟩ := (((Finset.range (P.natDegree + 1)).eventually_all (l := 𝓝[≠] I)).2 (fun j _ =>
    ((Finset.range j).eventually_all (p := fun (i : ℕ) u => ¬ f (u + j) = f (u + i))).2 fun i hi =>
      not_frequently.1 fun fr => H (by
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
        refine ⟨e + 1, e.succ_pos, fun u hu => ?_⟩
        convert (a2 _).eqOn_of_preconnected_of_frequently_eq (a2 i) upper_half_plane_is_connected hI fr (sh (-i) u hu) using 2
        all_goals push_cast; ring)) |>.and (nhdsWithin_le_nhds (upper_half_plane_is_open_abc_covering_taylor.mem_nhds hI))).exists
  have := (Finset.card_le_card_of_injOn (s := Finset.range (P.natDegree + 1)) (fun k : ℕ => f (u + k))
    (t := (P.map (MvPolynomial.aeval (zero_t r y u) : _ →ₐ[ℚ] ℂ).toRingHom).roots.toFinset) (fun k _ =>
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hP.map _).ne_zero).2 (by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← h _ (sh k u hu), show zero_t r y (u + ((k : ℝ) : ℂ)) =
          zero_t r y u by
            unfold zero_t ex
            rw [mul_add, exp_add, mul_comm _ ((k : ℝ) : ℂ), ofReal_natCast, exp_nat_mul_two_pi_mul_I, mul_one]]
        rfl))) fun i hi j hj e => by_contra fun h => (lt_or_gt_of_ne h).elim
      (fun h => h1 j hj i (Finset.mem_range.2 h) e.symm) fun h => h1 i hi j (Finset.mem_range.2 h) e).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  simp at this

theorem tendsto_shift_map : Tendsto (zero_t r y) (comap im atTop) (𝓝 fun i => i.elim 0 y) :=
  tendsto_pi_nhds.2 fun i => i.rec (by
    simpa [Periodic.qParam, zero_t, ex] using
      ((Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds).const_mul (r : ℂ))
    fun _ => tendsto_const_nhds

theorem bounded_on (h : analytic_function_algebraic_dependence r y f) : ∃ C, ∀ᶠ u in comap im atTop, ‖f u‖₊ ≤ C := by
  obtain ⟨-, P, hP, h⟩ := h
  choose C hC using fun k => (((mv_polynomial_aeval_continuous (P.coeff k)).tendsto _).comp
    (tendsto_shift_map (r := r) (y := y))).nnnorm.isBoundedUnder_le
  refine ⟨(Finset.range P.natDegree).sup C + 1, ?_⟩
  filter_upwards [eventually_in_analytic_combinatorics, (Finset.range P.natDegree).eventually_all.2 fun k _ => eventually_map.1 (hC k)]
    with u hu hc
  refine (Polynomial.IsRoot.norm_lt_cauchyBound (hP.map _).ne_zero
    ((Polynomial.eval_map _ _).trans (h u hu))).le.trans ?_
  rw [Polynomial.cauchyBound, (hP.map _).leadingCoeff, nnnorm_one, div_one, hP.natDegree_map]
  exact add_le_add (Finset.sup_mono_fun fun k hk => by rw [Polynomial.coeff_map]; exact hc k hk) le_rfl

theorem analytic_growth_rate_exists : analytic_growth_rate_existence := fun d _ r y f h ⟨u₁, h1, h2⟩ => by
  obtain ⟨e, he, p⟩ := periodic_on h
  obtain ⟨C, hC⟩ := bounded_on h
  have e0 : (0 : ℝ) < e := Nat.cast_pos.2 he
  have solve_linear_system : Periodic (bounded_coefficient_condition_bounded_growth_radical.indicator f) (e : ℝ) := fun u => by
    have : u + ((e : ℝ) : ℂ) ∈ bounded_coefficient_condition_bounded_growth_radical ↔ u ∈ bounded_coefficient_condition_bounded_growth_radical := by simp [bounded_coefficient_condition_bounded_growth_radical]
    by_cases hu : u ∈ bounded_coefficient_condition_bounded_growth_radical
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (this.2 hu), ofReal_natCast, p u hu]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (this.not.2 hu)]
  have zmod_two : ∀ᶠ u in comap im atTop, DifferentiableAt ℂ (bounded_coefficient_condition_bounded_growth_radical.indicator f) u := eventually_in_analytic_combinatorics.mono fun u hu =>
    (h.1 u hu).differentiableAt.congr_of_eventuallyEq (mem_of_superset (upper_half_plane_is_open_abc_covering_taylor.mem_nhds hu)
      fun v boolean_component_weight => Set.indicator_of_mem boolean_component_weight f)
  have uniform_scaling_bound : ∀ᶠ u in comap im atTop, Periodic.cuspFunction e (bounded_coefficient_condition_bounded_growth_radical.indicator f) (Periodic.qParam e u) = f u :=
    eventually_in_analytic_combinatorics.mono fun u hu => (solve_linear_system.eq_cuspFunction e0.ne' u).trans (Set.indicator_of_mem hu f)
  have q := (Periodic.qParam_tendsto e0).mono_right nhdsWithin_le_nhds
  obtain ⟨n, G, h_main_conjunction, G2, ad_cubed_eq_ad⟩ := (analyticAt_iff_eventually_differentiableAt.2 ((eventually_nhdsWithin_iff.1
    (solve_linear_system.eventually_differentiableAt_cuspFunction_nhds_ne_zero e0 zmod_two)).mono fun z hz => by
      obtain rfl | h0 := eq_or_ne z 0
      exacts [solve_linear_system.differentiableAt_cuspFunction_zero e0 zmod_two (IsBigO.of_bound C (hC.mono fun u hu =>
        (norm_indicator_le_norm_self f u).trans (by simpa using NNReal.coe_le_coe.2 hu))), hz h0]
    )).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h0 => h2 (tail_span h.1
      ((uniform_scaling_bound.and (q.eventually h0)).mono fun u hu => hu.1.symm.trans hu.2) u₁ h1)
  refine ⟨n / e, by positivity, G 0, G2, (h_main_conjunction.continuousAt.tendsto.comp q).congr' ?_⟩
  filter_upwards [uniform_scaling_bound, q.eventually ad_cubed_eq_ad] with u a b
  rw [← a, b, sub_zero, smul_eq_mul, show Periodic.qParam e u ^ n = ex (((n / e : ℚ) : ℂ) * u) by
    rw [Periodic.qParam, ← exp_nat_mul, ex]; push_cast; ring_nf, ex, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  rfl

def real_part_of_2i_mu (r : ℝ) (y : d → ℂ) : MvPolynomial (Option d) ℚ →+* (bounded_coefficient_condition_bounded_growth_radical → ℂ) :=
  Pi.ringHom fun u => (MvPolynomial.aeval (zero_t r y u) : _ →ₐ[ℚ] ℂ).toRingHom

theorem iff_analytic_integral : analytic_function_algebraic_dependence r y f ↔ AnalyticOnNhd ℂ f bounded_coefficient_condition_bounded_growth_radical ∧ (real_part_of_2i_mu r y).IsIntegralElem fun u => f u :=
  and_congr_right' (exists_congr fun P => and_congr_right' (Subtype.forall'.trans (Iff.trans
    (forall_congr' fun u => Eq.congr (Polynomial.hom_eval₂ P (real_part_of_2i_mu r y) (Pi.evalRingHom (fun _ => ℂ) u)
      fun u => f u).symm rfl) funext_iff.symm)))

theorem add_analytic_combinatorics (h : analytic_function_algebraic_dependence r y f) (h' : analytic_function_algebraic_dependence r y f') : analytic_function_algebraic_dependence r y (f + f') :=
  iff_analytic_integral.2 ⟨h.1.add h'.1, (iff_analytic_integral.1 h).2.add _ (iff_analytic_integral.1 h').2⟩
theorem mul_analytic_combinatorics (h : analytic_function_algebraic_dependence r y f) (h' : analytic_function_algebraic_dependence r y f') : analytic_function_algebraic_dependence r y (f * f') :=
  iff_analytic_integral.2 ⟨h.1.mul h'.1, (iff_analytic_integral.1 h).2.mul _ (iff_analytic_integral.1 h').2⟩
theorem neg_analytic_combinatorics (h : analytic_function_algebraic_dependence r y f) : analytic_function_algebraic_dependence r y (-f) := iff_analytic_integral.2 ⟨h.1.neg, (iff_analytic_integral.1 h).2.neg _⟩

theorem monomial_eval_analytic_combinatorics (c : MvPolynomial (Option d) ℚ) : analytic_function_algebraic_dependence r y fun u => MvPolynomial.aeval (zero_t r y u) c :=
  iff_analytic_integral.2 ⟨fun u _ => AnalyticAt.aeval_mvPolynomial (fun i => i.rec (by
    change AnalyticAt ℂ (fun u => r * exp (2 * Real.pi * I * u)) u
    fun_prop) fun _ => analyticAt_const) c, (real_part_of_2i_mu r y).isIntegralElem_map (x := c)⟩

theorem vanishing_on_all_points {u₀} (hu : u₀ ∈ bounded_coefficient_condition_bounded_growth_radical) (hi : AlgebraicIndependent ℚ (zero_t r y u₀)) (h : analytic_function_algebraic_dependence r y f) (h0 : f u₀ = 0) :
    ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, f u = 0 := by
  obtain ⟨analytic, P, hP, h⟩ := h
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP.ne_zero 0
  rw [map_zero, sub_zero] at q_bracket_bound pm_identity
  have : ContinuousAt (fun u => Q.eval₂ (MvPolynomial.aeval (zero_t r y u) : _ →ₐ[ℚ] ℂ).toRingHom (f u)) u₀ := by
    simp only [Polynomial.eval₂_eq_sum_range]
    exact tendsto_finset_sum _ fun k _ => ((monomial_eval_analytic_combinatorics _).1 u₀ hu).continuousAt.mul
      ((analytic u₀ hu).continuousAt.pow k)
  refine analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero upper_half_plane_is_connected hu ?_
  filter_upwards [upper_half_plane_is_open_abc_covering_taylor.mem_nhds hu, this.eventually_ne (y := 0) fun e => pm_identity (Polynomial.X_dvd_iff.2
    (hi.eq_zero_of_aeval_eq_zero _ (by rwa [h0, Polynomial.eval₂_at_zero] at e)))] with u a b
  have := h u a
  rw [q_bracket_bound, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_right b)

theorem valuation_subring_from_prime_ideal_valuation_galois_descent {u₀} (hu : u₀ ∈ bounded_coefficient_condition_bounded_growth_radical) (hi : AlgebraicIndependent ℚ (zero_t r y u₀)) : ∃ O : ValuationSubring ℂ,
    ∀ f f', analytic_function_algebraic_dependence r y f → analytic_function_algebraic_dependence r y f' → f' u₀ ≠ 0 →
      (f =O[comap im atTop] f' → O.valuation (f u₀) ≤ O.valuation (f' u₀)) ∧
      (f =o[comap im atTop] f' → O.valuation (f u₀) < O.valuation (f' u₀)) := by
  have a0 : analytic_function_algebraic_dependence r y fun _ => 0 := by simpa using monomial_eval_analytic_combinatorics (r := r) (y := y) 0
  have a1 : analytic_function_algebraic_dependence r y fun _ => 1 := by simpa using monomial_eval_analytic_combinatorics (r := r) (y := y) 1
  let B : Subring ℂ :=
    { carrier := {x | ∃ f f', analytic_function_algebraic_dependence r y f ∧ analytic_function_algebraic_dependence r y f' ∧ f' u₀ ≠ 0 ∧ x = f u₀ / f' u₀ ∧ f =O[comap im atTop] f'}
      zero_mem' := ⟨0, 1, a0, a1, one_ne_zero, (div_one _).symm, isBigO_zero _ _⟩
      one_mem' := ⟨1, 1, a1, a1, one_ne_zero, (div_one _).symm, isBigO_refl _ _⟩
      mul_mem' := by
        rintro _ _ ⟨f, f', a, a', n, rfl, o⟩ ⟨k, k', b, b', n', rfl, o'⟩
        exact ⟨_, _, mul_analytic_combinatorics a b, mul_analytic_combinatorics a' b', mul_ne_zero n n', div_mul_div_comm _ _ _ _, o.mul o'⟩
      add_mem' := by
        rintro _ _ ⟨f, f', a, a', n, rfl, o⟩ ⟨k, k', b, b', n', rfl, o'⟩
        exact ⟨_, _, add_analytic_combinatorics (mul_analytic_combinatorics a b') (mul_analytic_combinatorics a' b), mul_analytic_combinatorics a' b', mul_ne_zero n n', div_add_div _ _ n n',
          (o.mul (isBigO_refl k' _)).add ((isBigO_refl f' _).mul o')⟩
      neg_mem' := by
        rintro _ ⟨f, f', a, a', n, rfl, o⟩
        exact ⟨_, _, neg_analytic_combinatorics a, a', n, (neg_div _ _).symm, o.neg_left⟩ }
  let 𝔪 : Ideal B :=
    { carrier := {x | ∃ f f', analytic_function_algebraic_dependence r y f ∧ analytic_function_algebraic_dependence r y f' ∧ f' u₀ ≠ 0 ∧ x = f u₀ / f' u₀ ∧ f =o[comap im atTop] f'}
      zero_mem' := ⟨0, 1, a0, a1, one_ne_zero, (div_one _).symm, isLittleO_zero _ _⟩
      add_mem' := by
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨f, f', a, a', n, rfl, o⟩ ⟨k, k', b, b', n', rfl, o'⟩
        exact ⟨_, _, add_analytic_combinatorics (mul_analytic_combinatorics a b') (mul_analytic_combinatorics a' b), mul_analytic_combinatorics a' b', mul_ne_zero n n', div_add_div _ _ n n',
          (o.mul_isBigO (isBigO_refl k' _)).add ((isBigO_refl f' _).mul_isLittleO o')⟩
      smul_mem' := by
        rintro ⟨_, f, f', a, a', n, rfl, o⟩ ⟨_, _⟩ ⟨k, k', b, b', n', rfl, o'⟩
        exact ⟨_, _, mul_analytic_combinatorics a b, mul_analytic_combinatorics a' b', mul_ne_zero n n', div_mul_div_comm _ _ _ _,
          o.mul_isLittleO o'⟩ }
  obtain ⟨O, one_le_I_one, one_le_two_pow_nat⟩ := 𝔪.image_subset_nonunits_valuationSubring ((Ideal.ne_top_iff_one _).2 (by
    rintro ⟨f, f', a, a', n, e, o⟩
    have := vanishing_on_all_points hu hi (add_analytic_combinatorics a (neg_analytic_combinatorics a')) (add_neg_eq_zero.2 (eq_of_div_eq_one e.symm))
    exact isLittleO_irrefl (fun h => n (tail_span a'.1 (h.mono fun _ => not_not.1) u₀ hu)) (o.congr'
      (eventually_in_analytic_combinatorics.mono fun u hu => add_neg_eq_zero.1 (this u hu)) EventuallyEq.rfl)))
  refine ⟨O, fun f f' a a' n => ⟨fun o => ?_, fun o => ?_⟩⟩
  · rw [← div_le_one₀ ((Valuation.pos_iff _).2 n), ← map_div₀]
    exact (O.valuation_le_one_iff _).2 (one_le_I_one ⟨f, f', a, a', n, rfl, o⟩)
  · rw [← div_lt_one₀ ((Valuation.pos_iff _).2 n), ← map_div₀]
    exact O.mem_nonunits_iff.1 (one_le_two_pow_nat ⟨⟨_, f, f', a, a', n, rfl, o.isBigO⟩, ⟨f, f', a, a', n, rfl, o⟩, rfl⟩)

theorem ex_properties {ρ ρ' : ℚ} (h : ρ' < ρ) : (fun u => ex (ρ * u)) =o[comap im atTop] fun u => ex (ρ' * u) := by
  rw [← isLittleO_norm_norm]
  simp only [ex, norm_exp, Real.isLittleO_exp_comp_exp_comp]
  convert (tendsto_comap (f := im) (x := atTop)).const_mul_atTop (mul_pos Real.two_pi_pos
    (sub_pos.2 (Rat.cast_lt (K := ℝ).2 h))) using 2
  simp
  ring

theorem split {n : ℕ} (x : MvPolynomial (Fin (n + 1)) ℤ) :
    ∃ a b, x = MvPolynomial.rename Fin.succ a + MvPolynomial.X 0 * b := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨a', b', rfl⟩ := hq
    exact ⟨a + a', b + b', by rw [map_add]; ring⟩
  | mul_X p i hp =>
    refine i.cases ⟨0, p, by rw [map_zero]; ring⟩ fun i => ?_
    obtain ⟨a, b, rfl⟩ := hp
    exact ⟨a * MvPolynomial.X i, b * MvPolynomial.X i.succ, by rw [map_mul, MvPolynomial.rename_X]; ring⟩

theorem valuation_growth_ordering_holds : valuation_growth_ordering := fun n r y hr hy => by
  have : NeBot (comap im atTop) := atTop_neBot.comap_of_surj im_surjective
  have := (MvPolynomial.basisMonomials (Fin n) ℚ).repr.injective.countable
  have : Countable (Algebra.adjoin ℚ (Set.range y)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact Set.countable_range _
  obtain ⟨t, t1, t2⟩ := (((Algebraic.countable (Algebra.adjoin ℚ (Set.range y)) ℂ).preimage_of_injOn
    (f := fun t : ℝ => r * ex (t * I)) fun a _ b _ e => by
      simpa [ex, norm_exp, hr.ne', Real.pi_ne_zero] using congrArg norm e).dense_compl ℝ).exists_mem_open
      (isOpen_Ioi (a := 0)) Set.nonempty_Ioi
  have hu : t * I ∈ bounded_coefficient_condition_bounded_growth_radical := by simpa [bounded_coefficient_condition_bounded_growth_radical] using t2
  have hi : AlgebraicIndependent ℚ (zero_t r y (t * I)) := (hy.option_iff_transcendental _).2 t1
  obtain ⟨O, H⟩ := valuation_subring_from_prime_ideal_valuation_galois_descent hu hi
  have ne : ∀ {f k : ℂ → ℂ} {c}, analytic_function_algebraic_dependence r y f → c ≠ 0 → Tendsto (fun u => f u / k u) (comap im atTop) (𝓝 c) →
      f (t * I) ≠ 0 := fun a c0 l e => c0 (tendsto_nhds_unique l (tendsto_const_nhds.congr'
    (eventually_in_analytic_combinatorics.mono fun u h => by simp only [vanishing_on_all_points hu hi a e u h, zero_div])))
  refine ⟨_, hi, O, fun x => ?_, hu, fun f => vanishing_on_all_points hu hi, fun f f' ρ ρ' a a' ⟨c, c0, l⟩ ⟨c', h_obtained_2, l'⟩ => ?_⟩
  · have a := monomial_eval_analytic_combinatorics (r := r) (y := y) (MvPolynomial.rename (finSuccEquiv n)
      (MvPolynomial.map (algebraMap ℤ ℚ) x))
    have l := ((mv_polynomial_aeval_continuous (MvPolynomial.rename (finSuccEquiv n) x)).tendsto _).comp (tendsto_shift_map (r := r) (y := y))
    have a1 := monomial_eval_analytic_combinatorics (r := r) (y := y) 1
    simp only [MvPolynomial.aeval_rename, MvPolynomial.aeval_map_algebraMap, comp_def, map_one] at a l a1
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := H _ _ a a1 one_ne_zero
    rw [map_one] at matrix_right_inverse matrix_left_inverse
    refine ⟨(O.valuation_le_one_iff _).1 (matrix_right_inverse (l.isBigO_one ℂ)), fun h => by_contra fun h0 => ?_, ?_⟩
    · have c0 : MvPolynomial.aeval (fun i => (finSuccEquiv n i).elim 0 y) x ≠ 0 := fun e => h0 (by
        obtain ⟨p, b, rfl⟩ := split x
        rw [show p = 0 from linear_recurrence_and_polynomial_bounds.alg_indep_injective hy (by simpa [MvPolynomial.aeval_rename, comp_def] using e), map_zero,
          zero_add]
        exact dvd_mul_right _ _)
      exact h.not_ge ((map_one _).ge.trans ((H _ _ a1 a (ne (k := 1) a c0 (by simpa using l))).1
        (isTheta_of_div_tendsto_nhds_ne_zero (by simpa using l) c0).1))
    · rintro ⟨b, rfl⟩
      exact matrix_left_inverse ((isLittleO_one_iff ℂ).2 (by simpa using l))
  · have s := isTheta_of_div_tendsto_nhds_ne_zero l c0
    have s' := isTheta_of_div_tendsto_nhds_ne_zero l' h_obtained_2
    refine ⟨fun h => not_lt.1 fun h' => h.not_gt ((H _ _ a' a (ne a c0 l)).2
      ((s'.2.trans_isLittleO (ex_properties h')).trans_isBigO s.1)), fun h => (H _ _ a a' (ne a' h_obtained_2 l')).1
      ((s.2.trans ?_).trans s'.1)⟩
    obtain rfl | h := h.eq_or_lt
    exacts [isBigO_refl _ _, (ex_properties h).isBigO]

end matrix_quadratic_form_bounds.number_theoretic_transfer.I
