import Proofs.uniformization_admissibility

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.P
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses

def fast_growing_structure (φ : ℂ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, φ u ≤ C * Real.exp (C * u.im)

theorem exp_bound_monotone_in_C {C C' t : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (ht : 0 ≤ t) :
    C * Real.exp (C * t) ≤ C' * Real.exp (C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h ht)) (Real.exp_pos _).le h0

theorem exp_growth_bound_intro {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, φ u ≤ C * Real.exp (C * u.im)) : fast_growing_structure φ :=
  ⟨|C|, abs_nonneg C, fun u hu => (h u hu).trans (exp_bound_monotone_in_C (le_abs_self C) (abs_nonneg C) (le_of_lt hu))⟩

theorem fast_growing_structure.mono {φ ψ : ℂ → ℝ} (h : fast_growing_structure ψ) (k : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, φ u ≤ ψ u) : fast_growing_structure φ :=
  let ⟨C, h0, h1⟩ := h
  ⟨C, h0, fun u hu => (k u hu).trans (h1 u hu)⟩

theorem exp_growth_bound_const (c : ℝ) : fast_growing_structure fun _ => c :=
  ⟨|c|, abs_nonneg c, fun u hu => (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c)
    (Real.one_le_exp (mul_nonneg (abs_nonneg c) (le_of_lt hu))))⟩

theorem fast_growing_structure.add {φ ψ : ℂ → ℝ} (h : fast_growing_structure φ) (k : fast_growing_structure ψ) : fast_growing_structure fun u => φ u + ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, kappa_injective, matrix_right_inverse⟩ := k
  refine ⟨C + D, add_nonneg h0 kappa_injective, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  have a : Real.exp (C * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  have b : Real.exp (D * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  nlinarith [h1 u hu, matrix_right_inverse u hu, mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b kappa_injective]

theorem fast_growing_structure.mul {φ ψ : ℂ → ℝ} (h : fast_growing_structure φ) (k : fast_growing_structure ψ) (p : ∀ u, 0 ≤ ψ u) : fast_growing_structure fun u => φ u * ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, kappa_injective, matrix_right_inverse⟩ := k
  have cd := mul_nonneg h0 kappa_injective
  refine ⟨C * D + C + D, by linarith, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  refine (mul_le_mul (h1 u hu) (matrix_right_inverse u hu) (p u) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)

theorem exp_growth_bound_finset_sum {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℝ) (h : ∀ i, fast_growing_structure (φ i)) : fast_growing_structure fun u => ∑ i ∈ s, φ i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exp_growth_bound_const 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem exp_growth_bound_mv_poly_eval {d : Type} [Fintype d] {a : ℂ → d → ℂ} (h : fast_growing_structure fun u => ‖a u‖) (R : MvPolynomial d ℂ) :
    fast_growing_structure fun u => ‖MvPolynomial.eval (a u) R‖ := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using exp_growth_bound_const ‖c‖
  | add p q hp hq => exact (hp.add hq).mono fun u _ => by rw [map_add]; exact norm_add_le _ _
  | mul_X p i hp =>
    refine (hp.mul h fun _ => norm_nonneg _).mono fun u _ => ?_
    rw [map_mul, norm_mul, MvPolynomial.eval_X]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a u) i) (norm_nonneg _)

theorem root_bound_via_coefficients {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (q : MvPolynomial d ℂ) (w : d → ℂ) (y : ℂ)
    (h0 : MvPolynomial.eval w (P.leadingCoeff * q) ≠ 0) (h : eval_mod_p P w y = 0) :
    ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) *
      (‖MvPolynomial.eval w q‖ * ‖MvPolynomial.eval w (P.leadingCoeff * q)‖⁻¹) + 1 := by
  rw [map_mul] at h0
  have p_adic_prime_nonzero := left_ne_zero_of_mul h0
  have q0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul h0)
  have e1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) p_adic_prime_nonzero
  have e2 := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) p_adic_prime_nonzero
  have b := (Polynomial.IsRoot.norm_lt_cauchyBound (p := P.map (MvPolynomial.eval w))
    (Polynomial.leadingCoeff_ne_zero.1 (e1 ▸ p_adic_prime_nonzero)) h).le
  have s : (Finset.range P.natDegree).sup (fun i => ‖(P.map (MvPolynomial.eval w)).coeff i‖₊) ≤
      ∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖₊ := Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖MvPolynomial.eval w (P.coeff i)‖₊) (fun _ _ => zero_le) hi
  rw [Polynomial.cauchyBound, e1, e2] at b
  have k_leq_R_bound := b.trans (add_le_add (div_le_div_of_nonneg_right s zero_le) le_rfl)
  have card_le_two_pow_T : ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) /
      ‖MvPolynomial.eval w P.leadingCoeff‖ + 1 := by simpa using NNReal.coe_le_coe.2 k_leq_R_bound
  refine card_le_two_pow_T.trans_eq ?_
  rw [map_mul, norm_mul, mul_inv, mul_comm _ ‖MvPolynomial.eval w q‖⁻¹, mul_inv_cancel_left₀ q0, div_eq_mul_inv]

theorem factorization_exponent_stability_result : lift_decomposition_property := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.to_witness
  have g1 : fast_growing_structure fun u => ‖(β u).1‖ := exp_growth_bound_intro fun u hu => (hC u hu).1
  have g2 : fast_growing_structure fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := exp_growth_bound_intro fun u hu => (hC u hu).2
  have eta2_over_eta3_cubed : ∀ j, fast_growing_structure fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((exp_growth_bound_finset_sum (Finset.range (Q.P j).natDegree) _ fun i => exp_growth_bound_mv_poly_eval g1 ((Q.P j).coeff i)).mul
      ((exp_growth_bound_mv_poly_eval g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (exp_growth_bound_const 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := root_bound_via_coefficients (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.analytic u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := exp_growth_bound_finset_sum Finset.univ _ fun j : m => eta2_over_eta3_cubed (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := eta2_over_eta3_cubed (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem analytic_composition_basic_property : nonzero_set_preconnected := by
  intro κ _ D f ho hc hf u v hu boolean_component_weight hs ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_contra hn
  let l : ℂ → κ → ℂ := fun t => x + t • (y - x)
  have la : ∀ t, AnalyticAt ℂ l t := fun t => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have p_adic_prime_nonzero : l 0 = x := by simp [l]
  have l1 : l 1 = y := by simp [l]
  have pc : IsPreconnected (l ⁻¹' D) := by
    refine Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_
    have : l (a • s + b • t) = a • l s + b • l t := by
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    show l _ ∈ D
    rw [this]
    exact hc hs ht ha hb hab
  have ga : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' D) := fun t ht => (hf _ ht).comp (la t)
  have m0 : (0 : ℂ) ∈ l ⁻¹' D := by show l 0 ∈ D; rw [p_adic_prime_nonzero]; exact hx.1
  have m1 : (1 : ℂ) ∈ l ⁻¹' D := by show l 1 ∈ D; rw [l1]; exact hy.1
  have off : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → l t ∈ v → (l ⁻¹' u).indicator (f ∘ l) =ᶠ[𝓝 t] 0 := by
    intro t ht h0 htv
    filter_upwards [(la t).continuousAt.eventually (ho.mem_nhds ht), (ga t ht).continuousAt.eventually_ne h0,
      (la t).continuousAt.eventually (boolean_component_weight.mem_nhds htv)] with s a b c
    exact Set.indicator_of_notMem (fun k => hn ⟨l s, ⟨a, b⟩, k, c⟩) _
  have reg : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → AnalyticAt ℂ ((l ⁻¹' u).indicator (f ∘ l)) t := by
    intro t ht h0
    rcases hs ⟨ht, h0⟩ with k | k
    · refine (ga t ht).congr (((la t).continuousAt.eventually (hu.mem_nhds k)).mono fun s a => ?_)
      exact (Set.indicator_of_mem (show s ∈ l ⁻¹' u from a) _).symm
    · exact analyticAt_const.congr (off t ht h0 k).symm
  have pair_nb_condition : AnalyticOnNhd ℂ ((l ⁻¹' u).indicator (f ∘ l)) (l ⁻¹' D) := by
    intro t ht
    by_cases h0 : f (l t) = 0
    swap
    · exact reg t ht h0
    rcases (ga t ht).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact absurd (p_adic_prime_nonzero ▸ ga.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc ht k m0 : f x = 0) hx.2
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [k, ((la t).continuousAt.eventually (ho.mem_nhds ht)).filter_mono nhdsWithin_le_nhds]
        with s a b using (reg s b a).differentiableAt
    · have e : (l ⁻¹' u).indicator (f ∘ l) t = 0 := Set.indicator_apply_eq_zero.2 fun _ => h0
      rw [ContinuousAt, e]
      refine squeeze_zero_norm (fun s => norm_indicator_le_norm_self _ _) ?_
      have := (ga t ht).continuousAt.norm.tendsto
      rwa [show ‖(f ∘ l) t‖ = 0 from norm_eq_zero.2 h0] at this
  have := pair_nb_condition.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc m1
    (off 1 m1 (by rw [l1]; exact hy.2) (by rw [l1]; exact hyv)) m0
  rw [Set.indicator_of_mem (show (0 : ℂ) ∈ l ⁻¹' u by show l 0 ∈ u; rw [p_adic_prime_nonzero]; exact hxu)] at this
  exact hx.2 (p_adic_prime_nonzero ▸ this : f x = 0)

theorem analytic_composition_secondary_property : chart_reduction_hypotheses := by
  intro n0 _ G m _ U v1 C δ hδ hW hA hI
  let e := Fintype.equivFin (m ⊕ Option (finset_inr_univ G × topologically_generates G × topologically_generates G))
  let X : upper_triangle_function G → m ⊕ Option (finset_inr_univ G × topologically_generates G × topologically_generates G) → ℂ := fun v =>
    Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ fun p => C.B p.1 v p.2.1 p.2.2
  have mem_sup_iff_sub_mul : ∀ v, v ∈ C.W ↔ v ∈ U.Ω ∧ δ v ≠ 0 := fun v => by rw [hW]; rfl
  obtain ⟨x, hx⟩ : ∃ x : upper_triangle_function G → Fin _ → ℂ, ∀ v k, x v (e k) = X v k :=
    ⟨fun v k => X v (e.symm k), fun v k => by simp⟩
  have hx1 : ∀ v j, x v (e (.inl j)) = U.x v j := fun v j => hx v _
  have st : ∀ γ ∈ U.Γ, ∀ v ∈ C.W, extend_action γ v ∈ C.W := fun γ hγ v boolean_component_weight =>
    (mem_sup_iff_sub_mul _).2 ⟨(U.u_range_countable γ hγ v (C.sub boolean_component_weight)).1, by rw [(hI γ hγ v boolean_component_weight).1]; exact ((mem_sup_iff_sub_mul v).1 boolean_component_weight).2⟩
  let U' : proper_analytic_action_data G (Fin _) :=
    { Γ := U.Γ
      Ω := C.W
      x := x
      isOpen := C.isOpen
      unit_sum_preservation_hypothesis_r3 := fun γ hγ v boolean_component_weight => U.unit_sum_preservation_hypothesis_r3 γ hγ v (C.sub boolean_component_weight)
      u_range_countable := fun γ hγ v boolean_component_weight => ⟨st γ hγ v boolean_component_weight, funext fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx, X, (U.u_range_countable γ hγ v (C.sub boolean_component_weight)).2, (hI γ hγ v boolean_component_weight).1, (hI γ hγ v boolean_component_weight).2]⟩
      analytic := fun v boolean_component_weight => AnalyticAt.pi fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx]
        rcases k with j | _ | p
        · exact analyticAt_pi_iff.1 (U.analytic v (C.sub boolean_component_weight)) j
        · exact (hδ v (C.sub boolean_component_weight)).inv ((mem_sup_iff_sub_mul v).1 boolean_component_weight).2
        · exact C.matrix_analytic_on_2 p.1 p.2.1 p.2.2 v boolean_component_weight
      derivative_injectivity := fun v boolean_component_weight => ⟨fun p => e (.inl (C.f p)), by simpa only [hx1] using C.p_adic_lift_bound v boolean_component_weight⟩
      proper := fun K hK => by
        obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (e (.inl j))) (by fun_prop))
        obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
        refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v boolean_component_weight => (mem_sup_iff_sub_mul v).2 ⟨a1 boolean_component_weight.1, fun k => ?_⟩,
          a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
            a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v boolean_component_weight hk => ?_⟩
        · have : 1 ≤ M * ‖δ v‖ := boolean_component_weight.2
          rw [k, norm_zero, mul_zero] at this
          linarith
        · obtain ⟨γ, hγ, b⟩ := a3 v (C.sub boolean_component_weight) ⟨_, hk, funext fun j => hx1 v j⟩
          refine ⟨γ, hγ, b, ?_⟩
          show 1 ≤ M * ‖δ (extend_action γ v)‖
          have bound_iterated := (norm_le_pi_norm (x v) (e (.inr none))).trans (hM _ hk)
          rw [hx] at bound_iterated
          have k_leq_R_bound : ‖δ v‖⁻¹ ≤ M := by simpa [X] using bound_iterated
          rw [(hI γ hγ v boolean_component_weight).1]
          exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ((mem_sup_iff_sub_mul v).1 boolean_component_weight).2)).1 k_leq_R_bound }
  have hx2 : ∀ v j, U'.x v (e (.inl j)) = U.x v j := hx1
  let C' : analytic_connection_data U' v1 :=
    { tower_fixed_subgroup := C.tower_fixed_subgroup
      μ := C.μ
      f := fun p => e (.inl (C.f p))
      W := C.W
      B := C.B
      matrix_analytic := fun i j => (C.matrix_analytic i j).mono C.sub
      r_equivariance_under_sl2z := fun γ hγ v boolean_component_weight => C.r_equivariance_under_sl2z γ hγ v (C.sub boolean_component_weight)
      flag := fun v boolean_component_weight => C.flag v (C.sub boolean_component_weight)
      isOpen := C.isOpen
      mem := C.mem
      sub := subset_rfl
      p_adic_lift_bound := by simpa only [hx2] using C.p_adic_lift_bound
      analytic_on_nhd_2 := C.analytic_on_nhd_2
      ne := C.ne
      matrix_analytic_on_2 := C.matrix_analytic_on_2
      conn := by simpa only [hx2] using C.conn
      etale_nonvanishing_coefficient := fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx2, show ∀ v, U'.x v (e k) = X v k from fun v => hx v k]
        rcases k with j | _ | p
        · exact C.etale_nonvanishing_coefficient j
        · exact (n0 _ _ C.W _).2.2.2.1 δ hA fun v boolean_component_weight => ((mem_sup_iff_sub_mul v).1 boolean_component_weight).2
        · exact C.alg_dependence p.1 p.2.1 p.2.2
      alg_dependence := by simpa only [hx2] using C.alg_dependence }
  exact ⟨_, U', C', fun j => e (.inl j), rfl, rfl, rfl, rfl, rfl, rfl, hx1,
    fun k i j => ⟨e (.inr (some (k, i, j))), fun v => (hx v (.inr (some (k, i, j)))).symm⟩⟩

theorem analytic_composition_tertiary_property : analytic_extension_property_good_uniformization_hypotheses := by
  intro G m κ _ _ U δ ψ hδ hψ hI
  refine ⟨{
    Γ := U.Γ
    Ω := {v ∈ U.Ω | δ v ≠ 0}
    x := fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
    isOpen := hδ.continuousOn.isOpen_inter_preimage U.isOpen isOpen_ne
    unit_sum_preservation_hypothesis_r3 := fun γ hγ v boolean_component_weight => U.unit_sum_preservation_hypothesis_r3 γ hγ v boolean_component_weight.1
    u_range_countable := fun γ hγ v boolean_component_weight => ⟨⟨(U.u_range_countable γ hγ v boolean_component_weight.1).1, by rw [(hI γ hγ v boolean_component_weight.1 boolean_component_weight.2).1]; exact boolean_component_weight.2⟩, by
      simp only [(U.u_range_countable γ hγ v boolean_component_weight.1).2, (hI γ hγ v boolean_component_weight.1 boolean_component_weight.2).1, (hI γ hγ v boolean_component_weight.1 boolean_component_weight.2).2]⟩
    analytic := fun v boolean_component_weight => AnalyticAt.pi ?_
    derivative_injectivity := fun v boolean_component_weight => let ⟨f, hf⟩ := U.derivative_injectivity v boolean_component_weight.1; ⟨fun p => .inl (f p), hf⟩
    proper := fun K hK => ?_ }, rfl, rfl, rfl⟩
  · rintro (j | _ | k)
    · exact analyticAt_pi_iff.1 (U.analytic v boolean_component_weight.1) j
    · exact (hδ v boolean_component_weight.1).inv boolean_component_weight.2
    · exact analyticAt_pi_iff.1 (hψ v boolean_component_weight) k
  · obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (.inl j)) (by fun_prop))
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v boolean_component_weight => ⟨a1 boolean_component_weight.1, fun k => ?_⟩,
      a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
        a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v boolean_component_weight hk => ?_⟩
    · have : 1 ≤ M * ‖δ v‖ := boolean_component_weight.2
      rw [k, norm_zero, mul_zero] at this
      linarith
    · obtain ⟨γ, hγ, b⟩ := a3 v boolean_component_weight.1 ⟨_, hk, rfl⟩
      refine ⟨γ, hγ, b, ?_⟩
      show 1 ≤ M * ‖δ (extend_action γ v)‖
      have k_leq_R_bound : ‖δ v‖⁻¹ ≤ M := by simpa using (norm_le_pi_norm _ (Sum.inr none)).trans (hM _ hk)
      rw [(hI γ hγ v boolean_component_weight.1 boolean_component_weight.2).1]
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 boolean_component_weight.2)).1 k_leq_R_bound

theorem analyticAt_eval_mvPolynomial {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {v : E}
    (h : AnalyticAt ℂ ξ v) (R : MvPolynomial d ℂ) : AnalyticAt ℂ (fun y => MvPolynomial.eval (ξ y) R) v :=
  (AnalyticOnNhd.eval_mvPolynomial R _ trivial).comp h

theorem polynomial_of_analytic_is_analytic {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {φ : E → ℂ}
    {v : E} (h : AnalyticAt ℂ ξ v) (k : AnalyticAt ℂ φ v) (P : Polynomial (MvPolynomial d ℂ)) :
    AnalyticAt ℂ (fun y => eval_mod_p P (ξ y) (φ y)) v := by
  simp only [eval_mod_p, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_eval_mvPolynomial h _).fun_mul (k.fun_pow i)

theorem analytic_family_reindex_equiv {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} {φ : E → ℂ} (h : algebraic_dependence_symmetric_matrix_foundation D ξ φ) (e : d' ≃ d) :
    algebraic_dependence_symmetric_matrix_foundation D (fun w => ξ w ∘ e) φ := by
  obtain ⟨P, P0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename e.symm).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ e.symm.injective)).2 P0, fun w hw => ?_⟩
  rw [← hP w hw, eval_mod_p, eval_mod_p, Polynomial.map_map]
  congr 2
  ext <;> simp

theorem analytic_family_reindex_equiv_no_phi {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} (h : algebraically_independent_symmetric_matrix_foundation D ξ) (e : d' ≃ d) :
    algebraically_independent_symmetric_matrix_foundation D fun w => ξ w ∘ e := fun P hP =>
  MvPolynomial.rename_injective _ e.injective ((h _ fun w hw => by
    rw [MvPolynomial.eval_rename]; exact hP w hw).trans (map_zero _).symm)

theorem mv_poly_vanishes_near_point {d : Type} [Fintype d] {R : MvPolynomial d ℂ} {z : d → ℂ}
    (h : ∀ᶠ y in 𝓝 z, MvPolynomial.eval y R = 0) : R = 0 :=
  MvPolynomial.funext fun y => by
    rw [map_zero]
    exact (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ y)

theorem polynomial_divisibility_vanishing {d : Type} {P Q : Polynomial (MvPolynomial d ℂ)} {n : ℕ} (h : P ∣ Q ^ n) {w : d → ℂ} {y : ℂ}
    (k : eval_mod_p P w y = 0) : eval_mod_p Q w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (fun R => eval_mod_p R w y) hc
  simp only [eval_mod_p, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul] at this k ⊢
  rw [k, zero_mul] at this
  exact eq_zero_of_pow_eq_zero this

section
variable {G : ℕ} {m : Type} [Fintype m] (U : proper_analytic_action_data G m)

theorem analytic_at_section_map_exponential_growth_bounds_2 (f : finset_inr_univ G → m) {v : upper_triangle_function G} (boolean_component_weight : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.analytic v boolean_component_weight) (f p)

theorem inverse_satisfies_growth (symmetric_matrix_foundation_3 : analytic_inverse_function_theorem_symmetric_matrix_foundation_3) (f : finset_inr_univ G → m) {v : upper_triangle_function G} (boolean_component_weight : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : upper_triangle_function G → upper_triangle_function G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := symmetric_matrix_foundation_3 _ _ v (analytic_at_section_map_exponential_growth_bounds_2 U f boolean_component_weight) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact boolean_component_weight))
end

theorem zero_set_periodic_point_existence : periodic_point_hypotheses := by
  intro fill symmetric_matrix_foundation_3 f2 G m _ U f hc ⟨v1, hv1, hi⟩ hx
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, boolean_component_weight, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => analyticAt_eval_mvPolynomial (U.analytic y hy) b) hc boolean_component_weight ?_
    filter_upwards [(analyticAt_eval_mvPolynomial (U.analytic v boolean_component_weight) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds boolean_component_weight] with y one_le_y_x y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left one_le_y_x
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (finset_inr_univ G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (finset_inr_univ G)) _ pr rfl
    (f2 m _ _ (f ∘ e) pr (analytic_family_reindex_equiv_no_phi (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => analytic_family_reindex_equiv (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := inverse_satisfies_growth U symmetric_matrix_foundation_3 f hv1 hi
    refine mv_poly_vanishes_near_point (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, eval_mod_p P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, eval_mod_p, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v boolean_component_weight => ?_)
    rw [← ev]
    exact hP v boolean_component_weight
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.analytic.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, boolean_component_weight, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v boolean_component_weight (ball_subset_closedBall b)
    exact ⟨_, k, (U.u_range_countable γ hγ v boolean_component_weight).2⟩
  · rintro _ ⟨v, boolean_component_weight, rfl⟩ -
    let L : (Fin (Fintype.card (finset_inr_univ G)) → ℂ) →L[ℂ] upper_triangle_function G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using boolean_component_weight)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.analytic _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.analytic v boolean_component_weight).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', i_two_ge_one⟩ := U.derivative_injectivity v boolean_component_weight
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at i_two_ge_one
    rw [d2.fderiv]
    intro a b k
    have matrix_right_inverse : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have matrix_left_inverse : L a = L b := i_two_ge_one (by simp only [ContinuousLinearMap.comp_apply, matrix_right_inverse])
    funext i
    simpa [L] using congrFun matrix_left_inverse (e i)

theorem is_algebraic_transfer : subalgebra_membership_from_hypotheses := by
  intro finite_algebraic_independence_extraction_symmetric_matrix_founda common_multiple_exists symmetric_matrix_foundation_3 c1 f1 f2 l_fixes_vector_c scaling_factor_existence analytic_function_constant_on_lifts G m _ U P f one_point_weighted_sum_probabilistic_independence_bounds hc
  have part : ∀ j, algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) fun v => U.x v j := by
    intro j
    rcases U.Ω.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    obtain ⟨s, s1, s2⟩ := (finite_algebraic_independence_extraction_symmetric_matrix_founda _ m (MvPolynomial.zeroLocus ℂ P) id).1 (one_point_weighted_sum_probabilistic_independence_bounds.2 ▸ h0.image _)
    let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
    have t1 : algebraically_independent_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := analytic_family_reindex_equiv_no_phi s1 s.equivFin.symm
    have t2 : ∀ j, algebraic_dependence_symmetric_matrix_foundation (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
      analytic_family_reindex_equiv (s2 j) s.equivFin.symm
    choose R pair_relation_def hR using t2
    obtain ⟨Q, hQ⟩ := common_multiple_exists _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [pair_relation_def j, j.elim])
    have q_bracket_bound : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, eval_mod_p (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
      let ⟨_, _, k⟩ := hQ (.inl j)
      polynomial_divisibility_vanishing k (hR j z hz)
    obtain ⟨w_is_grade_zero, σ, bound_iterated, k_leq_R_bound⟩ := l_fixes_vector_c G m _ U Q _ i (by
      simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) one_point_weighted_sum_probabilistic_independence_bounds.2.subset q_bracket_bound fun w hw => by
      obtain ⟨z, integer_matrix_one, total_scale⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
        t1 q_bracket_bound w hw
      exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) integer_matrix_one, total_scale⟩
    have le : s.card ≤ Fintype.card (finset_inr_univ G) := by
      have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) w_is_grade_zero) w_is_grade_zero :=
        (analyticAt_fst.comp bound_iterated).differentiableAt.hasFDerivAt
      have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.analytic _ k_leq_R_bound.self_of_nhds.1.2.1) (i a)
        ).differentiableAt.hasFDerivAt
      have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) w_is_grade_zero d2 d1).unique
        ((hasFDerivAt_id w_is_grade_zero).congr_of_eventuallyEq (k_leq_R_bound.mono fun w hw => hw.2.2))
      have i_two_ge_one : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) w_is_grade_zero) := fun a b k => by
        have e1 := congrArg (fun L => L a) d3
        have e2 := congrArg (fun L => L b) d3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
        rw [← e1, ← e2]
        exact congrArg _ k
      simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) w_is_grade_zero).toLinearMap) i_two_ge_one
    obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (finset_inr_univ G)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
    obtain ⟨T, spec_condition_a, hT⟩ := (f2 m _ P i one_point_weighted_sum_probabilistic_independence_bounds.1 t1 fun j => ⟨R j, pair_relation_def j, hR j⟩).2
      fun a => MvPolynomial.X ((k a).elim j f)
    refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => spec_condition_a
      (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
        (map_zero _).symm)), fun v boolean_component_weight => ?_⟩
    have integer_matrix_one := (MvPolynomial.mem_zeroLocus_iff.1 (one_point_weighted_sum_probabilistic_independence_bounds.2.superset ⟨v, boolean_component_weight, rfl⟩)) _ hT
    rw [eval_mod_p, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← integer_matrix_one,
      MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext a
    rcases h : k a with _ | p <;> simp [h]
  refine ⟨part, fun v1 hv1 hi φ hφ hinv ht => ?_⟩
  choose R pair_relation_def hR using part
  obtain ⟨Q, hQ⟩ := common_multiple_exists _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [pair_relation_def j, j.elim])
  have unique_solution_bound : ∀ p ∈ analytic_solution_set U Q, sub_equiv_inductive U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, spec_condition_a, hT⟩ := analytic_function_constant_on_lifts G _ Empty Q.h _ U.Γ (c1 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : full_point G (finset_inr_univ G) Empty => p.2.1) (hφ _ (unique_solution_bound p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (unique_solution_bound p hp).2.1) fun β hβ => ht _ (scaling_factor_existence G m _ Empty U Q _ β unique_solution_bound hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) spec_condition_a,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => eval_mod_p (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v boolean_component_weight => polynomial_of_analytic_is_analytic (analytic_at_section_map_exponential_growth_bounds_2 U f boolean_component_weight) (hφ v boolean_component_weight) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := inverse_satisfies_growth U symmetric_matrix_foundation_3 f hv1 hi
  filter_upwards [a1, (analytic_at_section_map_exponential_growth_bounds_2 U f hv1).continuousAt.eventually a2.eventually_nhds] with v bound_iterated k_leq_R_bound
  simp only [eval_mod_p, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    k_leq_R_bound.self_of_nhds.1.prod analyticAt_const, by simp only [bound_iterated], ?_⟩
  filter_upwards [k_leq_R_bound, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact polynomial_divisibility_vanishing k this
  · exact j.elim

end theta_series_lie_algebra.good_uniformization_hypotheses.P
