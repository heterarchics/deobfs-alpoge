import Mathlib
import Proofs.multivariate_system_framework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.multivariate_system_framework.analytic_polynomial_strata

noncomputable section

open Filter Topology ideal_geometry_conjectures.F ideal_geometry_conjectures.multivariate_system_framework

theorem eval_congr_of_vars_agree {σ : Type} {P : MvPolynomial σ ℂ} {a b : σ → ℂ}
    (h : ∀ i ∈ P.vars, a i = b i) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  show MvPolynomial.eval₂ (RingHom.id ℂ) a P = MvPolynomial.eval₂ (RingHom.id ℂ) b P
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  exact h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)

theorem continuousAt_finite_range_locally_constant {φ : ℂ → ℂ} (hφ : ContinuousAt φ 0) {R : Set ℂ} (hR : R.Finite)
    (h : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ R) : ∀ᶠ u in 𝓝 (0 : ℂ), φ u = φ 0 := by
  have hc : IsClosed (R \ {φ 0}) := (hR.subset Set.sdiff_subset).isClosed
  have ho : (R \ {φ 0})ᶜ ∈ 𝓝 (φ 0) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h, hφ.preimage_mem_nhds ho] with u h1 h2
  by_contra kernel_nonzero
  exact h2 ⟨h1, kernel_nonzero⟩

theorem aeval_coeff_eq_eval_derivative {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (c : ι → ℂ)
    (P : MvPolynomial ι ℂ) :
    (MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P).coeff (P.degreeOf j) = MvPolynomial.eval c (remove_variable_part j P) := by
  have e1 : MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P = ∑ μ ∈ P.support, MvPolynomial.aeval (fun e => if e = j then
        (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e)) (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e1, Polynomial.finsetSum_coeff]
  unfold remove_variable_part
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if i = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c i)) ^ μ i = Polynomial.C (∏ i ∈ Finset.univ.erase j, c i ^ μ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi), map_pow]
  have h2 : ∏ i ∈ Finset.univ.erase j, c i ^ (Finsupp.update μ j 0) i =
      ∏ i ∈ Finset.univ.erase j, c i ^ μ i :=
    Finset.prod_congr rfl fun i hi => by rw [Finsupp.update_apply, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, if_pos rfl, Finsupp.update_apply, if_pos rfl, pow_zero, one_mul,
    Polynomial.algebraMap_eq, mul_left_comm, ← Polynomial.C_mul, mul_comm,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : μ j = P.degreeOf j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem finsupp_update_zero_inj_analytic_polynomial_strata {ι : Type} [DecidableEq ι] (j : ι) {μ ν : ι →₀ ℕ} (hj : μ j = ν j)
    (h : Finsupp.update μ j 0 = Finsupp.update ν j 0) : μ = ν := by
  ext i
  by_cases hi : i = j
  · subst hi
    exact hj
  · have := congrArg (fun f : ι →₀ ℕ => f i) h
    simp only [Finsupp.update_apply, if_neg hi] at this
    exact this

theorem decompose_j_nonzero {ι : Type} [DecidableEq ι] (j : ι) {G : MvPolynomial ι ℂ} (hG : G ≠ 0) :
    remove_variable_part j G ≠ 0 := by
  have kernel_nonzero : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  obtain ⟨mu_is_nonzero, hμ0, hsup⟩ := Finset.exists_mem_eq_sup G.support kernel_nonzero (fun μ => μ j)
  have hd : mu_is_nonzero j = G.degreeOf j := by rw [MvPolynomial.degreeOf_eq_sup, hsup]
  have hmem : mu_is_nonzero ∈ G.support.filter (fun μ => μ j = G.degreeOf j) := Finset.mem_filter.2 ⟨hμ0, hd⟩
  intro h0
  have hc := congrArg (fun p : MvPolynomial _ _ => p.coeff (Finsupp.update mu_is_nonzero j 0)) h0
  unfold remove_variable_part at hc
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single mu_is_nonzero, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at hc
  · exact (MvPolynomial.mem_support_iff.1 hμ0) hc
  · intro μ hμ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne'
    refine finsupp_update_zero_inj_analytic_polynomial_strata j ?_ heq
    rw [(Finset.mem_filter.1 hμ).2, hd]
  · intro h
    exact absurd hmem h

theorem derivative_vars_subset {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (remove_variable_part j G).vars ⊆ G.vars.erase j := by
  unfold remove_variable_part
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  refine Finset.biUnion_subset.2 fun μ hμ => ?_
  have hμs := (Finset.mem_filter.1 hμ).1
  by_cases hc : G.coeff μ = 0
  · rw [hc, map_zero]
    simp
  · rw [MvPolynomial.vars_monomial hc, Finsupp.support_update_zero]
    intro i hi
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨μ, hμs, hi.2⟩⟩

theorem derivative_total_degree_le {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (remove_variable_part j G).totalDegree ≤ G.totalDegree := by
  unfold remove_variable_part
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  have hμs := (Finset.mem_filter.1 hμ).1
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 := Finsupp.sum_update_add μ j 0 (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 := MvPolynomial.le_totalDegree hμs
  show (Finsupp.update μ j 0).sum (fun _ e => e) ≤ _
  omega

theorem analyticAt_eval_mvPolynomial {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (P : MvPolynomial σ ℂ) {φ : E → σ → ℂ} {x : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x) :
    AnalyticAt ℂ (fun v => MvPolynomial.eval (φ v) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hφ i)

def vanishing_ideal_analytic_polynomial_strata {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} (φ : E → σ → ℂ)
    (x0 : E) : Ideal (MvPolynomial σ ℂ) where
  carrier := {F | ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0}
  zero_mem' := Filter.Eventually.of_forall fun v => by simp
  add_mem' := by
    intro F G hF hG
    filter_upwards [hF, hG] with v h1 h2
    simp [h1, h2]
  smul_mem' := by
    intro c F hF
    filter_upwards [hF] with v h1
    simp [h1]

theorem vanishing_ideal_mem_iff_analytic_polynomial_strata {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    {φ : E → σ → ℂ} {x0 : E} {F : MvPolynomial σ ℂ} :
    F ∈ vanishing_ideal_analytic_polynomial_strata φ x0 ↔ ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0 := Iff.rfl

theorem vanishing_ideal_isPrime {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} [Finite σ]
    {φ : E → σ → ℂ} {x0 : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x0) :
    (vanishing_ideal_analytic_polynomial_strata φ x0).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata] at h
    obtain ⟨v, ratio_le_sum_cross⟩ := h.exists
    simp at ratio_le_sum_cross
  · intro F G hFG
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata] at hFG ⊢
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata]
    have hA : ∀ᶠ v in 𝓝 x0, ∀ i, AnalyticAt ℂ (fun v => φ v i) v :=
      Filter.eventually_all.2 fun i => (hφ i).eventually_analyticAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hFG)
    have h_polarization : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 hε
    have h_analytic_on_ball : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) F) (Metric.ball x0 ε) :=
      fun v ratio_le_sum_cross => analyticAt_eval_mvPolynomial F (hball v ratio_le_sum_cross).1
    have h_analytic_on_ball_4 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) G) (Metric.ball x0 ε) :=
      fun v ratio_le_sum_cross => analyticAt_eval_mvPolynomial G (hball v ratio_le_sum_cross).1
    by_cases hF : ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0
    · exact Or.inl hF
    · right
      refine Filter.mem_of_superset h_polarization fun v ratio_le_sum_cross => ?_
      by_contra hG
      have h_continuous_on_5 : ∀ᶠ u in 𝓝 v, MvPolynomial.eval (φ u) G ≠ 0 :=
        (h_analytic_on_ball_4 v ratio_le_sum_cross).continuousAt.eventually_ne hG
      have h_f : (fun u => MvPolynomial.eval (φ u) F) =ᶠ[𝓝 v] 0 := by
        filter_upwards [h_continuous_on_5, Metric.isOpen_ball.mem_nhds ratio_le_sum_cross] with u h1 h2
        have h3 := (hball u h2).2
        rw [map_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right h1
      have q_exists := h_analytic_on_ball.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x0 ε).isPreconnected ratio_le_sum_cross h_f
      exact hF (Filter.mem_of_superset h_polarization fun u hu => q_exists hu)

theorem analytic_curve_intersection {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    {P Q : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPa : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, a s] P = 0)
    (hQb : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, b s] Q = 0) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![a s, b s] H = 0 := by
  by_contra hcon
  push Not at hcon
  let φ : ℂ → Fin 3 → ℂ := fun s => ![s, a s, b s]
  have hφ : ∀ i, AnalyticAt ℂ (fun s => φ s i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact ha
    · exact hb
  let I := vanishing_ideal_analytic_polynomial_strata φ 0
  have hIp : I.IsPrime := vanishing_ideal_isPrime hφ
  let A := MvPolynomial (Fin 3) ℂ ⧸ I
  let mk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have main_conjunction_third_group_holds : ∀ F, mk F = 0 ↔ F ∈ I := fun F => Ideal.Quotient.eq_zero_iff_mem
  have aeval_eq_mk : ∀ F, MvPolynomial.aeval (fun i => mk (MvPolynomial.X i)) F = mk F := fun F =>
    (congrArg (fun ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A => ψ F) (MvPolynomial.aeval_unique mk)).symm
  have h_aeval_eq_15 : ∀ (f : Fin 2 → Fin 3) (H : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval (fun i => mk (MvPolynomial.X (f i))) H = mk (MvPolynomial.rename f H) := by
    intro f H
    rw [← aeval_eq_mk, MvPolynomial.aeval_rename]
    rfl
  let h_prime_order : A := mk (MvPolynomial.X 0)
  let α : A := mk (MvPolynomial.X 1)
  let β : A := mk (MvPolynomial.X 2)
  let M := AlgebraicIndependent.matroid ℂ A
  have pred_trace : Transcendental ℂ h_prime_order := by
    rintro ⟨p, hp, hp0⟩
    apply hp
    have h1 : Polynomial.aeval h_prime_order p = mk (Polynomial.aeval (MvPolynomial.X 0) p) :=
      Polynomial.aeval_algHom_apply mk (MvPolynomial.X 0) p
    rw [h1, main_conjunction_third_group_holds, vanishing_ideal_mem_iff_analytic_polynomial_strata] at hp0
    have h2 : ∀ s, MvPolynomial.eval (φ s) (Polynomial.aeval (MvPolynomial.X 0) p) = p.eval s := by
      intro s
      have h3 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) (φ s)) (MvPolynomial.X 0) p
      rw [MvPolynomial.aeval_X] at h3
      show (MvPolynomial.aeval (R := ℂ) (φ s)) _ = _
      rw [← h3, Polynomial.coe_aeval_eq_eval]
      rfl
    have hpa : AnalyticOnNhd ℂ (fun s => p.eval s) Set.univ := fun s _ =>
      (Polynomial.differentiable p).analyticAt s
    have hz := hpa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (hp0.mono fun s hs => by
        show Polynomial.eval s p = 0
        rw [← h2 s]
        exact hs)
    exact Polynomial.funext fun r => by simpa using hz (Set.mem_univ r)
  have h_indep_set : M.Indep {h_prime_order} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_unique_type_iff).2 pred_trace
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ (c : A) (j : Fin 3) (R : MvPolynomial (Fin 2) ℂ), c = mk (MvPolynomial.X j) → R ≠ 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, φ s j] R = 0) → c ∈ M.closure {h_prime_order} := by
    intro c j R hc hR r_expression
    by_cases hcs : c = h_prime_order
    · rw [hcs]
      exact M.subset_closure {h_prime_order} (Set.subset_univ _) (Set.mem_singleton _)
    have hnot : ¬ AlgebraicIndepOn ℂ id (insert c {h_prime_order}) := by
      intro opaque_X_property_from_group_data
      let gg : Fin 2 → (insert c {h_prime_order} : Set A) := ![⟨h_prime_order, by simp⟩, ⟨c, by simp⟩]
      have hgg : Function.Injective gg := by
        intro choice_I2_lower_bound choice_alpha_exponential_bound h
        fin_cases choice_I2_lower_bound <;> fin_cases choice_alpha_exponential_bound
        · rfl
        · exact absurd (congrArg Subtype.val h).symm hcs
        · exact absurd (congrArg Subtype.val h) hcs
        · rfl
      have h2 := opaque_X_property_from_group_data.comp gg hgg
      have h3 : MvPolynomial.aeval ((fun x : (insert c {h_prime_order} : Set A) => id (x : A)) ∘ gg) R = 0 := by
        have e : ((fun x : (insert c {h_prime_order} : Set A) => id (x : A)) ∘ gg) =
            fun i => mk (MvPolynomial.X (![0, j] i)) := by
          funext i
          fin_cases i
          · rfl
          · exact hc
        rw [e, h_aeval_eq_15, main_conjunction_third_group_holds, vanishing_ideal_mem_iff_analytic_polynomial_strata]
        refine r_expression.mono fun s hs => ?_
        rw [MvPolynomial.eval_rename]
        have e2 : φ s ∘ ![0, j] = ![s, φ s j] := by
          funext i
          fin_cases i <;> rfl
        rw [e2]
        exact hs
      exact hR ((algebraicIndependent_iff.1 h2) R h3)
    rw [AlgebraicIndepOn.insert_iff (by simpa using hcs)] at hnot
    have implies_hecke_eigenvec_and_sl2_triple_3 : IsAlgebraic (Algebra.adjoin ℂ (id '' {h_prime_order})) c := by
      by_contra h
      exact hnot ⟨h_indep_set, h⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    rw [Set.image_id] at implies_hecke_eigenvec_and_sl2_triple_3
    exact implies_hecke_eigenvec_and_sl2_triple_3
  have hα := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat α 1 P rfl hP (hPa.mono fun s hs => hs)
  have hβ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat β 2 Q rfl hQ (hQb.mono fun s hs => hs)
  have weighted_monomial_function : AlgebraicIndependent ℂ ![α, β] := by
    rw [algebraicIndependent_iff]
    intro H hH
    have e : ![α, β] = fun i => mk (MvPolynomial.X (![1, 2] i)) := by
      funext i
      fin_cases i <;> rfl
    rw [e, h_aeval_eq_15, main_conjunction_third_group_holds, vanishing_ideal_mem_iff_analytic_polynomial_strata] at hH
    by_contra h_alg_indep_apply
    exact hcon H h_alg_indep_apply (hH.mono fun s hs => by
      rw [MvPolynomial.eval_rename] at hs
      have e2 : φ s ∘ ![1, 2] = ![a s, b s] := by
        funext i
        fin_cases i <;> rfl
      rw [e2] at hs
      exact fun h => h hs)
  have kernel_nonzero : α ≠ β := fun h => by
    have := weighted_monomial_function.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hrange : Set.range ![α, β] = {α, β} := by
    ext c
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have h_indep_5 : M.Indep {α, β} := by
    rw [← hrange, AlgebraicIndependent.matroid_indep_iff]
    exact weighted_monomial_function.to_subtype_range
  have h1 : M.eRk {α, β} = 2 := by rw [h_indep_5.eRk_eq_encard, Set.encard_pair kernel_nonzero]
  have h2 : M.eRk {α, β} ≤ 1 := by
    calc M.eRk {α, β} ≤ M.eRk (M.closure {h_prime_order}) :=
          M.eRk_mono (Set.pair_subset hα hβ)
      _ = M.eRk {h_prime_order} := M.eRk_closure_eq _
      _ ≤ ({h_prime_order} : Set A).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton _
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem analyticAt_comp_linearMap {W E F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : W → E} {w : W} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analyticAt_fst_component {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {prime_ideal_with_homogeneous_conditions ℓ : ℕ} (j : Fin prime_ideal_with_homogeneous_conditions)
    {u : W → X prime_ideal_with_homogeneous_conditions ℓ} {w : W} (hu : AnalyticAt ℂ u w) : AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analyticAt_comp_linearMap ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin prime_ideal_with_homogeneous_conditions → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this
theorem aeval_aeval_comp {σ τ B : Type} [CommRing B] [Algebra ℂ B] (ψ : σ → MvPolynomial τ ℂ)
    (z : τ → B) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P := by
  have h := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] B => φ P)
    (MvPolynomial.comp_aeval (R := ℂ) (f := ψ) (MvPolynomial.aeval z))
  exact h

theorem eval_aeval_commutes_analytic_polynomial_strata {σ τ : Type} (ψ : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (ψ i)) P := by
  show MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P
  exact aeval_aeval_comp ψ z P

theorem vanishing_polynomial_is_zero {ι : Type} [DecidableEq ι] {k : ℕ} {T' : ℝ} (hT' : T' ≠ 0) {h_k_bound_3 : Fin k → ι}
    (hinj : Function.Injective h_k_bound_3) (germ_at_zero base : ι → ℂ) {h_matrix_3 : (Fin k → ℂ) → ι → ℂ}
    (left_kernel_of_one_minus_eps : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), ∀ i,
      h_matrix_3 v (h_k_bound_3 i) = germ_at_zero (h_k_bound_3 i) + ((T' : ℝ) : ℂ) * (base (h_k_bound_3 i) + v i))
    {F : MvPolynomial ι ℂ} (vars_subset_s : F.vars ⊆ Finset.univ.image h_k_bound_3)
    (hF : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MvPolynomial.eval (h_matrix_3 v) F = 0) : F = 0 := by
  classical
  let w : (Fin k → ℂ) → ι → ℂ := fun v e =>
    if h : ∃ i, h_k_bound_3 i = e then germ_at_zero e + ((T' : ℝ) : ℂ) * (base e + v h.choose) else 0
  have hw : ∀ v i, w v (h_k_bound_3 i) = germ_at_zero (h_k_bound_3 i) + ((T' : ℝ) : ℂ) * (base (h_k_bound_3 i) + v i) := by
    intro v i
    have h : ∃ i', h_k_bound_3 i' = h_k_bound_3 i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [hinj h.choose_spec]
  have h_log_height_bound_16 : ∀ (a b : ι → ℂ), (∀ i, a (h_k_bound_3 i) = b (h_k_bound_3 i)) →
      MvPolynomial.eval a F = MvPolynomial.eval b F := by
    intro a b hab
    apply eval_congr_of_vars_agree
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_subset_s he)
    exact hab i
  have han : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (w v) F) Set.univ := by
    intro v _
    apply analyticAt_eval_mvPolynomial
    intro e
    by_cases h : ∃ i, h_k_bound_3 i = e
    · simp only [w, dif_pos h]
      have hp : AnalyticAt ℂ (fun v : Fin k → ℂ => v h.choose) v :=
        (ContinuousLinearMap.proj h.choose : (Fin k → ℂ) →L[ℂ] ℂ).analyticAt v
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add hp))
    · simp only [w, dif_neg h]
      exact analyticAt_const
  have aeval_homogeneous_scaling_independence_valuation : (fun v => MvPolynomial.eval (w v) F) =ᶠ[𝓝 0] 0 := by
    filter_upwards [left_kernel_of_one_minus_eps, hF] with v h1 h2
    rw [Pi.zero_apply, ← h2]
    exact h_log_height_bound_16 _ _ fun i => by rw [hw, h1]
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) aeval_homogeneous_scaling_independence_valuation
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have h_is_closed_t : ((T' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  let va : Fin k → ℂ := fun i => (a (h_k_bound_3 i) - germ_at_zero (h_k_bound_3 i)) / ((T' : ℝ) : ℂ) - base (h_k_bound_3 i)
  have hva : ∀ i, a (h_k_bound_3 i) = w va (h_k_bound_3 i) := by
    intro i
    rw [hw]
    have hq := mul_div_cancel₀ (a (h_k_bound_3 i) - germ_at_zero (h_k_bound_3 i)) h_is_closed_t
    simp only [va]
    linear_combination (-1 : ℂ) * hq
  rw [h_log_height_bound_16 a (w va) hva]
  exact hz (Set.mem_univ va)

theorem prime_ideal_cardinality_bound_analytic_polynomial_strata (hC : ideal_geometry_conjectures.B.zero_set_finiteness_bound_power_series_weighted_norm_framework) {ι : Type} [Fintype ι] [DecidableEq ι] (eisenstein_lambert_series : Finset ι)
    (δ : ℕ) (hδ : 1 ≤ δ) (G : ι → MvPolynomial ι ℂ)
    (hG : ∀ j, j ∉ eisenstein_lambert_series → G j ≠ 0 ∧ (G j).vars ⊆ insert j eisenstein_lambert_series ∧ (G j).totalDegree ≤ δ)
    (Ps : Finset (Ideal (MvPolynomial ι ℂ)))
    (hPs : ∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ eisenstein_lambert_series → G j ∈ P) ∧
      ∀ F : MvPolynomial ι ℂ, F.vars ⊆ eisenstein_lambert_series → F ∈ P → F = 0) :
    Ps.card ≤ δ ^ (Fintype.card ι) := by
  have hG' : ∀ j, j ∉ eisenstein_lambert_series → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑eisenstein_lambert_series : Set ι)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC ι eisenstein_lambert_series δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial ι ℂ))) ⊆ ideal_geometry_conjectures.B.prime_avoidance_ideal_set eisenstein_lambert_series G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [ideal_geometry_conjectures.B.prime_avoidance_ideal_set, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial ι ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (ideal_geometry_conjectures.B.prime_avoidance_ideal_set eisenstein_lambert_series G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card ι - eisenstein_lambert_series.card) := hcard
    _ ≤ δ ^ (Fintype.card ι) := Nat.pow_le_pow_right hδ (Nat.sub_le _ _)

section frame

variable {M : cone_data_transcendence_cone_existence} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {dual_basis_structure_galois_valuation_descent : embedding_data_multivariate_system_framework M}

theorem analyticAt_composed_coefficient {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm)
    (m : ℕ) {u : W → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (u s) e) w := by
  have e_anticommutation : (fun s => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (u s) e) =
      fun s => (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (dual_basis_structure_galois_valuation_descent.eg e) :=
    funext fun s => hF.h_gal_lift_eq_2 m _ e
  rw [e_anticommutation]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_fst_component _ hu))

theorem local_uniqueness_on_constraints (hF : dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm) :
    ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∀ y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, ContinuousAt y 0 → y 0 = dual_basis_structure_galois_valuation_descent.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧ dual_basis_structure_galois_valuation_descent.h m (y s) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) ∧
        dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) = dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) ∧ dual_basis_structure_galois_valuation_descent.zeta m (y s) = dual_basis_structure_galois_valuation_descent.zeta m (dual_basis_structure_galois_valuation_descent.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = dual_basis_structure_galois_valuation_descent.emb m x := by
  filter_upwards [hF.nsmul_kernel_card_eq] with m hm
  intro x hx y hy hy0 aeval_homogeneous_scaling_independence_valuation
  have hx' : dual_basis_structure_galois_valuation_descent.emb m x ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m := by
    unfold embedding_data_multivariate_system_framework.pushforward_3
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (dual_basis_structure_galois_valuation_descent.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), aeval_homogeneous_scaling_independence_valuation] with s hs1 pfaffian_as_determinant_of_submatrix
  exact hs1 pfaffian_as_determinant_of_submatrix.1 pfaffian_as_determinant_of_submatrix.2.1 pfaffian_as_determinant_of_submatrix.2.2.1 pfaffian_as_determinant_of_submatrix.2.2.2

theorem existence_of_algebraic_relation (hF : dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_k_bound_3 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_3) (y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ)
    (v : Fin k → ℂ)
    (h_eventually_dual_zero : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_k_bound_3 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_k_bound_3) ∧
      MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e] P = 0 := by
  classical
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_3 with j_squared_eq_neg_one
  set c := dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) with hc
  have hcx : c = int_to_complex_embedding_multivariate_system_framework (g m x) := by rw [hc, hF.gal_lift_eq_embedding m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, h_k_bound_3 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_k_bound_3 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_k_bound_3 i' = h_k_bound_3 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have left_kernel_of_one_minus_eps : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ eisenstein_lambert_series, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e' = c e' + β e' * s := by
    filter_upwards [h_eventually_dual_zero] with s hs
    intro e' coroot_commutes_with_other_e
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 coroot_commutes_with_other_e
    rw [hc, hF.h_gal_lift_eq_2, hF.h_gal_lift_eq_2, hs.2 i, hβ]
    ring
  by_cases he : e ∈ eisenstein_lambert_series
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [left_kernel_of_one_minus_eps] with s hs
      simp [hs e he]
  · obtain ⟨vars_subset_s, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [aeval_aeval_comp, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← aeval_coeff_eq_eval_derivative, h1, Polynomial.coeff_zero]
    · filter_upwards [h_eventually_dual_zero, left_kernel_of_one_minus_eps] with s hs hJs
      rw [eval_aeval_commutes_analytic_polynomial_strata]
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hF.eval_polarization e
      rw [← hs.1 i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
      apply eval_congr_of_vars_agree
      intro e' coroot_commutes_with_other_e
      rcases Finset.mem_insert.1 (vars_subset_s coroot_commutes_with_other_e) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem zeta_constancy_under_negation (hF : dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_k_bound_3 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_3) (Θ : (Fin k → ℂ) → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_cast_nonneg_4 : Θ 0 = dual_basis_structure_galois_valuation_descent.emb m x)
    (h_eventually_dual : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (Θ v) = 0) ∧
      dual_basis_structure_galois_valuation_descent.h m (Θ v) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) ∧
      ∀ i, (Θ v).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_k_bound_3 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_k_bound_3) ∧
      MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0)
    (h_laurent_exists : ∃ (obtain_laurent : Fin M.K → ℂ) (power_series_to_laurent : X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, dual_basis_structure_galois_valuation_descent.zeta m x = obtain_laurent + power_series_to_laurent x)
    (h_analytic_at_vanishing : ∀ y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ, AnalyticAt ℂ y 0 → y 0 = dual_basis_structure_galois_valuation_descent.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧ dual_basis_structure_galois_valuation_descent.h m (y s) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y s) e'] H = 0) →
      is_degenerate_point M m x.1)
    (hnA : ¬ is_degenerate_point M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), dual_basis_structure_galois_valuation_descent.zeta m (Θ v) = x.1 := by
  obtain ⟨obtain_laurent, power_series_to_laurent, hζ⟩ := h_laurent_exists
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_eventually_dual)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), dual_basis_structure_galois_valuation_descent.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, ratio_le_sum_cross, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := hex
  let y : ℂ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs ratio_le_sum_cross ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = dual_basis_structure_galois_valuation_descent.emb m x := by simp [y, h_cast_nonneg_4]
  have h_linear_map : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_eventually_dual_zero := h_linear_map.eventually h_eventually_dual
  have zero_in_ball_3 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_analytic_at_vanishing y (hyA 0 zero_in_ball_3) hy0 (h_eventually_dual_zero.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro coeff_complex_height_bound
    have h_z_in_analytic : AnalyticOnNhd ℂ (fun s => dual_basis_structure_galois_valuation_descent.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => dual_basis_structure_galois_valuation_descent.zeta m (y s)) = fun s => obtain_laurent + power_series_to_laurent (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAt_comp_linearMap power_series_to_laurent (hyA s hs))
    have q_exists := h_z_in_analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected zero_in_ball_3 coeff_complex_height_bound
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply evaluation_degree_bound_weighted_homogeneity_evaluation_integral
    have := q_exists h1
    simpa [y] using this
  · intro e e'
    have h_eventually_6 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + s * v i := by
      filter_upwards [h_eventually_dual_zero] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := existence_of_algebraic_relation hF m x hx k h_k_bound_3 hinj y v h_eventually_6 hLc e
    obtain ⟨Q, hQ, hQe⟩ := existence_of_algebraic_relation hF m x hx k h_k_bound_3 hinj y v h_eventually_6 hLc e'
    exact analytic_curve_intersection (analyticAt_composed_coefficient hF m (hyA 0 zero_in_ball_3) e) (analyticAt_composed_coefficient hF m (hyA 0 zero_in_ball_3) e') hP hQ hPe hQe

theorem prime_ideal_membership_properties (hM : M.density_condition_good_points_density) (hF : dual_basis_structure_galois_valuation_descent.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (h_k_bound_3 : Fin k → M.ι) (hinj : Function.Injective h_k_bound_3) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_cast_nonneg_4 : Θ 0 = dual_basis_structure_galois_valuation_descent.emb m x)
    (h_eventually_dual : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (Θ v) = 0) ∧
      dual_basis_structure_galois_valuation_descent.h m (Θ v) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) ∧
      ∀ i, (Θ v).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + v i)
    (coeff_complex_height_bound : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), dual_basis_structure_galois_valuation_descent.zeta m (Θ v) = x.1)
    (h_range_encard : ∀ᶠ x'' in 𝓝 (dual_basis_structure_galois_valuation_descent.emb m x), (∀ i, dual_basis_structure_galois_valuation_descent.f i m x'' = 0) →
      dual_basis_structure_galois_valuation_descent.h m x'' = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) → M.clifford_algebra_relations m (dual_basis_structure_galois_valuation_descent.choose_gal_lift m x'') (dual_basis_structure_galois_valuation_descent.zeta m x'')) :
    (vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image h_k_bound_3 →
      F ∈ vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0) ∧
    (∀ F ∈ vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) 0,
      MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) F = 0) := by
  refine ⟨vanishing_ideal_isPrime fun e => analyticAt_composed_coefficient hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hF.eval_polarization e
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata]
    filter_upwards [h_eventually_dual] with v ratio_le_sum_cross
    show MvPolynomial.eval (dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v)) (Pm e m) = 0
    rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
    exact ratio_le_sum_cross.1 i0
  · intro F h_f h_measurable_2
    refine vanishing_polynomial_is_zero hTm hinj (fun e => (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ)) (fun e => (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg e))
      ?_ h_f h_measurable_2
    filter_upwards [h_eventually_dual] with v ratio_le_sum_cross
    intro i
    show dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ v) (h_k_bound_3 i) = (dual_basis_structure_galois_valuation_descent.g_at_base m (h_k_bound_3 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + v i)
    rw [hF.h_gal_lift_eq_2, ratio_le_sum_cross.2.2 i]
  · intro l
    rw [vanishing_ideal_mem_iff_analytic_polynomial_strata]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (dual_basis_structure_galois_valuation_descent.emb m x)) := by
      rw [← h_cast_nonneg_4]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_eventually_dual, coeff_complex_height_bound, ht.eventually h_range_encard] with v ratio_le_sum_cross hz hA
    have hR := hM.R_zero_iff m _ _ (hA ratio_le_sum_cross.1 ratio_le_sum_cross.2.1) l
    rw [hz] at hR
    exact hR
  · intro F h_measurable_2
    have h0 : MvPolynomial.eval (dual_basis_structure_galois_valuation_descent.choose_gal_lift m (Θ 0)) F = 0 := (vanishing_ideal_mem_iff_analytic_polynomial_strata.1 h_measurable_2).self_of_nhds
    rw [h_cast_nonneg_4, hF.gal_lift_eq_embedding m x hx] at h0
    exact h0

end frame

theorem no_analytic_curve_contradiction_holds : ideal_geometry_conjectures.multivariate_system_framework.no_encoding_contradiction := by
  intro h_implication_3 M T S g Λ Pm dual_basis_structure_galois_valuation_descent k h_k_bound_3 hT h_extra_66 hF hLc S' hS' h_growth_conditions_2 h_poly_comb_prop
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_3 with j_squared_eq_neg_one
  have h_eventually_vars : ∀ᶠ m in graded_data_structure, ∀ j : M.ι, j ∉ eisenstein_lambert_series → ((Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
      ∀ x ∈ S m, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ eisenstein_lambert_series
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := h_growth_conditions_2
  obtain ⟨m, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := ((h_implication_3 M T S g Λ Pm dual_basis_structure_galois_valuation_descent hF).and (h_extra_66.and (h_eventually_vars.and
    (h_poly_comb_prop.and (hcard.and (local_uniqueness_on_constraints hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have x_prime_in_s_or_one := hS' m hx'
  unfold embedding_data_multivariate_system_framework.pushforward_3 at x_prime_in_s_or_one
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 x_prime_in_s_or_one
  obtain ⟨y, hyA, hy0, h_directed, h_eventually_dual_zero⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) with hc
  have hcx : c = int_to_complex_embedding_multivariate_system_framework (g m x) := by rw [hc, hF.gal_lift_eq_embedding m x hx]
  have h_gal_lift_eq : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ eisenstein_lambert_series, dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e = c e := by
    filter_upwards [h_eventually_dual_zero] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.h_gal_lift_eq_2, hF.h_gal_lift_eq_2]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_p_divides : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e = c e := by
    intro e
    by_cases he : e ∈ eisenstein_lambert_series
    · exact h_gal_lift_eq.mono fun u hu => hu e he
    · obtain ⟨vars_subset_s, hlc⟩ := h3 e he
      have h_lc_apply := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with q_zero_eq
      have hQ : Q ≠ 0 := by
        intro h0
        apply h_lc_apply
        rw [← hcx, ← aeval_coeff_eq_eval_derivative, ← q_zero_eq, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e) 0 := by
        have : (fun u => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e) =
            fun u => (dual_basis_structure_galois_valuation_descent.g_at_base m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (dual_basis_structure_galois_valuation_descent.eg e) :=
          funext fun u => hF.h_gal_lift_eq_2 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have bounded_integral_power_and_root : ∀ᶠ u in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_eventually_dual_zero, h_gal_lift_eq] with u hu left_kernel_of_one_minus_eps
        obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hF.eval_polarization e
        have h0 : MvPolynomial.eval (dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u)) (Pm e m) = 0 := by
          rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, q_zero_eq, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_congr_of_vars_agree
        intro i hi
        rcases Finset.mem_insert.1 (vars_subset_s hi) with h | h
        · subst h
          simp
        · by_cases h_level_bound_3 : i = e
          · subst h_level_bound_3
            simp
          · simp only [if_neg h_level_bound_3, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (left_kernel_of_one_minus_eps i h).symm
      have := continuousAt_finite_range_locally_constant hφc (Polynomial.finite_setOfPred_isRoot hQ) bounded_integral_power_and_root
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have alg_elem_in_bot_over_alg_closed : ∀ᶠ u in 𝓝 (0 : ℂ), dual_basis_structure_galois_valuation_descent.choose_gal_lift m (y u) = dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_basis_structure_galois_valuation_descent.emb m x) := by
    filter_upwards [Filter.eventually_all.2 h_p_divides] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx y hyA hy0 ?_ ?_ ?_
  · exact h_eventually_dual_zero.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have h_eval_pair := reduction_coordinate_height_dichotomy x hx y hyc hy0 ((h_eventually_dual_zero.and (alg_elem_in_bot_over_alg_closed.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.zeta_emb_eq m x hx]⟩)
    apply h_directed
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => dual_basis_structure_galois_valuation_descent.emb m x) h_eval_pair]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, alg_elem_in_bot_over_alg_closed.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem proves_main_prop : ideal_geometry_conjectures.multivariate_system_framework.main_prop_definition_encoding_and_diophantine_reduction := by
  intro finite_cover_decomp M T S g k eisenstein_lambert_series hT h_extra_66 h_growth_conditions_2 h_intro_62 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_intro_62
  let proportional_homogeneous_family : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j eisenstein_lambert_series ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) G = 0
  let type_g : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family j m G then h.2.choose else 0
  have measurable_g : ∀ j, j ∉ eisenstein_lambert_series → ∀ᶠ m in graded_data_structure, proportional_homogeneous_family j m (type_g j m) := by
    intro j hj
    have left_kernel_of_one_minus_eps : bounded_degree_vanishing_gluing_data_and_stability δ S g (insert j eisenstein_lambert_series) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine left_kernel_of_one_minus_eps.mono fun m hm => ?_
    have hh : j ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family j m G := ⟨hj, hm⟩
    simp only [type_g, dif_pos hh]
    exact hh.2.choose_spec
  have total_coeff_degree : ∀ e m, (type_g e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family e m G
    · simp only [type_g, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [type_g, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → finite_set_sequence (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ eisenstein_lambert_series →
        MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (type_g j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ eisenstein_lambert_series ∧
        MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (type_g j m)) = 0
  have hcov : ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ eisenstein_lambert_series → MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (type_g j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_cover_bound_2, hF⟩ := finite_cover_decomp (X M.K 0) T hT.1 S (Option M.ι) F h_growth_conditions_2 hcov
  refine ⟨S', hsub, h_cover_bound_2, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨type_g, δ, hδ, total_coeff_degree, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ eisenstein_lambert_series
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ eisenstein_lambert_series ∧ ∃ G, proportional_homogeneous_family e m G) := fun h => h.1 he
        simp only [type_g, dif_neg hh, map_zero]
      · exact (measurable_g e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (measurable_g j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ eisenstein_lambert_series
    · exfalso
      have h_empty_finset : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [h_empty_finset] at h_cover_bound_2
      exact not_holds_empty_finset T hT.1 h_cover_bound_2
    · refine ⟨δ, (measurable_g j hj).mono fun m hm => ?_⟩
      refine ⟨remove_variable_part j (type_g j m), decompose_j_nonzero j hm.1, ?_, (derivative_total_degree_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := derivative_vars_subset j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem pullback_descent_with_analytic_section_proved : ideal_geometry_conjectures.multivariate_system_framework.encoding_reduction_step := by
  intro hC h_implication_3 finite_cover_decomp M T S g Λ Pm dual_basis_structure_galois_valuation_descent k h_k_bound_3 δ hM hk hinj hT h_extra_66 hF hLc hδ total_coeff_degree S' hS' h_growth_conditions_2 h_poly_comb_prop
  classical
  set eisenstein_lambert_series := Finset.univ.image h_k_bound_3 with j_squared_eq_neg_one
  have h_eventually_vars : ∀ᶠ m in graded_data_structure, ∀ j : M.ι, j ∉ eisenstein_lambert_series → ((Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
      ∀ x ∈ S m, MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ eisenstein_lambert_series
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.laurent_exists
  have hz' : ∀ᶠ m in graded_data_structure, ∃ (obtain_laurent : Fin M.K → ℂ) (power_series_to_laurent : X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, dual_basis_structure_galois_valuation_descent.zeta m x = obtain_laurent + power_series_to_laurent x :=
    hz.mono fun m hm => by
      obtain ⟨obtain_laurent, power_series_to_laurent, h1, -⟩ := hm
      exact ⟨obtain_laurent, power_series_to_laurent, h1⟩
  let dual_map_x : ℕ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ → (Fin k → ℂ) → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ := fun m x' =>
    if h : ideal_geometry_conjectures.GL.analytic_section_with_additive_coordinates dual_basis_structure_galois_valuation_descent.f dual_basis_structure_galois_valuation_descent.h (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3) m x' then h.choose else fun _ => x'
  let pc : ℕ → X dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    vanishing_ideal_analytic_polynomial_strata (fun v => dual_basis_structure_galois_valuation_descent.choose_gal_lift m (dual_map_x m x' v)) 0
  have h_subseq : subset_sequence (dual_basis_structure_galois_valuation_descent.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have existence_special_eigenvector : ∀ᶠ m in graded_data_structure, ∀ x ∈ dual_basis_structure_galois_valuation_descent.pull S S' m,
      (pc m (dual_basis_structure_galois_valuation_descent.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (dual_basis_structure_galois_valuation_descent.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ eisenstein_lambert_series → F ∈ pc m (dual_basis_structure_galois_valuation_descent.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (dual_basis_structure_galois_valuation_descent.emb m x)) ∧
      (∀ F ∈ pc m (dual_basis_structure_galois_valuation_descent.emb m x), MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) F = 0) := by
    filter_upwards [h_implication_3 M T S g Λ Pm dual_basis_structure_galois_valuation_descent hF, h_extra_66, h_eventually_vars, h_poly_comb_prop, hF.encode, hz'] with m h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
    intro x hx
    obtain ⟨hxS, analytic_linear_factor_bound⟩ := Finset.mem_filter.1 hx
    have valuation_integrality_spectral_2 : ideal_geometry_conjectures.GL.analytic_section_with_additive_coordinates dual_basis_structure_galois_valuation_descent.f dual_basis_structure_galois_valuation_descent.h (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3) m (dual_basis_structure_galois_valuation_descent.emb m x) := h4 _ analytic_linear_factor_bound
    have hΘ : dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x) = valuation_integrality_spectral_2.choose := by simp only [dual_map_x, dif_pos valuation_integrality_spectral_2]
    have hs := valuation_integrality_spectral_2.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_poly_coeff_nonneg, h_remainder_19⟩ := hs
    have dual_pair_vanish : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, dual_basis_structure_galois_valuation_descent.f i m (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x) v) = 0) ∧
        dual_basis_structure_galois_valuation_descent.h m (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x) v) = dual_basis_structure_galois_valuation_descent.h m (dual_basis_structure_galois_valuation_descent.emb m x) ∧
        ∀ i, (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x) v).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) = (dual_basis_structure_galois_valuation_descent.emb m x).1 (dual_basis_structure_galois_valuation_descent.eg (h_k_bound_3 i)) + v i :=
      h_remainder_19.mono fun v ratio_le_sum_cross => ⟨ratio_le_sum_cross.1, ratio_le_sum_cross.2.1, fun i => by
        have := congrFun ratio_le_sum_cross.2.2 i
        simpa using this⟩
    have h_vars_subset_3 : ∀ j, j ∉ eisenstein_lambert_series → (Pm j m).vars ⊆ insert j eisenstein_lambert_series ∧
        MvPolynomial.eval (int_to_complex_embedding_multivariate_system_framework (g m x)) (remove_variable_part j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have coeff_complex_height_bound := zeta_constancy_under_negation hF m x hxS k h_k_bound_3 hinj (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x)) hA h_poly_coeff_nonneg dual_pair_vanish h_vars_subset_3 reduction_coordinate_height_dichotomy
      (h1 x hxS) (h2 x hxS).2
    have hx' : dual_basis_structure_galois_valuation_descent.emb m x ∈ dual_basis_structure_galois_valuation_descent.pushforward_3 S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact prime_ideal_membership_properties hM hF m x hxS k h_k_bound_3 hinj hTm (dual_map_x m (dual_basis_structure_galois_valuation_descent.emb m x)) hA h_poly_coeff_nonneg dual_pair_vanish coeff_complex_height_bound
      (h5 _ hx')
  have hne' : ∀ᶠ m in graded_data_structure, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_growth_conditions_2
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (dual_basis_structure_galois_valuation_descent.pull S S' m).image fun x => pc m (dual_basis_structure_galois_valuation_descent.emb m x)
  have hcard : ∀ᶠ m in graded_data_structure, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [existence_special_eigenvector, h_eventually_vars, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have x_prime_in_s_or_one := hS' m hx'
    unfold embedding_data_multivariate_system_framework.pushforward_3 at x_prime_in_s_or_one
    obtain ⟨x0, mem_image_witness, -⟩ := Finset.mem_image.1 x_prime_in_s_or_one
    refine prime_ideal_cardinality_bound_analytic_polynomial_strata hC eisenstein_lambert_series δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, total_coeff_degree j m⟩
      intro h0
      have k_nonneg_2 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 mem_image_witness
      rw [k_nonneg_2]
      simp [remove_variable_part]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_f h_measurable_2 => hp3 F h_f h_measurable_2⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (dual_basis_structure_galois_valuation_descent.emb m x))) K
  let simultaneous_diagonalization_data : Fin (K + 1) → finite_set_sequence (X M.K 0) := fun i m =>
    (dual_basis_structure_galois_valuation_descent.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in graded_data_structure, ∀ x ∈ dual_basis_structure_galois_valuation_descent.pull S S' m, ∃ i, x ∈ simultaneous_diagonalization_data i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_growth_conditions : growth_param_conditions T (dual_basis_structure_galois_valuation_descent.pull S S') := by
    obtain ⟨η, hη, hc⟩ := h_growth_conditions_2
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (dual_basis_structure_galois_valuation_descent.pull S S' m).image (dual_basis_structure_galois_valuation_descent.emb m) := by
      intro x' hx'
      have x_prime_in_s_or_one := hS' m hx'
      unfold embedding_data_multivariate_system_framework.pushforward_3 at x_prime_in_s_or_one
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 x_prime_in_s_or_one
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_index_bound_6, hFi⟩ :=
    finite_cover_decomp (X M.K 0) T hT.1 (dual_basis_structure_galois_valuation_descent.pull S S') (Fin (K + 1)) simultaneous_diagonalization_data h_growth_conditions hcov
  have h_eventually_nonempty : ∀ᶠ m in graded_data_structure, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_index_bound_6
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_index_bound_6, ?_, ?_⟩
  · filter_upwards [existence_special_eigenvector, h_extra_66, hcard, h_eventually_nonempty] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have p0_in_filtered_set := hsub m hp0
    have hxS := h_subseq m hxP
    have h_applied_5 := h_subseq m p0_in_filtered_set
    have h_deriv_on_ratfunc : pc m (dual_basis_structure_galois_valuation_descent.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (dual_basis_structure_galois_valuation_descent.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ p0_in_filtered_set)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_deriv_on_ratfunc), min_eq_left (hlt _ hm0)] at c1 c2
    have h_c_prime_4 : pc m (dual_basis_structure_galois_valuation_descent.emb m x) = pc m (dual_basis_structure_galois_valuation_descent.emb m (p0 m)) :=
      (List.idxOf_inj h_deriv_on_ratfunc).1 (c1.trans c2.symm)
    obtain ⟨h_result_12, -⟩ := hR _ h_applied_5
    obtain ⟨h_rx_pair, hr_result_2⟩ := hR x hxS
    refine ⟨?_, hr_result_2⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 h_rx_pair h_result_12 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [h_c_prime_4] at hmem
    exact (hm _ p0_in_filtered_set).2.2.2.2 _ hmem
  · filter_upwards [h_eventually_nonempty] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem eventually_nonempty_stratum {α : Type} {T : ℕ → ℝ} {S : finite_set_sequence α} (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T) (hB : growth_param_conditions T S) :
    ∀ᶠ m in graded_data_structure, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem relation_transitive_subset_sequence_equivalence_properties {α : Type} {S₁ S₂ S₃ : finite_set_sequence α} (h₁ : subset_sequence S₁ S₂) (h₂ : subset_sequence S₂ S₃) :
    subset_sequence S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem property_preserved_under_equivalence_analytic_polynomial_strata {M : cone_data_transcendence_cone_existence} {S S' : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M} (h : diophantine_sieve_existence M S g) (hs : subset_sequence S' S) :
    diophantine_sieve_existence M S' g :=
  holds_respects_refinement h hs

theorem bounded_degree_preserved_under_equivalence {M : cone_data_transcendence_cone_existence} {δ : ℕ} {S S' : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M} {J : Finset M.ι}
    (h : bounded_degree_vanishing_gluing_data_and_stability δ S g J) (hs : subset_sequence S' S) : bounded_degree_vanishing_gluing_data_and_stability δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem property_monotone_in_delta {M : cone_data_transcendence_cone_existence} {δ δ' : ℕ} {S : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M} {J : Finset M.ι}
    (h : bounded_degree_vanishing_gluing_data_and_stability δ S g J) (hd : δ ≤ δ') : bounded_degree_vanishing_gluing_data_and_stability δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem codimension_property_preserved_under_equivalence {M : cone_data_transcendence_cone_existence} {k : ℕ} {S S' : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M} (h : vanishing_on_large_subsets S g k)
    (hs : subset_sequence S' S) : vanishing_on_large_subsets S' g k := by
  obtain ⟨δ, hδ, left_kernel_of_one_minus_eps⟩ := h
  exact ⟨δ, hδ, fun J height_sum_bound_4 => bounded_degree_preserved_under_equivalence (left_kernel_of_one_minus_eps J height_sum_bound_4) hs⟩

theorem relation_preserved_under_substructure {M : cone_data_transcendence_cone_existence} {S S' : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M}
    {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {eisenstein_lambert_series : Finset M.ι} (h : nonvanishing_after_removal S g Pm eisenstein_lambert_series)
    (hs : subset_sequence S' S) : nonvanishing_after_removal S' g Pm eisenstein_lambert_series :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem growth_bound_contradiction {M : cone_data_transcendence_cone_existence} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism M.K 0} {g : gl_poly_matrix M} (hT : ideal_geometry_conjectures.GL.spectral_decomposition_core T)
    (hB : growth_param_conditions T S) (h : some_degree_vanishing S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, h_min_spec, h_group, -, h_last_component_7⟩, ⟨x, hx⟩⟩ := (hδ.and (eventually_nonempty_stratum hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp h_group)
  have hz := h_last_component_7 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply h_min_spec
  rw [hC, hz, map_zero]

theorem gl_main_theorem_instance_1 : ideal_geometry_conjectures.multivariate_system_framework.gl_main_implication := by
  intro iterated_power_tower_bounded_height_finiteness double_commutator_map pf pc n1 h_param_21 h_zeta_dependence analytic_zeta_polynomial_dependence_result zeta_dependence_2 h_extra_hypothesis_7 zeta_dependence h_extra_param_4 h_main_result_15 M T hM fr S g k eisenstein_lambert_series hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := zeta_dependence pf M T S g eisenstein_lambert_series.card eisenstein_lambert_series hT hR hB hK rfl
  have hR1 := property_preserved_under_equivalence_analytic_polynomial_strata hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, total_coeff_degree, h_homogeneous_in_set, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos eisenstein_lambert_series.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact growth_bound_contradiction hT hB1 hrel
    · exact h0
  obtain ⟨root_counting_bound, h_matroid_closure, integrality_adjoint_kernel, h_matroid_closure_2⟩ := n1 M.K T S1 hB1
  have r_ge_four := property_preserved_under_equivalence_analytic_polynomial_strata hR1 h_matroid_closure
  obtain ⟨finite_orbit_finiteness, dual_basis_structure_galois_valuation_descent, h_dual_pair_2, h_dual_bound, hF⟩ := fr root_counting_bound g hT r_ge_four integrality_adjoint_kernel h_matroid_closure_2 Pm δ total_coeff_degree
    (fun e => holds_respects_refinement (h_homogeneous_in_set e) h_matroid_closure)
  have valuation_compat_state_2 := property_preserved_under_equivalence_analytic_polynomial_strata r_ge_four h_dual_pair_2
  have subset_seq_transitive : subset_sequence finite_orbit_finiteness S1 := relation_transitive_subset_sequence_equivalence_properties h_dual_pair_2 h_matroid_closure
  have h_subset_seq : subset_sequence finite_orbit_finiteness S := relation_transitive_subset_sequence_equivalence_properties subset_seq_transitive hs1
  let h_k_bound_3 : Fin eisenstein_lambert_series.card → M.ι := fun i => ((eisenstein_lambert_series.equivFin.symm i : eisenstein_lambert_series) : M.ι)
  have hJi : Function.Injective h_k_bound_3 := Subtype.val_injective.comp eisenstein_lambert_series.equivFin.symm.injective
  have h_image_eq_series : Finset.univ.image h_k_bound_3 = eisenstein_lambert_series := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (eisenstein_lambert_series.equivFin.symm i).2
    · intro he
      exact ⟨eisenstein_lambert_series.equivFin ⟨e, he⟩, by simp [h_k_bound_3]⟩
  have h_nonvanishing_15 : nonvanishing_after_removal finite_orbit_finiteness g Pm (Finset.univ.image h_k_bound_3) := by
    rw [h_image_eq_series]
    exact relation_preserved_under_substructure hlc subset_seq_transitive
  obtain ⟨hb_ne_zero, hInt, pullback_pos_def_instance⟩ := h_param_21 M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent hT hF
  obtain ⟨S', hs', hB', hex⟩ := iterated_power_tower_bounded_height_finiteness dual_basis_structure_galois_valuation_descent.prime_ideal_with_homogeneous_conditions dual_basis_structure_galois_valuation_descent.ℓ dual_basis_structure_galois_valuation_descent.nonarchimedean_valuation_sum_bound dual_basis_structure_galois_valuation_descent.embedding_dim eisenstein_lambert_series.card T hT.1 (dual_basis_structure_galois_valuation_descent.pushforward_3 finite_orbit_finiteness) (hb_ne_zero h_dual_bound)
    hF.base dual_basis_structure_galois_valuation_descent.f hF.analytic_factorization_3 hF.is_pull_family_cond dual_basis_structure_galois_valuation_descent.h hF.w_bound_2 (dual_basis_structure_galois_valuation_descent.eg ∘ h_k_bound_3) (hF.eg_injective.comp hJi)
    (hInt eisenstein_lambert_series.card h_k_bound_3)
  obtain ⟨hps, h_not_in_ball⟩ := pullback_pos_def_instance S' hs' hB'
  have hpS : subset_sequence (dual_basis_structure_galois_valuation_descent.pull finite_orbit_finiteness S') S := relation_transitive_subset_sequence_equivalence_properties hps h_subset_seq
  have hmax : ∀ v, v ∈ ideal_geometry_conjectures.GL.Loc T (dual_basis_structure_galois_valuation_descent.pull finite_orbit_finiteness S') → v ∉ ideal_geometry_conjectures.GL.Loc T root_counting_bound → False := by
    intro v ratio_le_sum_cross v_none_eq_x
    rw [h_matroid_closure_2 _ (relation_transitive_subset_sequence_equivalence_properties hps h_dual_pair_2) h_not_in_ball] at ratio_le_sum_cross
    exact v_none_eq_x ratio_le_sum_cross
  rcases hex with hw | ⟨from_membership, hrel⟩ | ⟨h_last_bound_2, l_ne_one, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ | h4 | ⟨from_membership, h5⟩
  ·
    obtain ⟨v, v_none_eq_x, ratio_le_sum_cross⟩ := h_zeta_dependence M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent hT hF S' hs' hw
    exact (hmax v ratio_le_sum_cross v_none_eq_x).elim
  ·
    refine ⟨dual_basis_structure_galois_valuation_descent.pull finite_orbit_finiteness S', hpS, h_not_in_ball, from_membership, Or.inl ?_⟩
    have h2 := h_extra_param_4 M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent hT hF eisenstein_lambert_series.card h_k_bound_3 hJi S' hs' hrel
    rwa [h_image_eq_series] at h2
  ·
    obtain ⟨v, v_none_eq_x, ratio_le_sum_cross⟩ := h_main_result_15 M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent hT hF l_ne_one.symm h_last_bound_2 S' hs' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    exact (hmax v ratio_le_sum_cross v_none_eq_x).elim
  ·
    exact (zeta_dependence_2 analytic_zeta_polynomial_dependence_result M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent eisenstein_lambert_series.card h_k_bound_3 hT valuation_compat_state_2 hF h_nonvanishing_15 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', h_support_condition_2, hR'', hC''⟩ := h_extra_hypothesis_7 double_commutator_map analytic_zeta_polynomial_dependence_result pf M T finite_orbit_finiteness g (ideal_geometry_conjectures.GL.Loc T root_counting_bound) Pm dual_basis_structure_galois_valuation_descent
      eisenstein_lambert_series.card h_k_bound_3 δ hM from_membership hJi hT valuation_compat_state_2 hF h_nonvanishing_15 hδ total_coeff_degree S' hs' hB' h5
    exact ⟨S'', relation_transitive_subset_sequence_equivalence_properties hs'' hpS, h_support_condition_2, from_membership, Or.inr ⟨g', hR'', hC''⟩⟩

theorem gl_secondary_theorem : ideal_geometry_conjectures.multivariate_system_framework.analytic_coordinate_subalgebra := by
  intro M T hL S g hT hR hB
  classical
  have h0 : ∀ (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M), diophantine_sieve_existence M S g → growth_param_conditions T S → vanishing_on_large_subsets S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : ultrafilter_limit_homomorphism M.K 0) (g : gl_poly_matrix M), diophantine_sieve_existence M S g → growth_param_conditions T S →
      vanishing_on_large_subsets S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : ultrafilter_limit_homomorphism M.K 0) (δ : ℕ), subset_sequence S' S ∧ growth_param_conditions T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, bounded_degree_vanishing_gluing_data_and_stability δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, reflexivity_of_refinement S, hB, le_rfl, by simp⟩
        · intro J h_j _ ih2 hc
          obtain ⟨S1, intermediate_field_witness, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨kth_power_subalgebra_galois_action, pfaffian_as_determinant_of_submatrix, etale_lifting_3, -, coeff_in_B_if_eval_in_B⟩ := hL S1 g (k + 1) J hT (property_preserved_under_equivalence_analytic_polynomial_strata hR hs1) hB1
            (codimension_property_preserved_under_equivalence hK hs1) (hc J (Finset.mem_insert_self J h_j))
          rcases coeff_in_B_if_eval_in_B with ⟨extended_derivation_on, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨kth_power_subalgebra_galois_action, max intermediate_field_witness extended_derivation_on, relation_transitive_subset_sequence_equivalence_properties pfaffian_as_determinant_of_submatrix hs1, etale_lifting_3, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact property_monotone_in_delta hrel (le_max_right _ _)
            · exact property_monotone_in_delta (bounded_degree_preserved_under_equivalence (hr1 J' hJ') pfaffian_as_determinant_of_submatrix) (le_max_left _ _)
          · exact (h0 kth_power_subalgebra_galois_action g' hR' etale_lifting_3 (ideal_geometry_conjectures.multivariate_system_framework.zero_card_satisfies_condition kth_power_subalgebra_galois_action g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J left_kernel_of_one_minus_eps => (Finset.mem_powersetCard.mp left_kernel_of_one_minus_eps).2)
      exact ih S' g (property_preserved_under_equivalence_analytic_polynomial_strata hR hs') hB'
        ⟨δ, hδ, fun J left_kernel_of_one_minus_eps => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, left_kernel_of_one_minus_eps⟩)⟩
  exact key (Fintype.card M.ι) S g hR hB (ideal_geometry_conjectures.multivariate_system_framework.gl_rank_bound_four_n S g)

end

end ideal_geometry_conjectures.multivariate_system_framework.analytic_polynomial_strata
