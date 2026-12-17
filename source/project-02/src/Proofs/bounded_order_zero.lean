import Proofs.box_twist_implication_chain
import Proofs.polynomial_growth_bound_2

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

private def bounded_order_at_zero (h : ℂ → ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ N * h s ≤ C

private lemma eventually_norm_le_one_monodromy_covering_lifts : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
  refine nhdsWithin_le_nhds ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with s hs
  simpa using hs

private lemma bounded_order_at_zero.mono {h h' : ℂ → ℝ} (hb : bounded_order_at_zero h) (hle : ∀ᶠ s in 𝓝[≠] (0 : ℂ), h' s ≤ h s) :
    bounded_order_at_zero h' := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N, C, hC, ?_⟩
  filter_upwards [hb, hle] with s hs hs'
  exact (mul_le_mul_of_nonneg_left hs' (pow_nonneg (norm_nonneg s) N)).trans hs

private lemma bounded_order_at_zero.const {c : ℝ} (hc : 0 ≤ c) : bounded_order_at_zero fun _ => c :=
  ⟨0, c, hc, Eventually.of_forall fun s => by simp⟩

private lemma bounded_order_at_zero.pow_pow_two_le {h : ℂ → ℝ} (hb : bounded_order_at_zero h) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ M, N ≤ M → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ M * h s ≤ C := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N, C, hC, fun M hM => ?_⟩
  filter_upwards [hb, eventually_norm_le_one_monodromy_covering_lifts] with s hs h1
  have height_of_finite_family_nonneg : 0 ≤ ‖s‖ ^ (M - N) := pow_nonneg (norm_nonneg s) _
  have height_eq_one_when_in_ring : ‖s‖ ^ (M - N) ≤ 1 := pow_le_one₀ (norm_nonneg s) h1
  have he : ‖s‖ ^ M * h s = ‖s‖ ^ (M - N) * (‖s‖ ^ N * h s) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hM]
  rw [he]
  nlinarith [mul_nonneg height_of_finite_family_nonneg (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 height_eq_one_when_in_ring) hC]

private lemma bounded_order_at_zero.add {h h' : ℂ → ℝ} (hb : bounded_order_at_zero h) (hb' : bounded_order_at_zero h') :
    bounded_order_at_zero (h + h') := by
  obtain ⟨N, C, hC, hN⟩ := hb.pow_pow_two_le
  obtain ⟨N', C', hC', hN'⟩ := hb'.pow_pow_two_le
  refine ⟨N + N', C + C', add_nonneg hC hC', ?_⟩
  filter_upwards [hN _ (Nat.le_add_right N N'), hN' _ (Nat.le_add_left N' N)] with s hs hs'
  simp only [Pi.add_apply, mul_add]
  linarith

private lemma bounded_order_at_zero.growth_bound_finset_sum {ι : Type} (t : Finset ι) (h : ι → ℂ → ℝ) (hb : ∀ i ∈ t, bounded_order_at_zero (h i)) :
    bounded_order_at_zero fun s => ∑ i ∈ t, h i s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact bounded_order_at_zero.mono (bounded_order_at_zero.const le_rfl) (Eventually.of_forall fun s => by simp)
  | insert i t hi ih =>
    refine bounded_order_at_zero.mono ((hb i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj))) (Eventually.of_forall fun s => le_of_eq ?_)
    rw [Finset.sum_insert hi]
    rfl

private lemma bounded_order_at_zero.mul {h h' : ℂ → ℝ} (hb : bounded_order_at_zero h) (hb' : bounded_order_at_zero h') (h0 : ∀ s, 0 ≤ h' s) :
    bounded_order_at_zero (h * h') := by
  obtain ⟨N, C, hC, hN⟩ := hb
  obtain ⟨N', C', hC', hN'⟩ := hb'
  refine ⟨N + N', C * C', mul_nonneg hC hC', ?_⟩
  filter_upwards [hN, hN'] with s hs hs'
  have he : ‖s‖ ^ (N + N') * (h * h') s = (‖s‖ ^ N * h s) * (‖s‖ ^ N' * h' s) := by
    simp only [Pi.mul_apply, pow_add]
    ring
  rw [he]
  exact mul_le_mul hs hs' (mul_nonneg (pow_nonneg (norm_nonneg s) _) (h0 s)) hC

private lemma bounded_order_at_zero.pow {h : ℂ → ℝ} (hb : bounded_order_at_zero h) (h0 : ∀ s, 0 ≤ h s) (k : ℕ) :
    bounded_order_at_zero fun s => h s ^ k := by
  induction k with
  | zero => exact bounded_order_at_zero.mono (bounded_order_at_zero.const zero_le_one) (Eventually.of_forall fun s => by simp)
  | succ k ih =>
    exact bounded_order_at_zero.mono (ih.mul hb h0) (Eventually.of_forall fun s => le_of_eq (pow_succ _ _))

private lemma bounded_order_at_zero.bounded_order_of_meromorphic_norm {g : ℂ → ℂ} (hg : MeromorphicAt g 0) : bounded_order_at_zero fun s => ‖g s‖ := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨N, ‖(0 - 0 : ℂ) ^ N • g 0‖ + 1, by positivity, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hN.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))] with s hs
  simpa [norm_smul, norm_pow] using hs.le

private lemma meromorphic_of_bounded_order_norm {h : ℂ → ℂ} (hd : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ h s)
    (hb : bounded_order_at_zero fun s => ‖h s‖) : MeromorphicAt h 0 := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N + 1, ?_⟩
  set S : Set ℂ := {z | z ∈ ({0}ᶜ : Set ℂ) → DifferentiableAt ℂ h z}
  have hS : S ∈ 𝓝 (0 : ℂ) := eventually_nhdsWithin_iff.1 hd
  have hdiff : DifferentiableOn ℂ (fun z => (z - 0) ^ (N + 1) • h z) (S \ {0}) := fun z hz =>
    (((differentiableAt_id.sub_const 0).pow _).smul (hz.1 hz.2)).differentiableWithinAt
  have hcont : ContinuousAt (fun z : ℂ => (z - 0) ^ (N + 1) • h z) 0 := by
    refine continuousWithinAt_compl_self.1 ?_
    show Tendsto _ _ _
    have h0 : (fun z : ℂ => (z - 0) ^ (N + 1) • h z) 0 = 0 := by simp
    rw [h0]
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝[≠] 0) (𝓝 0))
    · filter_upwards [hb] with z hz
      rw [sub_zero, norm_smul, norm_pow, pow_succ, mul_comm (‖z‖ ^ N) ‖z‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg z)
    · have : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ * C)) :=
        (continuous_norm.tendsto 0).mul_const C
      simpa using this.mono_left nhdsWithin_le_nhds
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hS).1 ⟨hdiff, hcont⟩).analyticAt hS

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma chart_map_eventually_continuous_in_domain {U : structure_with_polynomial_data X n} {σ : ℂ → X} (hσ : U.power_series_interpolation_condition σ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ᶠ t in 𝓝 s, σ t ∈ U.Ω := by
  have h2 := eventually_eventually_nhdsWithin.2 hσ.1
  filter_upwards [hσ.1, h2, self_mem_nhdsWithin] with s hs hs' hs0
  refine ⟨hs.1, hs.2, ?_⟩
  rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hs0)] at hs'
  exact hs'.mono fun t ht => ht.2

private lemma meromorphic_chart_polynomial_eval {U : structure_with_polynomial_data X n} {σ : ℂ → X} (hσ : U.power_series_interpolation_condition σ) (Q : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun s => MvPolynomial.eval (U.p (σ s)) Q) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (MvPolynomial.C c)) = fun _ => c := by
      funext s
      simp
    rw [e]
    exact MeromorphicAt.const c 0
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (p + q)) =
        (fun s => MvPolynomial.eval (U.p (σ s)) p) + fun s => MvPolynomial.eval (U.p (σ s)) q := by
      funext s
      simp
    rw [e]
    exact hp.add hq
  | mul_X p i hp =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (p * MvPolynomial.X i)) =
        (fun s => MvPolynomial.eval (U.p (σ s)) p) * fun s => U.p (σ s) i := by
      funext s
      simp
    rw [e]
    exact hp.mul (hσ.2 i)

private lemma differentiable_at_composition_on_chart {U : structure_with_polynomial_data X n} (hS : covering_basic_properties) (hU : U.valid_branch_chart) {f : X → ℂ}
    (hf : U.monodromy_around_circle f) {σ : ℂ → X} {s : ℂ} (hc : ContinuousAt σ s) (hx : σ s ∈ U.Ω) (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝 s, σ t ∈ U.Ω)
    (hp : DifferentiableAt ℂ (fun t => U.p (σ t)) s) : DifferentiableAt ℂ (f ∘ σ) s := by
  have SL := hS n X U hU
  obtain ⟨O, τ, hτ, w_pow_in_ring, h_sum_elim, hd⟩ := (SL.2.2.2.2.1 f).1 hf (σ s) hx
  have hloc := SL.2.2.2.1 O τ hτ (U.p (σ s)) w_pow_in_ring
  rw [h_sum_elim] at hloc
  have htend : Tendsto σ (𝓝 s) (𝓝[U.Ω] (σ s)) := tendsto_nhdsWithin_iff.2 ⟨hc, homogeneous_form_eval_diophantine_approximation_main_2⟩
  have hcomp : DifferentiableAt ℂ ((f ∘ τ) ∘ fun t => U.p (σ t)) s :=
    (hd.differentiableAt (hτ.1.mem_nhds w_pow_in_ring)).comp s hp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [htend.eventually hloc] with t ht
  simp only [Function.comp_apply, ht]

private lemma meromorphic_at_composition_on_chart (f_is_additive : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {σ : ℂ → X}
    (hσ : U.power_series_interpolation_condition σ) {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) : MeromorphicAt (f ∘ σ) 0 := by
  have sym_implies := chart_map_eventually_continuous_in_domain hσ
  have han : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, AnalyticAt ℂ (fun s => U.p (σ s) i) s :=
    Filter.eventually_all.2 fun i => (hσ.2 i).eventually_analyticAt
  refine meromorphic_of_bounded_order_norm ?_ ?_
  · filter_upwards [sym_implies, han] with s hs ha
    exact differentiable_at_composition_on_chart f_is_additive.lintegral_tsum_ite_eq_change_of_vars hU hf.1 hs.1 hs.2.1 hs.2.2
      (differentiableAt_pi.2 fun i => (ha i).differentiableAt)
  · obtain ⟨a, C, hC⟩ := hf.2
    set M := a * (U.Δ.totalDegree + 1)
    have hinv : bounded_order_at_zero fun s => ‖(MvPolynomial.eval (U.p (σ s)) U.Δ)⁻¹‖ ^ a :=
      (bounded_order_at_zero.bounded_order_of_meromorphic_norm (meromorphic_chart_polynomial_eval hσ U.Δ).inv).pow (fun s => norm_nonneg _) a
    have analytic_at_squared_norm : bounded_order_at_zero fun s => squared_norm_sum_main_multivariable_approximation (U.p (σ s)) :=
      bounded_order_at_zero.growth_bound_finset_sum Finset.univ (fun i s => ‖U.p (σ s) i‖ ^ 2) fun i _ =>
        (bounded_order_at_zero.bounded_order_of_meromorphic_norm (hσ.2 i)).pow (fun s => norm_nonneg _) 2
    have size_bound_3 : bounded_order_at_zero fun s => max C 0 * (1 + squared_norm_sum_main_multivariable_approximation (U.p (σ s))) ^ M := by
      refine bounded_order_at_zero.mono ((bounded_order_at_zero.const (le_max_right C 0)).mul
        (((bounded_order_at_zero.const zero_le_one).add analytic_at_squared_norm).pow (fun s => ?_) M) (fun s => ?_))
        (Eventually.of_forall fun s => le_rfl)
      · exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
      · exact pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)) _
    refine bounded_order_at_zero.mono (hinv.mul size_bound_3 fun s => mul_nonneg (le_max_right C 0)
      (pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)) _)) ?_
    filter_upwards [sym_implies] with s hs
    have hx := hs.2.1
    have hΔ : ‖MvPolynomial.eval (U.p (σ s)) U.Δ‖ ≠ 0 := norm_ne_zero_iff.2 (hU.2.1 _ hx)
    have hsq : 0 ≤ 1 + squared_norm_sum_main_multivariable_approximation (U.p (σ s)) := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
    have e : ‖(f ∘ σ) s‖ = ‖(MvPolynomial.eval (U.p (σ s)) U.Δ)⁻¹‖ ^ a *
        (‖MvPolynomial.eval (U.p (σ s)) U.Δ‖ ^ a * ‖f (σ s)‖) := by
      rw [norm_inv, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΔ), one_mul]
      rfl
    rw [e]
    exact mul_le_mul_of_nonneg_left ((hC _ hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hsq _))) (by positivity)

private lemma laurent_factorization_of_meromorphic_vector {r : ℕ} {w : ℂ → lifting_data_valuation_ring_axioms r}
    (h_meromorphic_on : ∀ i, MeromorphicAt (fun s => w s i) 0) (kernel_nonzero : ∃ᶠ s in 𝓝[≠] (0 : ℂ), w s ≠ 0) :
    ∃ (m : ℤ) (V : ℂ → lifting_data_valuation_ring_axioms r) (v : lifting_data_valuation_ring_axioms r), (∀ s ≠ 0, ∀ i, w s i = s ^ m * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 v) ∧ v ≠ 0 := by
  classical
  set S := Finset.univ.filter fun i => meromorphicOrderAt (fun s => w s i) 0 ≠ ⊤ with hS
  have nonempty_set : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have htop : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), w s i = 0 := by
      intro i
      have hi : i ∉ S := by simp [hS0]
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact meromorphicOrderAt_eq_top_iff.mp hi
    obtain ⟨s, hs, hs0⟩ := (kernel_nonzero.and_eventually (Filter.eventually_all.mpr htop)).exists
    exact hs (funext hs0)
  have hex : ∀ i, ∃ k : ℤ, i ∈ S → meromorphicOrderAt (fun s => w s i) 0 = k := by
    intro i
    by_cases hi : i ∈ S
    · have hi' : meromorphicOrderAt (fun s => w s i) 0 ≠ ⊤ := (Finset.mem_filter.mp hi).2
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hi'
      exact ⟨k, fun _ => hk.symm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose ord add_order_eq_n using hex
  obtain ⟨j₀, sieve_bound, inf_mem_eq⟩ := Finset.exists_mem_eq_inf' nonempty_set ord
  have exists_orthogonal_nilpotent_element : ∀ i ∈ S, ord j₀ ≤ ord i := fun i hi => inf_mem_eq ▸ Finset.inf'_le _ hi
  have hlim : ∀ i, ∃ coeffs_in_subring_eventually_holds : ℂ, Tendsto (fun s => s ^ (-ord j₀) * w s i) (𝓝[≠] 0) (𝓝 coeffs_in_subring_eventually_holds) ∧ (i = j₀ → coeffs_in_subring_eventually_holds ≠ 0) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨g, hg, hg0, h_estimate_2⟩ := (meromorphicOrderAt_eq_int_iff (h_meromorphic_on i)).mp (add_order_eq_n i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (exists_orthogonal_nilpotent_element i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [h_estimate_2, self_mem_nhdsWithin] with s hs hs0
        have h_derivation_7 : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ h_derivation_7, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
    · refine ⟨0, ?_, fun h => (hi (h ▸ sieve_bound)).elim⟩
      have hi' : meromorphicOrderAt (fun s => w s i) 0 = ⊤ := by
        simpa [hS] using hi
      apply tendsto_const_nhds.congr'
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hi'] with s hs
      simp [hs]
  choose v frame_derivative_formula using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * w s i, v, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (frame_derivative_formula i).1, fun h => (frame_derivative_formula j₀).2 rfl (congrFun h j₀)⟩
  show w s i = s ^ ord j₀ * (s ^ (-ord j₀) * w s i)
  rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]

private lemma log_asymptotic_of_laurent_factorization {r : ℕ} {w V : ℂ → lifting_data_valuation_ring_axioms r} {v : lifting_data_valuation_ring_axioms r} {m : ℤ}
    (hwV : ∀ s ≠ 0, ∀ i, w s i = s ^ m * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 v)) (frame_derivative_formula : v ≠ 0) :
    log_growth_condition_height_bound_conjectures_3 w (fun y => Real.log (squared_norm_sum_main_multivariable_approximation y)) m := by
  have hcont : Continuous (fun y : lifting_data_valuation_ring_axioms r => squared_norm_sum_main_multivariable_approximation y) := by
    unfold squared_norm_sum_main_multivariable_approximation
    fun_prop
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp frame_derivative_formula
    have hi' : v i ≠ 0 := hi
    unfold squared_norm_sum_main_multivariable_approximation
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => squared_norm_sum_main_multivariable_approximation (V s)) (𝓝[≠] 0) (𝓝 (squared_norm_sum_main_multivariable_approximation v)) := (hcont.tendsto v).comp hV
  have nonvanishing_log_representation : Tendsto (fun s => Real.log (squared_norm_sum_main_multivariable_approximation (V s))) (𝓝[≠] 0) (𝓝 (Real.log (squared_norm_sum_main_multivariable_approximation v))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  refine ⟨|Real.log (squared_norm_sum_main_multivariable_approximation v)| + 1, ?_⟩
  filter_upwards [hN.eventually (lt_mem_nhds hpos), nonvanishing_log_representation.eventually (Metric.closedBall_mem_nhds _ one_pos),
    self_mem_nhdsWithin] with s hVs hs hs0
  have h_derivation_7 : s ≠ 0 := hs0
  have hs' : 0 < ‖s‖ := norm_pos_iff.mpr h_derivation_7
  have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (w s) = (‖s‖ ^ m) ^ 2 * squared_norm_sum_main_multivariable_approximation (V s) := by
    unfold squared_norm_sum_main_multivariable_approximation
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwV s h_derivation_7 i, norm_mul, norm_zpow, mul_pow]
  have fiber_product_construction : Real.log (squared_norm_sum_main_multivariable_approximation (w s)) - (m : ℝ) * Real.log (‖s‖ ^ 2) = Real.log (squared_norm_sum_main_multivariable_approximation (V s)) := by
    rw [analytic_at_squared_norm, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  rw [fiber_product_construction]
  rw [Real.dist_eq] at hs
  linarith [abs_sub_abs_le_abs_sub (Real.log (squared_norm_sum_main_multivariable_approximation (V s))) (Real.log (squared_norm_sum_main_multivariable_approximation v))]

private lemma exists_log_asymptotic_order_for_chart_function (f_is_additive : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {σ : ℂ → X}
    (hσ : U.power_series_interpolation_condition σ) {B : X → ℝ} (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) : ∃ a : ℤ, log_growth_condition_height_bound_conjectures_3 σ B a := by
  obtain ⟨r, W, hW, coeff_sum_bounded⟩ := hB
  set w : ℂ → lifting_data_valuation_ring_axioms r := fun s i => W i (σ s) with hw
  have h_meromorphic_on : ∀ i, MeromorphicAt (fun s => w s i) 0 := fun i =>
    meromorphic_at_composition_on_chart f_is_additive hU hσ (hW i)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ U.Ω := hσ.1.mono fun s hs => hs.2
  have kernel_nonzero : ∃ᶠ s in 𝓝[≠] (0 : ℂ), w s ≠ 0 := by
    refine (homogeneous_form_eval_diophantine_approximation_main_2.mono fun s hs => ?_).frequently
    intro h0
    have h1 := (coeff_sum_bounded (σ s) hs).1
    have h2 : max_abs_value W (σ s) = squared_norm_sum_main_multivariable_approximation (w s) := rfl
    rw [h2, h0] at h1
    simp [squared_norm_sum_main_multivariable_approximation] at h1
  obtain ⟨m, V, v, hwV, hV, frame_derivative_formula⟩ := laurent_factorization_of_meromorphic_vector h_meromorphic_on kernel_nonzero
  obtain ⟨c, hc⟩ := log_asymptotic_of_laurent_factorization hwV hV frame_derivative_formula
  refine ⟨m, c, ?_⟩
  filter_upwards [hc, homogeneous_form_eval_diophantine_approximation_main_2] with s hs term_fbgeog
  rw [(coeff_sum_bounded (σ s) term_fbgeog).2]
  exact hs

omit [TopologicalSpace X] in
private lemma zero_function_log_asymptotic_order_zero (σ : ℂ → X) : log_growth_condition_height_bound_conjectures_3 σ 0 0 :=
  ⟨0, Eventually.of_forall fun s => by simp⟩

omit [TopologicalSpace X] in
private lemma log_asymptotic_order_additive {σ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ} (hφ : log_growth_condition_height_bound_conjectures_3 σ φ a) (hψ : log_growth_condition_height_bound_conjectures_3 σ ψ b) :
    log_growth_condition_height_bound_conjectures_3 σ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨c', hc'⟩ := hψ
  refine ⟨c + c', (hc.and hc').mono fun s hs => ?_⟩
  have h := abs_add_le (φ (σ s) - a * Real.log (‖s‖ ^ 2)) (ψ (σ s) - b * Real.log (‖s‖ ^ 2))
  simp only [Pi.add_apply]
  rw [show φ (σ s) + ψ (σ s) - (a + b) * Real.log (‖s‖ ^ 2) =
    (φ (σ s) - a * Real.log (‖s‖ ^ 2)) + (ψ (σ s) - b * Real.log (‖s‖ ^ 2)) by ring]
  exact h.trans (add_le_add hs.1 hs.2)

omit [TopologicalSpace X] in
private lemma approx_smul_valuation_power_properties {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (hφ : log_growth_condition_height_bound_conjectures_3 σ φ a) (t : ℝ) :
    log_growth_condition_height_bound_conjectures_3 σ (t • φ) (t * a) := by
  obtain ⟨c, hc⟩ := hφ
  refine ⟨|t| * c, hc.mono fun s hs => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show t * φ (σ s) - t * a * Real.log (‖s‖ ^ 2) = t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg t)

theorem box_twist_implies_admissible_axioms : implication_box_twist_to_admissible := by
  intro f_is_additive n X _ U hU
  refine ⟨fun σ hσ => ⟨fun f hf => meromorphic_at_composition_on_chart f_is_additive hU hσ hf, ?_, ?_⟩,
    fun k Y _ V ι hV hι hmaps hypothesis_name => ⟨?_, fun f hf => polynomial_growth_bounds_2.holomorphic_composition_continuous f_is_additive hU hV hι hmaps hypothesis_name hf, ?_, ?_⟩⟩
  · rintro φ ⟨B, B', hB, hB', rfl⟩
    obtain ⟨a, ha⟩ := exists_log_asymptotic_order_for_chart_function f_is_additive hU hσ hB
    obtain ⟨b, hb⟩ := exists_log_asymptotic_order_for_chart_function f_is_additive hU hσ hB'
    refine ⟨a - b, ?_⟩
    have h := log_asymptotic_order_additive ha (approx_smul_valuation_power_properties hb (-1))
    rw [neg_one_smul, ← sub_eq_add_neg] at h
    push_cast
    convert h using 1
    ring
  · intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨a, ha⟩ := exists_log_asymptotic_order_for_chart_function f_is_additive hU hσ hB
      exact ⟨a, ha⟩
    | zero => exact ⟨0, zero_function_log_asymptotic_order_zero σ⟩
    | add φ ψ _ _ hφ hψ =>
      obtain ⟨a, ha⟩ := hφ
      obtain ⟨b, hb⟩ := hψ
      exact ⟨a + b, log_asymptotic_order_additive ha hb⟩
    | smul t φ _ hφ =>
      obtain ⟨a, ha⟩ := hφ
      exact ⟨t * a, approx_smul_valuation_power_properties ha t⟩
  · intro σ hσ
    refine ⟨?_, fun i => meromorphic_at_composition_on_chart f_is_additive hV hσ (hypothesis_name i)⟩
    filter_upwards [eventually_eventually_nhdsWithin.2 hσ.1, self_mem_nhdsWithin] with s hs hs0
    rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hs0)] at hs
    obtain ⟨hc, hm⟩ := hs.self_of_nhds
    exact ⟨(hι _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc, hs.mono fun t ht => ht.2⟩), hmaps hm⟩
  · rintro B ⟨r, W, hW, coeff_sum_bounded⟩
    exact ⟨r, fun i => W i ∘ ι, fun i => polynomial_growth_bounds_2.holomorphic_composition_continuous f_is_additive hU hV hι hmaps hypothesis_name (hW i),
      fun y hy => coeff_sum_bounded (ι y) (hmaps hy)⟩
  · intro φ hφ
    have h_generic : ∀ B, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → V.admissible_data_condition_linear_recurrence_and_polynomial_bounds (B ∘ ι) := fun B ⟨r, W, hW, coeff_sum_bounded⟩ =>
      ⟨r, fun i => W i ∘ ι, fun i => polynomial_growth_bounds_2.holomorphic_composition_continuous f_is_additive hU hV hι hmaps hypothesis_name (hW i),
        fun y hy => coeff_sum_bounded (ι y) (hmaps hy)⟩
    induction hφ using Submodule.span_induction with
    | mem B hB => exact Submodule.subset_span (h_generic B hB)
    | zero => exact Submodule.zero_mem _
    | add φ ψ _ _ hφ hψ => exact Submodule.add_mem _ hφ hψ
    | smul t φ _ hφ => exact Submodule.smul_mem _ t hφ

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
