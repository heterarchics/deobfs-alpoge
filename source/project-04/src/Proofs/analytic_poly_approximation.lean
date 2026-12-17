import Proofs.vanishing_order_bump_functions

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

section Polynomial
variable {n : ℕ}

private lemma ideal_power_polynomial_bound {μ : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (hq : q ∈ Ideal.span (range MvPolynomial.X) ^ μ) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : complex_vector_main_multivariable_approximation n), ‖MvPolynomial.eval y q‖ ≤ C * ‖y‖ ^ μ := by
  classical
  rw [show Ideal.span (range MvPolynomial.X) = MvPolynomial.idealOfVars (Fin n) ℂ from rfl,
    MvPolynomial.mem_pow_idealOfVars_iff] at hq
  refine ⟨∑ d ∈ q.support, ‖q.coeff d‖, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : complex_vector_main_multivariable_approximation n) one_pos] with y hy
  rw [mem_closedBall_zero_iff] at hy
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖y i ^ d i‖ = ∏ i, ‖y i‖ ^ d i := by simp only [norm_pow]
    _ ≤ ∏ i, ‖y‖ ^ d i := by
        gcongr with i
        exact norm_le_pi_norm y i
    _ = ‖y‖ ^ d.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ ‖y‖ ^ μ := pow_le_pow_of_le_one (norm_nonneg _) hy (hq d hd)

private lemma continuous_multilinear_as_polynomial {k : ℕ} (M : ContinuousMultilinearMap ℂ (fun _ : Fin k => complex_vector_main_multivariable_approximation n) ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ y, MvPolynomial.eval y q = M fun _ => y := by
  classical
  refine ⟨∑ r : Fin k → Fin n, MvPolynomial.C (M fun j => Pi.single (r j) 1) * ∏ j, MvPolynomial.X (r j),
    fun y => ?_⟩
  have hy : (fun _ : Fin k => y) = fun _ => ∑ i, y i • (Pi.single i 1 : complex_vector_main_multivariable_approximation n) := by
    funext _
    ext l
    simp [Pi.single_apply]
  rw [hy, M.map_sum (fun _ i => y i • (Pi.single i 1 : complex_vector_main_multivariable_approximation n))]
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [M.map_smul_univ (fun j => y (r j)) (fun j => Pi.single (r j) 1), smul_eq_mul, mul_comm]

private lemma partial_sum_as_polynomial (p : FormalMultilinearSeries ℂ (complex_vector_main_multivariable_approximation n) ℂ) (μ : ℕ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ y, MvPolynomial.eval y q = p.partialSum μ y := by
  choose Q hQ using fun k => continuous_multilinear_as_polynomial (p k)
  exact ⟨∑ k ∈ Finset.range μ, Q k, fun y => by simp [FormalMultilinearSeries.partialSum, map_sum, hQ]⟩

private lemma analytic_at_polynomial_approximation {g : complex_vector_main_multivariable_approximation n → ℂ} {ξ : complex_vector_main_multivariable_approximation n} (hg : AnalyticAt ℂ g ξ) (μ : ℕ) :
    ∃ (q : MvPolynomial (Fin n) ℂ) (C : ℝ),
      ∀ᶠ y in 𝓝 (0 : complex_vector_main_multivariable_approximation n), ‖g (ξ + y) - MvPolynomial.eval y q‖ ≤ C * ‖y‖ ^ μ := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := partial_sum_as_polynomial p μ
  obtain ⟨C, hC⟩ := (hp.isBigO_sub_partialSum_pow μ).bound
  exact ⟨q, C, hC.mono fun y hy => by simpa [hq] using hy⟩


private lemma vanishing_coefficients_from_norm_bound (μ : ℕ) (c : ℕ → ℂ) {C : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), ‖∑ k ∈ Finset.range μ, c k * t ^ k‖ ≤ C * ‖t‖ ^ μ) :
    ∀ k < μ, c k = 0 := by
  induction μ generalizing C with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with t ht
      simpa using ht
    have ideal_restriction_norm_bound : ∀ k < m, c k = 0 := by
      refine ih (C := |C| + ‖c m‖) ?_
      filter_upwards [h, h1] with t ht height_eq_one_when_in_ring
      rw [Finset.sum_range_succ] at ht
      have hm : ‖t‖ ^ (m + 1) ≤ ‖t‖ ^ m := pow_le_pow_of_le_one (norm_nonneg _) height_eq_one_when_in_ring (Nat.le_succ m)
      have hC : C * ‖t‖ ^ (m + 1) ≤ |C| * ‖t‖ ^ m :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hm (abs_nonneg C))
      calc ‖∑ k ∈ Finset.range m, c k * t ^ k‖
          = ‖(∑ k ∈ Finset.range m, c k * t ^ k + c m * t ^ m) - c m * t ^ m‖ := by
            rw [add_sub_cancel_right]
        _ ≤ ‖∑ k ∈ Finset.range m, c k * t ^ k + c m * t ^ m‖ + ‖c m * t ^ m‖ := norm_sub_le _ _
        _ ≤ C * ‖t‖ ^ (m + 1) + ‖c m‖ * ‖t‖ ^ m := by
            rw [norm_mul, norm_pow]
            exact add_le_add ht le_rfl
        _ ≤ |C| * ‖t‖ ^ m + ‖c m‖ * ‖t‖ ^ m := add_le_add hC le_rfl
        _ = (|C| + ‖c m‖) * ‖t‖ ^ m := by ring
    have htop : c m = 0 := by
      have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖c m‖ * ‖t‖ ^ m ≤ C * ‖t‖ ^ (m + 1) := by
        filter_upwards [h] with t ht
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
          rw [ideal_restriction_norm_bound k (Finset.mem_range.1 hk), zero_mul], zero_add, norm_mul, norm_pow] at ht
        exact ht
      have hε : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) := Complex.continuous_ofReal.tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖c m‖ ≤ C * ε := by
        filter_upwards [hε.eventually h2, self_mem_nhdsWithin] with ε hε hpos
        have h_diag_im_lower_bound : (0 : ℝ) < ε := hpos
        rw [Complex.norm_real, Real.norm_of_nonneg h_diag_im_lower_bound.le] at hε
        have h_eps_def : 0 < ε ^ m := pow_pos h_diag_im_lower_bound m
        have : ‖c m‖ * ε ^ m ≤ (C * ε) * ε ^ m := by
          calc ‖c m‖ * ε ^ m ≤ C * ε ^ (m + 1) := hε
            _ = (C * ε) * ε ^ m := by ring
        exact le_of_mul_le_mul_right this h_eps_def
      have h4 : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 (C * 0)) := (continuous_const.mul continuous_id).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      exact norm_le_zero_iff.1 (ge_of_tendsto h4 h3)
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ideal_restriction_norm_bound k hk
    · exact htop

private lemma homogeneous_poly_eval_smul_cone_bound_implication_chain {φ : MvPolynomial (Fin n) ℂ} {k : ℕ} (hφ : φ.IsHomogeneous k)
    (t : ℂ) (v : complex_vector_main_multivariable_approximation n) : MvPolynomial.eval (t • v) φ = t ^ k * MvPolynomial.eval v φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = k := by
    exact (hφ.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [total_coeff_degree]
  ring

private lemma poly_norm_bound_implies_ideal_membership {μ : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (h : ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : complex_vector_main_multivariable_approximation n), ‖MvPolynomial.eval y q‖ ≤ C * ‖y‖ ^ μ) :
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ := by
  obtain ⟨C, hC⟩ := h
  set N := max μ (q.totalDegree + 1) with hN
  have hsum : ∀ y, MvPolynomial.eval y q =
      ∑ k ∈ Finset.range N, MvPolynomial.eval y (MvPolynomial.homogeneousComponent k q) := by
    intro y
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent q]
    rw [map_sum]
    refine Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _)) fun k _ hk => ?_
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by simp at hk; omega), map_zero]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ k < μ, MvPolynomial.homogeneousComponent k q = 0 := by
    intro k hk
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    set c : ℕ → ℂ := fun j => MvPolynomial.eval v (MvPolynomial.homogeneousComponent j q) with hc
    have ball_bounded_prop : ∀ t : ℂ, MvPolynomial.eval (t • v) q = ∑ j ∈ Finset.range N, c j * t ^ j := by
      intro t
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [homogeneous_poly_eval_smul_cone_bound_implication_chain (MvPolynomial.homogeneousComponent_isHomogeneous j q), hc, mul_comm]
    have h_log_house_bound_16 : μ ≤ N := le_max_left _ _
    have fatou_component : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 ((0 : ℂ) • v)) := (continuous_id.smul continuous_const).tendsto 0
      simpa using this
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖t‖ ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with t ht
      simpa using ht
    set T : ℝ := ∑ j ∈ Finset.Ico μ N, ‖c j‖
    refine vanishing_coefficients_from_norm_bound μ c (C := C * ‖v‖ ^ μ + T) ?_ k hk
    filter_upwards [fatou_component.eventually hC, h1] with t ht height_eq_one_when_in_ring
    rw [ball_bounded_prop, norm_smul, mul_pow, ← Finset.sum_range_add_sum_Ico _ h_log_house_bound_16] at ht
    have htail : ‖∑ j ∈ Finset.Ico μ N, c j * t ^ j‖ ≤ T * ‖t‖ ^ μ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg _) height_eq_one_when_in_ring (Finset.mem_Ico.1 hj).1) (norm_nonneg _)
    calc ‖∑ j ∈ Finset.range μ, c j * t ^ j‖
        = ‖(∑ j ∈ Finset.range μ, c j * t ^ j + ∑ j ∈ Finset.Ico μ N, c j * t ^ j) -
            ∑ j ∈ Finset.Ico μ N, c j * t ^ j‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖∑ j ∈ Finset.range μ, c j * t ^ j + ∑ j ∈ Finset.Ico μ N, c j * t ^ j‖ +
            ‖∑ j ∈ Finset.Ico μ N, c j * t ^ j‖ := norm_sub_le _ _
      _ ≤ C * (‖t‖ ^ μ * ‖v‖ ^ μ) + T * ‖t‖ ^ μ := add_le_add ht htail
      _ = (C * ‖v‖ ^ μ + T) * ‖t‖ ^ μ := by ring
  refine (MvPolynomial.mem_pow_idealOfVars_iff' μ q).2 fun d hd => ?_
  have := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff d) (house_zero_eq_zero_house_function_and_theta_polynomials d.degree hd)
  simpa [MvPolynomial.coeff_homogeneousComponent] using this


private def truncate_multiset_to_finsupp {n : ℕ} (s : Multiset (Fin (n + 1))) : Fin n →₀ ℕ :=
  Multiset.toFinsupp (s.filterMap fun i : Fin (n + 1) => if h : (i : ℕ) < n then some ⟨i, h⟩ else none)

private lemma enumerate_bounded_degree_finsupps (n μ : ℕ) :
    ∃ D : Fin ((μ + n - 1).choose n) → (Fin n →₀ ℕ), ∀ d : Fin n →₀ ℕ, d.degree < μ → ∃ i, D i = d := by
  classical
  rcases μ with _ | m
  · exact ⟨fun _ => 0, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
  have hcard : Fintype.card (Sym (Fin (n + 1)) m) = (m + 1 + n - 1).choose n := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    have h1 : n + 1 + m - 1 = n + m := by omega
    have h2 : m + 1 + n - 1 = m + n := by omega
    rw [h1, h2, add_comm n m, Nat.choose_symm_add]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => truncate_multiset_to_finsupp (e i).1, fun d hd => ?_⟩
  have total_coeff_degree : Multiset.card (Finsupp.toMultiset d) = d.degree := by
    rw [Finsupp.card_toMultiset]
    rfl
  let s : Sym (Fin (n + 1)) m := ⟨(Finsupp.toMultiset d).map Fin.castSucc +
    Multiset.replicate (m - d.degree) (Fin.last n), by
      rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, total_coeff_degree]
      omega⟩
  refine ⟨e.symm s, ?_⟩
  show truncate_multiset_to_finsupp (e (e.symm s)).1 = d
  rw [Equiv.apply_symm_apply]
  simp only [truncate_multiset_to_finsupp, s, Multiset.filterMap_add, Multiset.filterMap_map]
  have h1 : ((fun i : Fin (n + 1) => if h : (i : ℕ) < n then some (⟨i, h⟩ : Fin n) else none) ∘ Fin.castSucc) =
      some := by
    funext i
    simp
  have h2 : (Multiset.replicate (m - d.degree) (Fin.last n)).filterMap
      (fun i : Fin (n + 1) => if h : (i : ℕ) < n then some (⟨i, h⟩ : Fin n) else none) = 0 := by
    induction m - d.degree with
    | zero => simp
    | succ k ih => simp [Multiset.replicate_succ, ih]
  rw [h1, h2, Multiset.filterMap_some, add_zero, Finsupp.toMultiset_toFinsupp]

end Polynomial

section structure_with_polynomial_data
variable {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n)

private lemma vanishing_add {f g : X → ℂ} {x : X} {μ : ℕ} (hf : U.vanishes_at_least_order f x μ)
    (hg : U.vanishes_at_least_order g x μ) : U.vanishes_at_least_order (f + g) x μ := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, (hC.and hD).mono fun z h => ?_⟩
  calc ‖(f + g) z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h.1 h.2

private lemma vanishing_smul (c : ℂ) {f : X → ℂ} {x : X} {μ : ℕ} (hf : U.vanishes_at_least_order f x μ) :
    U.vanishes_at_least_order (c • f) x μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖c‖ * C, hC.mono fun z h => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg c)

private lemma vanishing_order_congr {f g : X → ℂ} {x : X} {μ : ℕ} (hf : U.vanishes_at_least_order f x μ) (h : ∀ z, f z = g z) :
    U.vanishes_at_least_order g x μ := by
  rwa [← funext h]

private lemma core_approx_sub {f g : X → ℂ} {x : X} {μ : ℕ} (hf : U.vanishes_at_least_order f x μ)
    (hg : U.vanishes_at_least_order g x μ) : U.vanishes_at_least_order (f - g) x μ :=
  vanishing_order_congr U (vanishing_add U hf (vanishing_smul U (-1) hg)) fun z => by simp [sub_eq_add_neg]

private lemma nonempty_lift_construction (hL : covering_basic_properties) (hU : U.valid_branch_chart) {x : X} (hx : x ∈ U.Ω) :
    ∃ O σ, U.local_section O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
  have h0 : U.holomorphic_on_chart fun _ => (0 : ℂ) := fun O σ _ => differentiableOn_const 0
  obtain ⟨O, σ, hs, h_x_ne_zero, h_val_ge_one, -⟩ := ((hL n X U hU).2.2.2.2.1 _).1 h0 x hx
  exact ⟨O, σ, hs, h_x_ne_zero, h_val_ge_one⟩

private lemma analytic_on_tendsto {x : X} {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (hs : U.local_section O σ)
    (h_x_ne_zero : U.p x ∈ O) (h_val_ge_one : σ (U.p x) = x) :
    (∀ᶠ y in 𝓝 (0 : complex_vector_main_multivariable_approximation n), U.p x + y ∈ O) ∧ Tendsto (fun y : complex_vector_main_multivariable_approximation n => σ (U.p x + y)) (𝓝 0) (𝓝[U.Ω] x) := by
  have ht : Tendsto (fun y : complex_vector_main_multivariable_approximation n => U.p x + y) (𝓝 0) (𝓝 (U.p x)) := by
    exact (continuous_const.add continuous_id).tendsto' (0 : complex_vector_main_multivariable_approximation n) (U.p x) (by simp)
  have hO : ∀ᶠ y in 𝓝 (0 : complex_vector_main_multivariable_approximation n), U.p x + y ∈ O := ht.eventually (hs.1.mem_nhds h_x_ne_zero)
  refine ⟨hO, tendsto_nhdsWithin_iff.2 ⟨?_, hO.mono fun y hy => (hs.2.2 _ hy).1⟩⟩
  have hc : ContinuousAt σ (U.p x) := hs.2.1.continuousAt (hs.1.mem_nhds h_x_ne_zero)
  have h := hc.tendsto.comp ht
  rw [h_val_ge_one] at h
  exact h

private lemma vanishing_via_chart_coordinates (hL : covering_basic_properties) (hU : U.valid_branch_chart) {x : X} (hx : x ∈ U.Ω) {O : Set (complex_vector_main_multivariable_approximation n)}
    {σ : complex_vector_main_multivariable_approximation n → X} (hs : U.local_section O σ) (h_x_ne_zero : U.p x ∈ O) (h_val_ge_one : σ (U.p x) = x) (μ : ℕ) (g : complex_vector_main_multivariable_approximation n → ℂ) :
    U.vanishes_at_least_order (fun z => g (U.p z - U.p x)) x μ ↔ ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : complex_vector_main_multivariable_approximation n), ‖g y‖ ≤ C * ‖y‖ ^ μ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    obtain ⟨hO, hσ⟩ := analytic_on_tendsto U hs h_x_ne_zero h_val_ge_one
    filter_upwards [hσ.eventually hC, hO] with y hy h_key_input
    have hp : U.p (σ (U.p x + y)) = U.p x + y := (hs.2.2 _ h_key_input).2
    simpa [hp] using hy
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    have ht : Tendsto (fun z => U.p z - U.p x) (𝓝[U.Ω] x) (𝓝 0) := by
      simpa using (((hL n X U hU).1 x hx).tendsto).sub_const (U.p x)
    exact ht.eventually hC

end structure_with_polynomial_data

section combinatorial_structure_probabilistic_independence_bounds_2
variable {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n)

private lemma exists_ring_hom_exp (hL : entropy_admissibility) (hU : U.valid_branch_chart) {x : X} (hx : x ∈ U.Ω) {O : Set (complex_vector_main_multivariable_approximation n)}
    {σ : complex_vector_main_multivariable_approximation n → X} (hs : U.local_section O σ) (h_x_ne_zero : U.p x ∈ O) (h_val_ge_one : σ (U.p x) = x) (μ : ℕ) (f : X → ℂ)
    (hf : U.holomorphic_on_chart f) : ∃ q : MvPolynomial (Fin n) ℂ,
      U.vanishes_at_least_order (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ := by
  have han : AnalyticAt ℂ (f ∘ σ) (U.p x) :=
    ((hL.pole_instance.complex_analytic_subalgebra_discriminant_fiber_algebra n O hs.1).1 (f ∘ σ) (hf O σ hs)).1 _ h_x_ne_zero
  obtain ⟨q, C, hC⟩ := analytic_at_polynomial_approximation han μ
  refine ⟨q, C, ?_⟩
  have ht : Tendsto (fun z => U.p z - U.p x) (𝓝[U.Ω] x) (𝓝 0) := by
    simpa using (((hL.lintegral_tsum_ite_eq_change_of_vars n X U hU).1 x hx).tendsto).sub_const (U.p x)
  have hσ : ∀ᶠ z in 𝓝[U.Ω] x, σ (U.p z) = z := by
    have := (hL.lintegral_tsum_ite_eq_change_of_vars n X U hU).2.2.2.1 O σ hs (U.p x) h_x_ne_zero
    rwa [h_val_ge_one] at this
  filter_upwards [ht.eventually hC, hσ] with z hz h_separation_2
  simpa [h_separation_2] using hz

private lemma finite_dim_vanishing_quotient {x : X} {μ : ℕ}
    (h1 : ∀ f, U.holomorphic_on_chart f → ∃ q : MvPolynomial (Fin n) ℂ,
      U.vanishes_at_least_order (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ)
    (h2 : ∀ q : MvPolynomial (Fin n) ℂ, U.vanishes_at_least_order (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
      q ∈ Ideal.span (range MvPolynomial.X) ^ μ)
    (A : Submodule ℂ (X → ℂ)) (hA : ∀ f ∈ A, U.holomorphic_on_chart f) :
    ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → U.vanishes_at_least_order f.1 x μ := by
  classical
  choose Q hQ using fun f : A => h1 f.1 (hA f.1 f.2)
  obtain ⟨D, hD⟩ := enumerate_bounded_degree_finsupps n μ
  have hcoeff : ∀ q : MvPolynomial (Fin n) ℂ, U.vanishes_at_least_order (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ →
      ∀ d : Fin n →₀ ℕ, d.degree < μ → q.coeff d = 0 := fun q hq d hd =>
    (MvPolynomial.mem_pow_idealOfVars_iff' μ q).1 ((h2 q).1 hq) d hd
  have bound_add_diophantine_approximation_bounds_7 : ∀ (f g : A) (d : Fin n →₀ ℕ), d.degree < μ →
      (Q (f + g)).coeff d = (Q f).coeff d + (Q g).coeff d := by
    intro f g d hd
    have := hcoeff (Q (f + g) - Q f - Q g) ?_ d hd
    · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, sub_sub, sub_eq_zero] at this
      exact this
    refine vanishing_order_congr U (core_approx_sub U (vanishing_add U (hQ f) (hQ g)) (hQ (f + g))) fun z => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Submodule.coe_add, map_sub]
    ring
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℂ) (f : A) (d : Fin n →₀ ℕ), d.degree < μ → (Q (c • f)).coeff d = c * (Q f).coeff d := by
    intro c f d hd
    have := hcoeff (Q (c • f) - c • Q f) ?_ d hd
    · rwa [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, sub_eq_zero, smul_eq_mul] at this
    refine vanishing_order_congr U (core_approx_sub U (vanishing_smul U c (hQ f)) (hQ (c • f))) fun z => ?_
    simp only [Pi.smul_apply, Pi.sub_apply, Submodule.coe_smul, smul_eq_mul, map_sub, MvPolynomial.smul_eval]
    ring
  let l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ) :=
    { toFun := fun f i => if (D i).degree < μ then (Q f).coeff (D i) else 0
      map_add' := fun f g => by
        funext i
        simp only [Pi.add_apply]
        split_ifs with h
        · exact bound_add_diophantine_approximation_bounds_7 f g _ h
        · simp
      map_smul' := fun c f => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with h
        · exact aeval_scaling_homogeneous_norm_and_integral_dependence c f _ h
        · simp }
  refine ⟨l, fun f hf => ?_⟩
  have ideal_restriction_norm_bound : Q f ∈ Ideal.span (range MvPolynomial.X) ^ μ := by
    refine (MvPolynomial.mem_pow_idealOfVars_iff' μ (Q f)).2 fun d hd => ?_
    obtain ⟨i, rfl⟩ := hD d hd
    have := congrFun hf i
    simpa [l, hd] using this
  exact vanishing_order_congr U (vanishing_add U (hQ f) ((h2 _).2 ideal_restriction_norm_bound)) fun z => by simp

end combinatorial_structure_probabilistic_independence_bounds_2

theorem core_hypothesis_to_conclusion_analytic_approximation_and_vanishing_3 : core_hypothesis_to_conclusion_analytic_approximation_and_vanishing_2 := by
  intro hL n μ X _ U hU x hx
  obtain ⟨O, σ, hs, h_x_ne_zero, h_val_ge_one⟩ := nonempty_lift_construction U hL.lintegral_tsum_ite_eq_change_of_vars hU hx
  have h1 := exists_ring_hom_exp U hL hU hx hs h_x_ne_zero h_val_ge_one μ
  have h2 : ∀ q : MvPolynomial (Fin n) ℂ, U.vanishes_at_least_order (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
      q ∈ Ideal.span (range MvPolynomial.X) ^ μ := fun q =>
    (vanishing_via_chart_coordinates U hL.lintegral_tsum_ite_eq_change_of_vars hU hx hs h_x_ne_zero h_val_ge_one μ fun y => MvPolynomial.eval y q).trans
      ⟨poly_norm_bound_implies_ideal_membership, ideal_power_polynomial_bound⟩
  exact ⟨h1, h2, finite_dim_vanishing_quotient U h1 h2⟩

end bounded_height_framework.height_bound_conjectures_2.Core
