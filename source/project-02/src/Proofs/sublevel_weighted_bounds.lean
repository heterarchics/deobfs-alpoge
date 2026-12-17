import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

private theorem valuation_nonneg_on_module {n : ℕ} {X : Type} (U : structure_with_polynomial_data X n) (x : X) : 0 ≤ U.α x := by
  unfold structure_with_polynomial_data.α
  apply Real.log_nonneg
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem sublevel_set_monotone_valuation_dimension_and_covering_bounds_4 {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.submatrix_adjugate_row ψ₁ ⊆ U.submatrix_adjugate_row ψ₂ := by
  intro f hf
  obtain ⟨hf, hz, hm⟩ := hf
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold structure_with_polynomial_data.top_val
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  simp only []
  gcongr
  exact h x.1 x.2.1

private theorem sublevel_set_monotone_analytic_approximation_and_vanishing {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.bounded_function_subalgebra ψ₁ ⊆ U.bounded_function_subalgebra ψ₂ := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (ψ₁ x) := hC x hx
    _ ≤ max C 0 * Real.exp (ψ₁ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (ψ₂ x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h x hx)) (le_max_right _ _)

private theorem lower_bound_on_invariant {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (hl : entropy_admissibility)
    (hU : U.valid_branch_chart) (φ : X → ℝ) (hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) (c : ℝ) (k b : ℕ) (hk : 0 < k)
    (hdim : ∀ m : ℕ, 0 < m → c * ((m * k : ℕ) : ℝ) ^ (n + 1) ≤
      (n + 1).factorial * dim (U.bounded_function_subalgebra (((m * k : ℕ) : ℝ) • φ + (b : ℝ) • U.α))) :
    c ≤ U.atom_2 φ := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.weakly_differentiable_of_norm_bounded (n + 1) X U hU
  have hfd := (hl.chart_growth_finiteness (n + 1) X U hU).2
  have has_good_limit_3 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span hα
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold structure_with_polynomial_data.atom_2
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (φ + (ε : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ has_good_limit_3)
  obtain ⟨-, -, -, -, C, hC⟩ := hfd _ hψ
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro a
    set m : ℕ := ⌈max a ((b + n + 2) / (ε : ℝ))⌉₊ + 1 with h_m_def
    have hm0 : 0 < m := by omega
    have hmax : max a ((b + n + 2) / (ε : ℝ)) ≤ m := by
      rw [h_m_def]; push_cast
      linarith [Nat.le_ceil (max a ((b + n + 2) / (ε : ℝ)))]
    set s : ℝ := ((m * k : ℕ) : ℝ) with h_sigma_over_sqrt_m
    have hms : (m : ℝ) ≤ s := by
      rw [h_sigma_over_sqrt_m]; push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hs0 : 0 < s := lt_of_lt_of_le (by exact_mod_cast hm0) hms
    have h_second_component_3 : (b + n + 2 : ℝ) ≤ s * ε := by
      have h1 : (b + n + 2) / (ε : ℝ) ≤ s := le_trans (le_trans (le_max_right _ _) hmax) hms
      rwa [div_le_iff₀ hε] at h1
    refine ⟨s, le_trans (le_trans (le_max_left _ _) hmax) hms, ?_⟩
    have psi_zero_eq : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (s • φ + (b : ℝ) • U.α) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ has_good_limit_3)
    have hsub := (hfd _ psi_zero_eq).2.2.2.1
    have hincl : U.bounded_function_subalgebra (s • φ + (b : ℝ) • U.α) ⊆ U.submatrix_adjugate_row (s • (φ + (ε : ℝ) • U.α)) := by
      refine hsub.trans (sublevel_set_monotone_valuation_dimension_and_covering_bounds_4 U fun x _ => ?_)
      have := valuation_nonneg_on_module U x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      nlinarith
    have hfin := (hfd _ (Submodule.smul_mem _ s hψ)).1
    have h_moller_cond : dim (U.bounded_function_subalgebra (s • φ + (b : ℝ) • U.α)) ≤ dim (U.submatrix_adjugate_row (s • (φ + (ε : ℝ) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono hincl)
    have h1 := hdim m hm0
    rw [le_div_iff₀ (pow_pos hs0 _)]
    calc c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.bounded_function_subalgebra (s • φ + (b : ℝ) • U.α)) := h1
      _ ≤ _ := by
        gcongr
  · refine Filter.isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s ^ (n + 1) := pow_pos (by linarith) _
    rw [div_le_iff₀ hs0]
    have := hC s hs
    have hf : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc ((n + 1).factorial : ℝ) * dim (U.submatrix_adjugate_row (s • (φ + (ε : ℝ) • U.α)))
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hf
      _ = _ := by ring

private theorem card_bound_by_sublevel_dim {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) (hl : entropy_admissibility) (hU : U.valid_branch_chart)
    {ψ : X → ℝ} (hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ) {κ : Type} [Fintype κ] (F : κ → X → ℂ) (hF : LinearIndependent ℂ F)
    (hmem : ∀ x, F x ∈ U.bounded_function_subalgebra ψ) : Fintype.card κ ≤ dim (U.bounded_function_subalgebra ψ) := by
  have := ((hl.chart_growth_finiteness n X U hU).2 ψ hψ).2.1
  let G : κ → Submodule.span ℂ (U.bounded_function_subalgebra ψ) := fun x => ⟨F x, Submodule.subset_span (hmem x)⟩
  have hG : LinearIndependent ℂ G := LinearIndependent.of_comp (Submodule.span ℂ (U.bounded_function_subalgebra ψ)).subtype hF
  exact hG.fintype_card_le_finrank

private theorem product_in_sublevel_space {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f g : X → ℂ} {φ ψ : X → ℝ}
    (hf : f ∈ U.bounded_function_subalgebra φ) (hg : U.monodromy_around_circle g) (hgb : ∃ C : ℝ, ∀ y ∈ U.Ω, ‖g y‖ ^ 2 ≤ C * Real.exp (ψ y)) :
    (fun y => f y * g y) ∈ U.bounded_function_subalgebra (φ + ψ) := by
  obtain ⟨hfh, rational_in_zmultiples_implies_zero, C₁, hC₁⟩ := hf
  obtain ⟨C₂, hC₂⟩ := hgb
  refine ⟨fun O τ hτ => (hfh O τ hτ).mul (hg O τ hτ), fun y hy => by simp [rational_in_zmultiples_implies_zero y hy], C₁ * C₂, fun y hy => ?_⟩
  have h1 := hC₁ y hy
  have h2 := hC₂ y hy
  rw [norm_mul, mul_pow, Pi.add_apply, Real.exp_add]
  calc ‖f y‖ ^ 2 * ‖g y‖ ^ 2 ≤ (C₁ * Real.exp (φ y)) * (C₂ * Real.exp (ψ y)) :=
        mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ = C₁ * C₂ * (Real.exp (φ y) * Real.exp (ψ y)) := by ring

private theorem power_preserves_weighted_class {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f : X → ℂ} {φ : X → ℝ}
    (hf : f ∈ U.bounded_function_subalgebra φ) (p : ℕ) (hp : 0 < p) : (fun y => f y ^ p) ∈ U.bounded_function_subalgebra ((p : ℝ) • φ) := by
  obtain ⟨hfh, rational_in_zmultiples_implies_zero, C, hC⟩ := hf
  refine ⟨fun O τ hτ => (hfh O τ hτ).pow p, fun y hy => by simp [rational_in_zmultiples_implies_zero y hy, hp.ne'], C ^ p, fun y hy => ?_⟩
  rw [norm_pow, ← pow_mul, pow_mul', Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC y hy) _

private theorem vanishing_order_product_bounded {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f g : X → ℂ} {x : X} {N : ℕ}
    (hf : U.integral_element_at_point f x N) (B : ℝ) (hg : ∀ᶠ z in 𝓝[U.Ω] x, ‖g z‖ ≤ B) :
    U.integral_element_at_point (fun z => f z * g z) x N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * max B 0, ?_⟩
  filter_upwards [hC, hg] with z h1 h2
  rw [norm_mul]
  have h3 : ‖g z‖ ≤ max B 0 := h2.trans (le_max_left _ _)
  calc ‖f z‖ * ‖g z‖ ≤ (C * ‖U.p z - U.p x‖ ^ N) * max B 0 :=
        mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = C * max B 0 * ‖U.p z - U.p x‖ ^ N := by ring

private theorem vanishing_order_sum {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {κ : Type} (t : Finset κ)
    (f : κ → X → ℂ) {x : X} {N : ℕ} (hf : ∀ i ∈ t, U.integral_element_at_point (f i) x N) :
    U.integral_element_at_point (fun z => ∑ i ∈ t, f i z) x N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun z => by simp⟩
  | insert a t ha ih =>
    obtain ⟨C, hC⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨D, hD⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with z h1 h2
    rw [Finset.sum_insert ha]
    calc ‖f a z + ∑ i ∈ t, f i z‖ ≤ ‖f a z‖ + ‖∑ i ∈ t, f i z‖ := norm_add_le _ _
      _ ≤ C * ‖U.p z - U.p x‖ ^ N + D * ‖U.p z - U.p x‖ ^ N := add_le_add h1 h2
      _ = (C + D) * ‖U.p z - U.p x‖ ^ N := by ring

private theorem vanishing_order_power {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {f : X → ℂ} {x : X} {a : ℕ}
    (hf : U.integral_element_at_point f x a) (p : ℕ) : U.integral_element_at_point (fun z => f z ^ p) x (p * a) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C ^ p, ?_⟩
  filter_upwards [hC] with z h
  rw [norm_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h p

private theorem vanishing_order_div_nonvanishing {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {s h : X → ℂ} {x : X}
    {N : ℕ} (frame_derivative_formula : U.integral_element_at_point (fun z => s z * h z) x N) (hs : ContinuousWithinAt s U.Ω x) (hs0 : s x ≠ 0) :
    U.integral_element_at_point h x N := by
  obtain ⟨C, hC⟩ := frame_derivative_formula
  have hpos : 0 < ‖s x‖ := norm_pos_iff.2 hs0
  have box_extension_bound : ∀ᶠ z in 𝓝[U.Ω] x, ‖s x‖ / 2 < ‖s z‖ := hs.norm.eventually (lt_mem_nhds (half_lt_self hpos))
  refine ⟨C * (2 / ‖s x‖), ?_⟩
  filter_upwards [hC, box_extension_bound] with z h1 h2
  rw [norm_mul] at h1
  have h4 : ‖h z‖ * (‖s x‖ / 2) ≤ C * ‖U.p z - U.p x‖ ^ N :=
    le_trans (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)) (by rw [mul_comm]; exact h1)
  calc ‖h z‖ = ‖h z‖ * (‖s x‖ / 2) * (2 / ‖s x‖) := by field_simp
    _ ≤ C * ‖U.p z - U.p x‖ ^ N * (2 / ‖s x‖) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = C * (2 / ‖s x‖) * ‖U.p z - U.p x‖ ^ N := by ring

private theorem linear_independence_via_vanishing_order {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n) {r : ℕ}
    {ι : Fin r → Type} [∀ j, Fintype (ι j)] (N : ℕ) (x : Fin r → X) (hx : ∀ j, x j ∈ U.Ω)
    (s : Fin r → X → ℂ) (hs : ∀ j, ContinuousOn (s j) U.Ω) (hs0 : ∀ j, s j (x j) ≠ 0)
    (integrality_under_hasse_derivative_property : ∀ i j, i < j → U.integral_element_at_point (s j) (x i) N) (F : ∀ j, ι j → X → ℂ)
    (hF : ∀ j a, ContinuousOn (F j a) U.Ω)
    (hind : ∀ j (g : ι j → ℂ), U.integral_element_at_point (∑ a, g a • F j a) (x j) N → g = 0) :
    LinearIndependent ℂ (fun y : (Σ j, ι j) => fun z => s y.1 z * F y.1 y.2 z) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∀ z, ∑ y, g y * (s y.1 z * F y.1 y.2 z) = 0 := by
    intro z
    have := congrFun hg z
    simpa [Finset.sum_apply] using this
  suffices h : ∀ j : Fin r, ∀ a, g ⟨j, a⟩ = 0 by
    intro y; exact h y.1 y.2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have hsplit : ∀ z, s j z * ∑ a, g ⟨j, a⟩ * F j a z =
      -∑ y, if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
    intro z
    rw [eq_neg_iff_add_eq_zero]
    have e1 : s j z * ∑ a, g ⟨j, a⟩ * F j a z =
        ∑ y, if y.1 = j then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · ring
        · exact absurd rfl h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [e1, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (hg' z)
    rcases lt_trichotomy y.1 j with h | h | h
    · have : g y = 0 := ih y.1 h y.2
      simp [this]
    · simp [h]
    · simp [h, h.ne']
  have hH : U.integral_element_at_point (fun z => ∑ y ∈ Finset.univ,
      (fun y z => if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0) y z) (x j) N := by
    refine vanishing_order_sum U Finset.univ _ fun y _ => ?_
    by_cases h : j < y.1
    · simp only [h, ↓reduceIte]
      have hc := ((hF y.1 y.2) (x j) (hx j)).norm
      have h1 := vanishing_order_product_bounded U (integrality_under_hasse_derivative_property j y.1 h) (‖g y‖ * (‖F y.1 y.2 (x j)‖ + 1))
        (g := fun z => g y * F y.1 y.2 z) (by
          filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one _))] with z hz
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))
      refine (congrArg (fun f => U.integral_element_at_point f (x j) N) ?_).mp h1
      funext z; ring
    · simp only [h, ↓reduceIte]
      exact ⟨0, Filter.Eventually.of_forall fun z => by simp⟩
  have hG : U.integral_element_at_point (fun z => s j z * (∑ a, g ⟨j, a⟩ • F j a) z) (x j) N := by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, ?_⟩
    filter_upwards [hC] with z hz
    have e : s j z * (∑ a, g ⟨j, a⟩ • F j a) z =
        -∑ y, if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hsplit z
    rw [e, norm_neg]
    exact hz
  have := hind j (fun a => g ⟨j, a⟩) (vanishing_order_div_nonvanishing U hG ((hs j) (x j) (hx j)) (hs0 j))
  intro a
  exact congrFun this a

theorem main_result_placeholder : prop_n_analytic_approximation_and_vanishing := by
  intro hl _ n c μ t r X _ U Λ x hU hΛ ht hx
  classical
  have hS : U.valid_branch_chart := hU.1
  have hαt : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation U.α := Submodule.subset_span (hl.weakly_differentiable_of_norm_bounded (n + 1) X U hS).2.2.2.2.2.2.1
  have hcont : ∀ f, U.monodromy_around_circle f → ContinuousOn f U.Ω := (hl.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hS).2.2.2.2.2.1
  simp only [structure_with_polynomial_data.combinatorial_structure_probabilistic_independence_bounds_2] at hx
  have h_sub_eq : ∀ i, x i ∈ U.Ω := fun i => (hx i).1
  choose c' F h_weight_le h_f_exists using fun i => (hx i).2.1
  choose k hk σ injective_sigma sigma_nonzero h_supported_2 using fun i => (hx i).2.2
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = ∏ i, k i := ⟨∏ i, k i, rfl⟩
  have k0_pos : 0 < K₀ := hK₀ ▸ Finset.prod_pos fun i _ => hk i
  have hdvd : ∀ i, ∃ e, k i * e = K₀ := fun i =>
    by
    obtain ⟨e, h⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    exact ⟨e, by rw [hK₀, h]⟩
  choose e he using hdvd
  have h_exp_pos : ∀ i, 0 < e i := fun i => by
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · have := he i; rw [h, mul_zero] at this; omega
    · exact h
  set b : ℕ := ∑ i, c' i with hb
  have hcb : ∀ i, (c' i : ℝ) ≤ b := fun i => by
    exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (c' j)) (Finset.mem_univ i)
  have log_bound_7 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hφ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (Λ + ((c : ℝ) / t) • U.α) := Submodule.add_mem _ hΛ (Submodule.smul_mem _ _ hαt)
  refine lower_bound_on_invariant U hl hS _ hφ _ (t * K₀) b (Nat.mul_pos ht k0_pos) fun m hm => ?_
  set M : ℕ := m * (t * K₀) with hM
  set l : ℕ := m * K₀ with hl'
  have hψ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hαt)
  have hG := linear_independence_via_vanishing_order U (ι := fun _ => Fin ((l * (t * μ) + n).choose (n + 1)))
    (l * (t * μ)) x h_sub_eq (fun i z => σ i z ^ (m * t * e i))
    (fun i => (hcont _ (injective_sigma i).1).pow _) (fun i => pow_ne_zero _ (sigma_nonzero i))
    (fun i j hij => by
      have h1 := vanishing_order_power U (h_supported_2 j i hij) (m * t * e j)
      have h2 : m * t * e j * (k j * μ) = l * (t * μ) := by rw [hl', ← he j]; ring
      rwa [h2] at h1)
    (fun i => F i l) (fun i a => hcont _ (h_weight_le i l a).1) (fun i => h_f_exists i l)
  have hmem : ∀ y : (Σ _ : Fin r, Fin ((l * (t * μ) + n).choose (n + 1))),
      (fun z => σ y.1 z ^ (m * t * e y.1) * F y.1 l y.2 z) ∈
        U.bounded_function_subalgebra ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α) := by
    rintro ⟨i, a⟩
    have h1 := power_preserves_weighted_class U (injective_sigma i) (m * t * e i) (Nat.mul_pos (Nat.mul_pos hm ht) (h_exp_pos i))
    obtain ⟨h_f_prop, -, C, hC⟩ := h_weight_le i l a
    have h2 := product_in_sublevel_space U h1 h_f_prop ⟨C, hC⟩
    refine sublevel_set_monotone_analytic_approximation_and_vanishing U (fun z _ => ?_) h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : ((m * t * e i : ℕ) : ℝ) * ((k i : ℝ) * Λ z) = (M : ℝ) * Λ z := by
      rw [← mul_assoc]; congr 1; rw [hM, ← he i]; push_cast; ring
    have h4 : ((l * c + c' i : ℕ) : ℝ) = (M : ℝ) * ((c : ℝ) / t) + c' i := by
      rw [hM, hl']; push_cast; field_simp
    rw [h3, h4]
    have := mul_le_mul_of_nonneg_right (hcb i) (valuation_nonneg_on_module U z)
    nlinarith
  have hcard := card_bound_by_sublevel_dim U hl hS hψ _ hG hmem
  have h_sum_choose : (l * (t * μ)) ^ (n + 1) ≤ (n + 1).factorial * (l * (t * μ) + n).choose (n + 1) := by
    have h := Nat.pow_sub_le_descFactorial (l * (t * μ) + n) (n + 1)
    rwa [Nat.descFactorial_eq_factorial_mul_choose, show l * (t * μ) + n + 1 - (n + 1) = l * (t * μ) by omega] at h
  have key : r * μ ^ (n + 1) * M ^ (n + 1) ≤
      (n + 1).factorial * dim (U.bounded_function_subalgebra ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α)) := by
    calc r * μ ^ (n + 1) * M ^ (n + 1) = r * (l * (t * μ)) ^ (n + 1) := by rw [hM, hl']; ring
      _ ≤ r * ((n + 1).factorial * (l * (t * μ) + n).choose (n + 1)) := Nat.mul_le_mul_left _ h_sum_choose
      _ = (n + 1).factorial * Fintype.card (Σ _ : Fin r, Fin ((l * (t * μ) + n).choose (n + 1))) := by
        simp [Fintype.card_sigma]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  exact_mod_cast key

end bounded_height_framework.height_bound_conjectures_2.Core
