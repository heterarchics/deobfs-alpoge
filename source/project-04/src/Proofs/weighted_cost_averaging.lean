import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z] [MulAction G T]

private lemma shift_zero_returns_original_sequence (ξ : complex_vector_main_multivariable_approximation 1) : frame_point_map (ξ 0) = ξ :=
  funext fun j => by rw [Subsingleton.elim j 0]; rfl

private def per_vertex_budget (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : ℝ := ‖s (h⁻¹ • z)‖ ^ 2 / fiber_norm_sum π s (π z)

private def relation_subgroup (c : T → T → ℝ) (t₀ b β : T) (p : G → ℝ) : ℝ := ∑' h : G, (c (h • t₀) b - c (h • t₀) β) * p h

open Classical in
private def pair_def (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : structure_with_polynomial_data X 1) (π : Z → X)
    (τ : Fin C.max_fiber_cardinality → ℂ → Z) (t₀ : T) (z : Z) : T :=
  if hz : ∃ q : G × Fin C.max_fiber_cardinality, q.1 • τ q.2 (C.p (π z) 0) = z then (Classical.choose hz).1 • t₀ else t₀

private lemma cost_triangle_inequality {c : T → T → ℝ} (hc : bounded_antisymmetric_cocycle c) (r b β : T) :
    |c r b - c r β| ≤ 1 / 2 + |c b β| := by
  have h1 := hc.bound r b β
  have h2 := hc.anti β r
  have h3 : c r b - c r β = cyclic_triplet_cost c r b β - c b β := by unfold cyclic_triplet_cost; linarith
  rw [h3]
  exact (abs_sub _ _).trans (by linarith)

omit [TopologicalSpace X] [TopologicalSpace Z] in
private lemma inverse_power_nonneg (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : 0 ≤ per_vertex_budget π s z h :=
  div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma cost_difference_summable {c : T → T → ℝ} (hc : bounded_antisymmetric_cocycle c) (t₀ b β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) : Summable fun h : G => (c (h • t₀) b - c (h • t₀) β) * p h := by
  refine Summable.of_norm_bounded (hp.summable.mul_left (1 / 2 + |c b β|)) fun h => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 h)]
  exact mul_le_mul_of_nonneg_right (cost_triangle_inequality hc _ _ _) (hp0 h)

private lemma averaged_cost_difference_formula {c : T → T → ℝ} (hc : bounded_antisymmetric_cocycle c) (t₀ b b' β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) :
    relation_subgroup c t₀ b' β p - relation_subgroup c t₀ b β p = ∑' h : G, (c (h • t₀) b' - c (h • t₀) b) * p h := by
  unfold relation_subgroup
  rw [← (cost_difference_summable hc t₀ b' β hp hp0).tsum_sub (cost_difference_summable hc t₀ b β hp hp0)]
  exact tsum_congr fun h => by ring

private lemma smooth_weight_and_summability {C : structure_with_polynomial_data X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : one_dim_setup G C π c s L) (hL : order_one_dim_cover_property) (hC : order_condition_full) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : local_section_condition (C.pull π) O τ) :
    (∀ (κ : G → ℝ) (M : ℝ), (∀ h, |κ h| ≤ M) →
      ContDiffOn ℝ 2 (step_mean κ (normalized_squared_norm fun (h : G) t => s (h⁻¹ • τ t))) O) ∧
    ∀ t ∈ O, per_vertex_budget (G := G) π s (τ t) = normalized_squared_norm (fun (h : G) t => s (h⁻¹ • τ t)) t ∧ HasSum (per_vertex_budget (G := G) π s (τ t)) 1 := by
  obtain ⟨-, -, -, -, h_extra_44⟩ := hL X Z G C π hD.lift_to_QD hD.principal
  obtain ⟨-, -, -, weighted_monomial_function⟩ := h_extra_44 O τ hτ
  obtain ⟨hf, h_sum_bound_8⟩ := weighted_monomial_function s L hD.direction_sum_bound hD.cont
  have hypothesis_2 : ∀ t ∈ O, ∃ h : G, s (h⁻¹ • τ t) ≠ 0 := by
    intro t ht
    obtain ⟨sym_implies, hp⟩ := hτ.2.2 t ht
    obtain ⟨z, hz, hs⟩ := hD.alive (frame_point_map t) (π (τ t)) ⟨sym_implies, hp⟩
    obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z sym_implies hz
    exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩
  obtain ⟨-, hsum, h_sieve_weight, -⟩ := hC G O _ hf hypothesis_2
  have heq : ∀ t ∈ O, per_vertex_budget (G := G) π s (τ t) = normalized_squared_norm (fun (h : G) t => s (h⁻¹ • τ t)) t := fun t ht =>
    funext fun h => by simp only [per_vertex_budget, normalized_squared_norm, h_sum_bound_8 t ht]
  exact ⟨h_sieve_weight, fun t ht => ⟨heq t ht, heq t ht ▸ hsum t ht⟩⟩

private lemma weight_sums_to_one {C : structure_with_polynomial_data X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : one_dim_setup G C π c s L) (hL : order_one_dim_cover_property) (hC : order_condition_full) {z : Z} (hz : π z ∈ C.Ω) :
    HasSum (per_vertex_budget (G := G) π s z) 1 := by
  obtain ⟨-, -, -, obtained_result, -⟩ := hL X Z G C π hD.lift_to_QD hD.principal
  obtain ⟨O, τ, hτ, hO, h_nonvanish⟩ := obtained_result z hz
  have := ((smooth_weight_and_summability hD hL hC hτ).2 _ hO).2
  rwa [h_nonvanish] at this

private lemma weight_galois_equivariance {C : structure_with_polynomial_data X 1} {π : Z → X} (hP : covering_group_action G π C.Ω) (s : Z → ℂ) (z : Z) (g h : G) :
    per_vertex_budget π s (g • z) (g * h) = per_vertex_budget π s z h := by
  simp only [per_vertex_budget, hP.inv, mul_inv_rev, mul_smul, inv_smul_smul]

private lemma orbit_covering_existence {C : structure_with_polynomial_data X 1} {π : Z → X} (hP : covering_group_action G π C.Ω) {O : Set ℂ}
    {τ : Fin C.max_fiber_cardinality → ℂ → Z} (hτ : ∀ k, local_section_condition (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.fiber_of_p (frame_point_map t))) {z : Z} (hz : π z ∈ C.Ω)
    (ht : C.p (π z) 0 ∈ O) : ∃ (g : G) (k : Fin C.max_fiber_cardinality), g • τ k (C.p (π z) 0) = z := by
  obtain ⟨k, -, hk⟩ := (hbij _ ht).surjOn ⟨hz, (shift_zero_returns_original_sequence _).symm⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ k (C.p (π z) 0)) z ((hτ k).2.2 _ ht).1 hk.symm
  exact ⟨g, k, hg⟩

private lemma shift_base_is_origin {C : structure_with_polynomial_data X 1} {π : Z → X} (hP : covering_group_action G π C.Ω) {O : Set ℂ}
    {τ : Fin C.max_fiber_cardinality → ℂ → Z} (hτ : ∀ k, local_section_condition (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.fiber_of_p (frame_point_map t))) (t₀ : T) {z : Z}
    (ht : C.p (π z) 0 ∈ O) {g : G} {k : Fin C.max_fiber_cardinality} (hg : g • τ k (C.p (π z) 0) = z) :
    pair_def G C π τ t₀ z = g • t₀ := by
  have hex : ∃ q : G × Fin C.max_fiber_cardinality, q.1 • τ q.2 (C.p (π z) 0) = z := ⟨(g, k), hg⟩
  unfold pair_def
  split_ifs with hex'
  swap
  · exact absurd hex hex'
  have hq := Classical.choose_spec hex'
  generalize Classical.choose hex' = q at hq ⊢
  obtain ⟨g', k'⟩ := q
  simp only at hq ⊢
  have e₁ := hP.inv g' (τ k' (C.p (π z) 0))
  have e₂ := hP.inv g (τ k (C.p (π z) 0))
  rw [hq] at e₁
  rw [hg] at e₂
  have hk : k' = k := (hbij _ ht).injOn (mem_univ _) (mem_univ _) (e₁.symm.trans e₂)
  subst hk
  have sym_implies := ((hτ k').2.2 _ ht).1
  obtain ⟨g₀, -, huniq⟩ := hP.trans (τ k' (C.p (π z) 0)) z sym_implies e₂
  rw [huniq g' hq, huniq g hg]

theorem main_order_proposition_holds : order_prop_10_order_weight_and_properties_3 := by
  intro _ hL hC h_main_2 X Z G T _ _ _ _ _ C π c s L t₀ hD
  obtain ⟨-, hfin, hframe, -, h_extra_44⟩ := hL X Z G C π hD.lift_to_QD hD.principal
  have hopen : IsOpen (discriminant_zero_set C)ᶜ := hfin.isClosed.isOpen_compl
  choose ε hε hball using fun i : {t // t ∉ discriminant_zero_set C} => Metric.isOpen_iff.1 hopen i.1 i.2
  choose τ hτ hbij using fun i : {t // t ∉ discriminant_zero_set C} =>
    hframe _ Metric.isOpen_ball (convex_ball i.1 (ε i)) (hball i)
  obtain ⟨χ, hχ⟩ := h_main_2 _ (fun i => Metric.ball i.1 (ε i)) fun _ => Metric.isOpen_ball
  have bounded_integral_power_and_root : ∀ x ∈ C.Ω, C.p x 0 ∉ discriminant_zero_set C := fun x hx h => by
    change MvPolynomial.eval (frame_point_map (C.p x 0)) C.Δ = 0 at h
    rw [shift_zero_returns_original_sequence] at h
    exact hD.lift_to_QD.2.1 x hx h
  have hloc : ∀ t ∉ discriminant_zero_set C, ∃ A : Finset {t // t ∉ discriminant_zero_set C}, (∀ i ∈ A, t ∈ Metric.ball i.1 (ε i)) ∧
      (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0 := fun t ht => by
    obtain ⟨hcd, A, hA, aeval_height_bound_height_valuation_bounds⟩ := hχ t (mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε _)⟩)
    exact ⟨A, hA, hcd, aeval_height_bound_height_valuation_bounds⟩
  refine ⟨fun z b => ∑' i, χ i (C.p (π z) 0) * relation_subgroup c t₀ b (pair_def G C π (τ i) t₀ z) (per_vertex_budget (G := G) π s z), ?_, ?_, ?_⟩
  · intro g z b hz
    have hπ : π (g • z) = π z := hD.principal.inv g z
    simp only [hπ]
    refine tsum_congr fun i => ?_
    obtain ⟨A, hA, -, aeval_height_bound_height_valuation_bounds⟩ := hloc _ (bounded_integral_power_and_root _ hz)
    by_cases hi : i ∈ A
    · congr 1
      have ht := hA i hi
      obtain ⟨g₁, k, hg₁⟩ := orbit_covering_existence hD.principal (hτ i) (hbij i) hz ht
      have hb₁ := shift_base_is_origin hD.principal (hτ i) (hbij i) t₀ ht hg₁
      have hb₂ : pair_def G C π (τ i) t₀ (g • z) = (g * g₁) • t₀ :=
        shift_base_is_origin hD.principal (hτ i) (hbij i) t₀ (by rwa [hπ]) (by rw [hπ, mul_smul, hg₁])
      rw [hb₁, hb₂]
      unfold relation_subgroup
      rw [← (Equiv.mulLeft g).tsum_eq]
      refine tsum_congr fun h => ?_
      simp only [Equiv.coe_mulLeft, weight_galois_equivariance hD.principal, mul_smul, hD.int_matrix_to_rat_smul]
    · rw [aeval_height_bound_height_valuation_bounds.self_of_nhds.2 i hi, zero_mul, zero_mul]
  · intro z b b' hz
    obtain ⟨A, -, -, aeval_height_bound_height_valuation_bounds⟩ := hloc _ (bounded_integral_power_and_root _ hz)
    have h1 := aeval_height_bound_height_valuation_bounds.self_of_nhds
    have hs := weight_sums_to_one hD hL hC hz
    have hs0 := inverse_power_nonneg (G := G) π s z
    rw [tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul],
      tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul], ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => by rw [← mul_sub, averaged_cost_difference_formula hD.w_bounded_cocycle _ _ _ _ hs hs0],
      ← Finset.sum_mul, h1.1, one_mul]
    rfl
  · intro O τ' b hτ'
    have hO := hτ'.1
    refine fun t₁ ht₁ => ContDiffAt.contDiffWithinAt ?_
    have smooth_weight_summability := smooth_weight_and_summability hD hL hC hτ'
    obtain ⟨h_open_preimage, hp₁⟩ := hτ'.2.2 t₁ ht₁
    have hypothesis_name : ∀ t ∈ O, C.p (π (τ' t)) 0 = t := fun t ht => congrFun (hτ'.2.2 t ht).2 0
    have hr : t₁ ∉ discriminant_zero_set C := by
      have := bounded_integral_power_and_root _ h_open_preimage
      rwa [hypothesis_name t₁ ht₁] at this
    obtain ⟨A, hA, hcd, aeval_height_bound_height_valuation_bounds⟩ := hloc t₁ hr
    have log_height_bound : ∀ i ∈ A, ContDiffAt ℝ 2
        (fun t => relation_subgroup c t₀ b (pair_def G C π (τ i) t₀ (τ' t)) (per_vertex_budget (G := G) π s (τ' t))) t₁ := by
      intro i hi
      have hti := hA i hi
      obtain ⟨k, -, hk⟩ := (hbij i t₁ hti).surjOn ⟨h_open_preimage, hp₁⟩
      obtain ⟨-, -, h_step, -⟩ := h_extra_44 _ _ (hτ i k)
      obtain ⟨g, hg⟩ := h_step O τ' t₁ hτ' hti ht₁ hk.symm
      have hκ : ∀ h : G, |c (h • t₀) b - c (h • t₀) (g • t₀)| ≤ 1 / 2 + |c b (g • t₀)| :=
        fun h => cost_triangle_inequality hD.w_bounded_cocycle _ _ _
      refine ((smooth_weight_summability.1 _ _ hκ).contDiffAt (hO.mem_nhds ht₁)).congr_of_eventuallyEq ?_
      filter_upwards [hg, hO.mem_nhds ht₁, Metric.isOpen_ball.mem_nhds hti] with w hw h_w_bound hwi
      have hc := hypothesis_name w h_w_bound
      rw [shift_base_is_origin hD.principal (hτ i) (hbij i) t₀ (by rw [hc]; exact hwi) (by rw [hc, hw]),
        (smooth_weight_summability.2 w h_w_bound).1]
      rfl
    have eval_diophantine_fn : (fun t => ∑' i, χ i (C.p (π (τ' t)) 0) *
        relation_subgroup c t₀ b (pair_def G C π (τ i) t₀ (τ' t)) (per_vertex_budget (G := G) π s (τ' t))) =ᶠ[𝓝 t₁]
        fun t => ∑ i ∈ A, χ i t * relation_subgroup c t₀ b (pair_def G C π (τ i) t₀ (τ' t)) (per_vertex_budget (G := G) π s (τ' t)) := by
      filter_upwards [aeval_height_bound_height_valuation_bounds, hO.mem_nhds ht₁] with w hw h_w_bound
      rw [hypothesis_name w h_w_bound]
      exact tsum_eq_sum fun i hi => by rw [hw.2 i hi, zero_mul]
    exact (ContDiffAt.sum fun i hi => (hcd i).mul (log_height_bound i hi)).congr_of_eventuallyEq eval_diophantine_fn

end bounded_height_framework.height_bound_conjectures_2.Order
