import Proofs.order_weight_cocycle_props

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma analytic_on_mul {U : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : U.holomorphic_on_chart f) (hg : U.holomorphic_on_chart g) : U.holomorphic_on_chart (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma analytic_on_congr {U : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : U.holomorphic_on_chart f) (h : EqOn f g U.Ω) : U.holomorphic_on_chart g :=
  fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

private lemma nonvanishing_point_for_polynomial (f_is_additive : entropy_admissibility) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {g : X → ℂ}
    (hg : U.holomorphic_on_chart g) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) (g_nonzero_at_x : g x₀ ≠ 0) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    ∃ x ∈ U.Ω, g x ≠ 0 ∧ MvPolynomial.eval (U.p x) Q ≠ 0 := by
  obtain ⟨O, σ, hσ, h_x_ne_zero, h_val_ge_one, hdiff⟩ := ((f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU).2.2.2.2.1 g).1 hg x₀ hx₀
  have hW : IsOpen (O ∩ (g ∘ σ) ⁻¹' {0}ᶜ) := hdiff.continuousOn.isOpen_inter_preimage hσ.1 isOpen_compl_singleton
  obtain ⟨r, hr, h_right_ne_zero⟩ := Metric.isOpen_iff.1 hW (U.p x₀) ⟨h_x_ne_zero, by simpa [h_val_ge_one] using g_nonzero_at_x⟩
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  apply hQ
  refine MvPolynomial.funext_set (fun i => ball (U.p x₀ i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr)) fun ξ hξ => ?_
  rw [← ball_pi _ hr] at hξ
  obtain ⟨h_ball_exists, h_witness_71⟩ := h_right_ne_zero hξ
  have h_is_pull_family_8 := hσ.2.2 ξ h_ball_exists
  simpa [h_is_pull_family_8.2] using kernel_nonzero (σ ξ) h_is_pull_family_8.1 h_witness_71

private lemma covering_map_sum_bound_extension {X' : Type} [TopologicalSpace X'] {Ω S : Set X} {π : X' → X}
    (hπ : IsCoveringMapOn π Ω) {F : X' → ℝ} {G : X → ℝ} (hF : ContinuousOn F (π ⁻¹' Ω)) (hG : ContinuousOn G Ω)
    (hS : S ⊆ Ω) (hd : Ω ⊆ closure S)
    (h : ∀ x ∈ S, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x) :
    ∀ x ∈ Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x := by
  classical
  intro x hx A hA
  obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hπ x hx
  let T : X → X' → X' := fun y z =>
    if hy : y ∈ W then if hz : π z ∈ W then (H.symm (⟨y, hy⟩, (H ⟨z, hz⟩).2)).1 else z else z
  have h_c_in_pi_a : ∀ y ∈ W, ∀ z, π z ∈ W → π (T y z) = y := by
    intro y hy z hz
    simp only [T, hy, hz, ↓reduceDIte]
    rw [← hH]
    simp
  have eval_nonzero_5 : ∀ z, π z ∈ W → T (π z) z = z := by
    intro z hz
    simp only [T, hz, ↓reduceDIte]
    have : (⟨π z, hz⟩ : W) = (H ⟨z, hz⟩).1 := Subtype.ext (hH ⟨z, hz⟩).symm
    rw [this]
    simp
  have injective_t : ∀ y ∈ W, ∀ z z', π z = x → π z' = x → T y z = T y z' → z = z' := by
    intro y hy z z' hz hz' he
    have h_witness_95 : π z ∈ W := hz ▸ hxW
    have h_pi_mem : π z' ∈ W := hz' ▸ hxW
    simp only [T, hy, h_witness_95, h_pi_mem, ↓reduceDIte] at he
    have h2 : (H ⟨z, h_witness_95⟩).2 = (H ⟨z', h_pi_mem⟩).2 := by
      have := congrArg (fun w => (H w).2) (Subtype.ext he :
        (H.symm (⟨y, hy⟩, (H ⟨z, h_witness_95⟩).2) : π ⁻¹' W) = H.symm (⟨y, hy⟩, (H ⟨z', h_pi_mem⟩).2))
      simpa using this
    have h1 : (H ⟨z, h_witness_95⟩).1 = (H ⟨z', h_pi_mem⟩).1 := Subtype.ext (by rw [hH, hH]; simp [hz, hz'])
    exact congrArg Subtype.val (H.injective (Prod.ext h1 h2))
  have continuous_on_t : ∀ z, π z ∈ W → ContinuousOn (fun y => T y z) W := by
    intro z hz
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun y => T y z) = fun y : W => (H.symm (y, (H ⟨z, hz⟩).2)).1 := by
      funext y
      simp [T, hz]
    rw [this]
    fun_prop
  have hψ : ContinuousOn (fun y => ∑ z ∈ A, F (T y z)) (W ∩ Ω) := by
    refine continuousOn_finsetSum A fun z hz => ?_
    have h_witness_95 : π z ∈ W := (hA z hz) ▸ hxW
    refine hF.comp ((continuous_on_t z h_witness_95).mono inter_subset_left) fun y hy => ?_
    show π (T y z) ∈ Ω
    rw [h_c_in_pi_a y hy.1 z h_witness_95]
    exact hy.2
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : x ∈ closure (W ∩ S) := hW.inter_closure ⟨hxW, hd hx⟩
  have key := ContinuousWithinAt.closure_le (f := fun y => ∑ z ∈ A, F (T y z)) (g := G) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    ((hψ x ⟨hxW, hx⟩).mono fun y hy => ⟨hy.1, hS hy.2⟩) ((hG x hx).mono fun y hy => hS hy.2) (by
      intro y hy
      rw [← Finset.sum_image (f := F) (g := fun z => T y z)
        fun z hz z' hz' he => injective_t y hy.1 z z' (hA z hz) (hA z' hz') he]
      refine h y hy.2 _ fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact h_c_in_pi_a y hy.1 z ((hA z hz) ▸ hxW))
  have hfix : ∀ z ∈ A, T x z = z := fun z hz => by
    have := eval_nonzero_5 z ((hA z hz) ▸ hxW)
    rwa [hA z hz] at this
  calc ∑ z ∈ A, F z = ∑ z ∈ A, F (T x z) := Finset.sum_congr rfl fun z hz => by rw [hfix z hz]
    _ ≤ G x := key

private lemma cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_sq_le_quadratic_form_cone_bound_implication_chain (ξ : complex_vector_main_multivariable_approximation n) : ‖ξ‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation ξ := by
  have h : ‖ξ‖ ≤ √(squared_norm_sum_main_multivariable_approximation ξ) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [← abs_norm]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))
  calc ‖ξ‖ ^ 2 ≤ √(squared_norm_sum_main_multivariable_approximation ξ) ^ 2 := by gcongr
    _ = squared_norm_sum_main_multivariable_approximation ξ := Real.sq_sqrt (cone_squared_norm_nonnegativity ξ)

private lemma max_ratio_weight_bound (ξ poly_family : complex_vector_main_multivariable_approximation n) {r : ℝ} (hr : 0 < r) :
    max 1 (‖ξ - poly_family‖ / r) ^ (2 * 1) ≤ (1 + 2 * (1 + squared_norm_sum_main_multivariable_approximation poly_family) / r ^ 2) * (1 + squared_norm_sum_main_multivariable_approximation ξ) := by
  have h1 := norm_sq_le_quadratic_form_cone_bound_implication_chain ξ
  have h2 := norm_sq_le_quadratic_form_cone_bound_implication_chain poly_family
  have hn := cone_squared_norm_nonnegativity ξ
  have hn₀ := cone_squared_norm_nonnegativity poly_family
  have ht : ‖ξ - poly_family‖ ^ 2 ≤ 2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * squared_norm_sum_main_multivariable_approximation poly_family := by
    have := norm_sub_le ξ poly_family
    nlinarith [mul_self_le_mul_self (norm_nonneg _) this, sq_nonneg (‖ξ‖ - ‖poly_family‖)]
  have hm : max 1 (‖ξ - poly_family‖ / r) ^ (2 * 1) ≤ 1 + ‖ξ - poly_family‖ ^ 2 / r ^ 2 := by
    rcases le_total 1 (‖ξ - poly_family‖ / r) with h | h
    · rw [max_eq_right h, show 2 * 1 = 2 from rfl, div_pow]
      linarith
    · rw [max_eq_left h]
      norm_num
      positivity
  have h3 : 2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * squared_norm_sum_main_multivariable_approximation poly_family ≤ 2 * (1 + squared_norm_sum_main_multivariable_approximation poly_family) * (1 + squared_norm_sum_main_multivariable_approximation ξ) := by nlinarith
  have h4 : (2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * squared_norm_sum_main_multivariable_approximation poly_family) / r ^ 2 ≤ 2 * (1 + squared_norm_sum_main_multivariable_approximation poly_family) * (1 + squared_norm_sum_main_multivariable_approximation ξ) / r ^ 2 := by gcongr
  have h5 : ‖ξ - poly_family‖ ^ 2 / r ^ 2 ≤ (2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * squared_norm_sum_main_multivariable_approximation poly_family) / r ^ 2 := by gcongr
  calc _ ≤ 1 + ‖ξ - poly_family‖ ^ 2 / r ^ 2 := hm
    _ ≤ 1 + 2 * (1 + squared_norm_sum_main_multivariable_approximation poly_family) * (1 + squared_norm_sum_main_multivariable_approximation ξ) / r ^ 2 := by linarith
    _ ≤ _ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith

private lemma pull_finite_under_covering {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {e : ℕ} (hπ : U.degree_d_covering π e) (ξ : complex_vector_main_multivariable_approximation n) : ((U.pull π).fiber_of_p ξ).Finite :=
  (hU.2.2.2 ξ).preimage' fun y hy => Set.finite_of_encard_eq_coe (hπ.2 y hy.1)

private lemma fiberwise_sum_bound_main (f_is_additive : entropy_admissibility) {U V : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) (hV : V.valid_branch_chart)
    (h_cover_12 : V.Ω.Nonempty) (hVU : V.Ω ⊆ U.Ω) {ι : Type} [Fintype ι] {k : ι → X → ℂ} (hk : ∀ i, V.holomorphic_on_chart (k i)) :
    ∃ (K : Set (complex_vector_main_multivariable_approximation n)) (C : ℝ), compact_nonvanishing_set U.Δ K ∧ 0 ≤ C ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
      (e : ℕ) (b : ℝ), U.degree_d_covering π e → V.degree_d_covering π e → 0 ≤ b → ∀ f : X' → ℂ, (V.pull π).holomorphic_on_chart f →
      (∃ c : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * le_sq_bound k (π z) ≤ c * (1 + squared_norm_sum_main_multivariable_approximation (V.p (π z)))) →
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).fiber_of_p ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ V.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        (∑ z ∈ A, ‖f z‖ ^ 2) * le_sq_bound k x ≤ C * b * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := h_cover_12
  set poly_family := V.p x₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball poly_family ε ⊆ {ξ | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) poly_family (hV.2.1 x₀ hx₀)
  set r := ε / 2 with h_r_def
  have hr : 0 < r := by positivity
  have hrε : closedBall poly_family r ⊆ ball poly_family ε := closedBall_subset_ball (by rw [h_r_def]; linarith)
  obtain ⟨σ, hσ, hbij⟩ := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X V hV).2.2.1 (ball poly_family ε) isOpen_ball (convex_ball _ _) hball
  have hUp : ContinuousOn U.p U.Ω := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU).1
  have h_continuous_quotient : ∀ i, ContinuousOn (fun ξ => height_bound_conjectures_2.le_sq_bound k (σ i ξ)) (ball poly_family ε) := fun i => by
    simp only [height_bound_conjectures_2.le_sq_bound, squared_norm_sum_main_multivariable_approximation]
    exact continuousOn_finsetSum _ fun j _ => ((hk j _ _ (hσ i)).continuousOn.norm.pow 2)
  choose M hM using fun i => (isCompact_closedBall poly_family r).exists_bound_of_continuousOn ((h_continuous_quotient i).mono hrε)
  set omega_construction := ∑ i, |M i|
  have m_eq_n_mul_two_t : ∀ i, ∀ ξ ∈ closedBall poly_family r, height_bound_conjectures_2.le_sq_bound k (σ i ξ) ≤ omega_construction := fun i ξ hξ =>
    calc _ ≤ ‖height_bound_conjectures_2.le_sq_bound k (σ i ξ)‖ := Real.le_norm_self _
      _ ≤ M i := hM i ξ hξ
      _ ≤ |M i| := le_abs_self _
      _ ≤ omega_construction := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have sum_nonneg_7 : 0 ≤ omega_construction := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmem : ∀ i, ∀ ξ ∈ closedBall poly_family r, σ i ξ ∈ V.Ω := fun i ξ hξ => ((hσ i).2.2 ξ (hrε hξ)).1
  set K := ⋃ i, (fun ξ => U.p (σ i ξ)) '' closedBall poly_family r
  set C₁ := 1 + 2 * (1 + squared_norm_sum_main_multivariable_approximation poly_family) / r ^ 2
  have hC₁ : 0 ≤ C₁ := by have := cone_squared_norm_nonnegativity poly_family; positivity
  refine ⟨K, V.max_fiber_cardinality * omega_construction * C₁, ⟨isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    (hUp.comp ((hσ i).2.1.mono hrε) fun ξ hξ => hVU (hmem i ξ hξ)), ?_⟩, by positivity, ?_⟩
  · intro ξ hξ
    obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hξ
    exact hU.2.1 _ (hVU (hmem i η hη))
  intro X' _ π e b hcU c_in_span hb f hf ⟨c, hc⟩ hK x hx A hA
  have hcov := f_is_additive.cover n X X' V π e hV c_in_span
  let g : ι → X' → ℂ := fun i z => if π z ∈ V.Ω then f z * k i (π z) else 0
  have quotient_height : ∀ z, π z ∈ V.Ω → height_bound_conjectures_2.le_sq_bound g z = ‖f z‖ ^ 2 * height_bound_conjectures_2.le_sq_bound k (π z) := by
    intro z hz
    simp only [height_bound_conjectures_2.le_sq_bound, squared_norm_sum_main_multivariable_approximation, g, hz, ite_true, norm_mul, mul_pow, Finset.mul_sum]
  have h_quotient_nonneg : ∀ z, 0 ≤ height_bound_conjectures_2.le_sq_bound g z := fun z => cone_squared_norm_nonnegativity _
  have hg : ∀ i, g i ∈ (V.pull π).cauchy_bounded_distance (((1 : ℕ) : ℝ) • (V.pull π).α) := by
    intro i
    refine ⟨analytic_on_congr (analytic_on_mul hf (hcov.2.2.1 _ (hk i))) fun z hz => ?_, fun z hz => by simp [g, show π z ∉ V.Ω from hz], |c|,
      fun z hz => ?_⟩
    · simp only [g, show π z ∈ V.Ω from hz, ite_true]
      rfl
    · have hz' : π z ∈ V.Ω := hz
      have h1 : ‖g i z‖ ^ 2 ≤ height_bound_conjectures_2.le_sq_bound g z :=
        Finset.single_le_sum (f := fun j => ‖g j z‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
      have exp_nilpotent_intertiner : Real.exp ((((1 : ℕ) : ℝ) • (V.pull π).α) z) = 1 + squared_norm_sum_main_multivariable_approximation (V.p (π z)) := by
        simp only [Nat.cast_one, one_smul, structure_with_polynomial_data.α, structure_with_polynomial_data.pull, Function.comp]
        exact Real.exp_log (by have := cone_squared_norm_nonnegativity (V.p (π z)); positivity)
      rw [exp_nilpotent_intertiner]
      have := cone_squared_norm_nonnegativity (V.p (π z))
      calc ‖g i z‖ ^ 2 ≤ height_bound_conjectures_2.le_sq_bound g z := h1
        _ = ‖f z‖ ^ 2 * height_bound_conjectures_2.le_sq_bound k (π z) := quotient_height z hz'
        _ ≤ c * (1 + squared_norm_sum_main_multivariable_approximation (V.p (π z))) := hc z hz'
        _ ≤ |c| * (1 + squared_norm_sum_main_multivariable_approximation (V.p (π z))) := by gcongr; exact le_abs_self c
  have hB := f_is_additive.bernstein n X' (V.pull π) ι g 1 poly_family r (V.max_fiber_cardinality * omega_construction * b) hcov.1 hg hr (fun ξ hξ => by
    refine ⟨hball (hrε hξ), ?_⟩
    have last_component_3 : (V.pull π).fiber_of_p ξ = ⋃ i, π ⁻¹' {σ i ξ} := by
      ext z
      simp only [structure_with_polynomial_data.fiber_of_p, structure_with_polynomial_data.pull, mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff,
        Function.comp]
      constructor
      · rintro ⟨hz, h_z_comp_eq_x⟩
        obtain ⟨i, -, hi⟩ := (hbij ξ (hrε hξ)).surjOn (show π z ∈ V.fiber_of_p ξ from ⟨hz, h_z_comp_eq_x⟩)
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact (hbij ξ (hrε hξ)).mapsTo (mem_univ i)
    have hfin : ∀ i, (π ⁻¹' {σ i ξ}).Finite := fun i => Set.finite_of_encard_eq_coe (c_in_span.2 _ (hmem i ξ hξ))
    rw [last_component_3, finsum_mem_iUnion (fun i j hij => Disjoint.preimage π (disjoint_singleton.2 fun h =>
      hij ((hbij ξ (hrε hξ)).injOn (mem_univ _) (mem_univ _) h))) hfin, finsum_eq_sum_of_fintype]
    calc ∑ i, ∑ᶠ z ∈ π ⁻¹' {σ i ξ}, height_bound_conjectures_2.le_sq_bound g z ≤ ∑ _i : Fin V.max_fiber_cardinality, omega_construction * b := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hy := hmem i ξ hξ
          have hF := pull_finite_under_covering hU hcU (U.p (σ i ξ))
          have mem_range_fn := hK (U.p (σ i ξ)) (mem_iUnion.2 ⟨i, mem_image_of_mem _ hξ⟩)
          rw [finsum_mem_eq_finite_toFinset_sum _ hF] at mem_range_fn
          rw [finsum_mem_eq_finite_toFinset_sum _ (hfin i)]
          have hsum : ∑ z ∈ (hfin i).toFinset, height_bound_conjectures_2.le_sq_bound g z =
              (∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2) * height_bound_conjectures_2.le_sq_bound k (σ i ξ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            rw [quotient_height z (hz' ▸ hy), hz']
          have hle : ∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2 ≤ b := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity) mem_range_fn
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            exact hF.mem_toFinset.2 ⟨show π z ∈ U.Ω from hz' ▸ hVU hy, by show U.p (π z) = U.p (σ i ξ); rw [hz']⟩
          rw [hsum, mul_comm omega_construction b]
          exact mul_le_mul hle (m_eq_n_mul_two_t i ξ hξ) (cone_squared_norm_nonnegativity _) hb
      _ = V.max_fiber_cardinality * omega_construction * b := by simp [Finset.sum_const, mul_assoc])
  have finite_dim_alg_closure := pull_finite_under_covering hV c_in_span (V.p x)
  have hx' := hB (V.p x)
  rw [finsum_mem_eq_finite_toFinset_sum _ finite_dim_alg_closure] at hx'
  have hA' : ∑ z ∈ A, height_bound_conjectures_2.le_sq_bound g z ≤ ∑ z ∈ finite_dim_alg_closure.toFinset, height_bound_conjectures_2.le_sq_bound g z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => finite_dim_alg_closure.mem_toFinset.2
      ⟨show π z ∈ V.Ω from (hA z hz).symm ▸ hx, by simp [structure_with_polynomial_data.pull, Function.comp, hA z hz]⟩)
      fun z _ _ => h_quotient_nonneg z
  have h_a_2 : ∑ z ∈ A, height_bound_conjectures_2.le_sq_bound g z = (∑ z ∈ A, ‖f z‖ ^ 2) * height_bound_conjectures_2.le_sq_bound k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [quotient_height z ((hA z hz).symm ▸ hx), hA z hz]
  have hMb : 0 ≤ (V.max_fiber_cardinality : ℝ) * omega_construction * b := by positivity
  calc (∑ z ∈ A, ‖f z‖ ^ 2) * height_bound_conjectures_2.le_sq_bound k x = ∑ z ∈ A, height_bound_conjectures_2.le_sq_bound g z := h_a_2.symm
    _ ≤ V.max_fiber_cardinality * omega_construction * b * max 1 (‖V.p x - poly_family‖ / r) ^ (2 * 1) := hA'.trans hx'
    _ ≤ V.max_fiber_cardinality * omega_construction * b * (C₁ * (1 + squared_norm_sum_main_multivariable_approximation (V.p x))) := by gcongr; exact max_ratio_weight_bound _ _ hr
    _ = V.max_fiber_cardinality * omega_construction * C₁ * b * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) := by ring

private def extend_by_option_default_one (ξ : complex_vector_main_multivariable_approximation n) (l : Option (Fin n)) : ℂ := l.elim 1 ξ

private lemma weight_of_extend_by_option (ξ : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation (extend_by_option_default_one ξ) = 1 + squared_norm_sum_main_multivariable_approximation ξ := by
  simp [squared_norm_sum_main_multivariable_approximation, extend_by_option_default_one, Fintype.sum_option]

private lemma weight_of_product_function {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    squared_norm_sum_main_multivariable_approximation (fun q : ι × κ => u q.1 * v q.2) = squared_norm_sum_main_multivariable_approximation u * squared_norm_sum_main_multivariable_approximation v := by
  rw [squared_norm_sum_main_multivariable_approximation, squared_norm_sum_main_multivariable_approximation, squared_norm_sum_main_multivariable_approximation, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

private lemma weight_of_scalar_multiple {ι : Type} [Fintype ι] (u : ι → ℂ) (c : ℂ) :
    squared_norm_sum_main_multivariable_approximation (fun i => u i * c) = squared_norm_sum_main_multivariable_approximation u * ‖c‖ ^ 2 := by
  simp [squared_norm_sum_main_multivariable_approximation, mul_pow, Finset.sum_mul]

theorem main_order_prop_two : box_condition_implies_norm_bound_property := by
  intro f_is_additive n X _ U L hU hL
  obtain ⟨B, B', ⟨valuation_module, galois_orbit_finiteness_3, h_complexity_bound, hA⟩, ⟨growth_factor_expr, shift_degree_step_bound, coeff_sum_bounded, hB⟩, rfl⟩ := hL
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have infimum_related_value := f_is_additive.weakly_differentiable_of_norm_bounded n X U hU.1
  have h_lintegral_tsum_2 := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU.1
  obtain ⟨k₀, hk₀⟩ : ∃ k, galois_orbit_finiteness_3 k x₀ ≠ 0 := by
    by_contra! h0
    have := (hA x₀ hx₀).1
    simp [height_bound_conjectures_2.le_sq_bound, squared_norm_sum_main_multivariable_approximation, h0] at this
  have coefficients_realizable_as_mvpolynomials : ∀ l : Option (Fin n), U.polynomial_growth_holomorphic fun x => extend_by_option_default_one (U.p x) l := by
    intro l
    refine infimum_related_value.2.2.1 _ _ (infimum_related_value.1 (l.elim 1 MvPolynomial.X)) fun x _ => ?_
    cases l <;> simp [extend_by_option_default_one]
  set W : Fin valuation_module × Option (Fin n) → X → ℂ := fun q x => galois_orbit_finiteness_3 q.1 x * extend_by_option_default_one (U.p x) q.2 with h_span_2
  have poly_growth_holo : ∀ q, U.polynomial_growth_holomorphic (W q) := fun q => (infimum_related_value.2.1 _ _ (h_complexity_bound q.1) (coefficients_realizable_as_mvpolynomials q.2)).2
  have h_quotient_norm_sq : ∀ x, height_bound_conjectures_2.le_sq_bound W x = height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := fun x => by
    simp only [height_bound_conjectures_2.le_sq_bound, W]
    rw [weight_of_product_function (fun k => galois_orbit_finiteness_3 k x) (extend_by_option_default_one (U.p x)), weight_of_extend_by_option]
  have hind : U.Indep (W ∘ fun i => (k₀, some i)) (W (k₀, none)) := by
    intro Q hQ
    obtain ⟨x, hx, hgx, hQx⟩ := nonvanishing_point_for_polynomial f_is_additive hU.1 (h_complexity_bound k₀).1 hx₀ hk₀ hQ
    refine ⟨x, hx, by simpa [W, extend_by_option_default_one] using hgx, ?_⟩
    convert hQx using 3
    funext i
    simp [W, extend_by_option_default_one, hgx]
  obtain ⟨V, J, h, galois_descent_framework, hV, h_coverage, poly_exists⟩ :=
    f_is_additive.exact_transcendence_degree_integrality n X U (Fin valuation_module × Option (Fin n)) W (k₀, none) (fun i => (k₀, some i)) hU poly_growth_holo hind
  obtain ⟨h_valid_chart, h_cover_12, ⟨h', h_mem_kernel, prime_spec, -⟩, hUV, -⟩ := id hV
  have hVU : V.Ω ⊆ U.Ω := by rw [prime_spec]; exact fun x hx => hx.1
  set k : Fin growth_factor_expr × Option (Fin n) → X → ℂ := fun q x => shift_degree_step_bound q.1 x * extend_by_option_default_one (U.p x) q.2 * (h x)⁻¹ with k_def
  have hk : ∀ q, V.holomorphic_on_chart (k q) := fun q => by
    have w_kernel_membership := f_is_additive.weakly_differentiable_of_norm_bounded n X V h_valid_chart
    have hinv : V.polynomial_growth_holomorphic h⁻¹ := w_kernel_membership.2.2.2.2.1 h (hUV h h_coverage) fun x hx => (poly_exists x hx).1
    exact ((w_kernel_membership.2.1 _ _ (w_kernel_membership.2.1 _ _ (hUV _ (coeff_sum_bounded q.1)) (hUV _ (coefficients_realizable_as_mvpolynomials q.2))).2 hinv).2).1
  have h_continuous_quotient : ∀ x, height_bound_conjectures_2.le_sq_bound k x = height_bound_conjectures_2.le_sq_bound shift_degree_step_bound x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) * (‖h x‖ ^ 2)⁻¹ := fun x => by
    simp only [height_bound_conjectures_2.le_sq_bound, k]
    rw [weight_of_scalar_multiple (fun q : Fin growth_factor_expr × Option (Fin n) => shift_degree_step_bound q.1 x * extend_by_option_default_one (U.p x) q.2) (h x)⁻¹,
      weight_of_product_function (fun j => shift_degree_step_bound j x) (extend_by_option_default_one (U.p x)), weight_of_extend_by_option, norm_inv, inv_pow]
  have exp_nilpotent_intertiner : ∀ x ∈ U.Ω, Real.exp ((B - B') x) = height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 x / height_bound_conjectures_2.le_sq_bound shift_degree_step_bound x := fun x hx => by
    rw [Pi.sub_apply, (hA x hx).2, (hB x hx).2, Real.exp_sub, Real.exp_log (hA x hx).1, Real.exp_log (hB x hx).1]
  obtain ⟨K, C, hK, valuation_compat_4, hbound⟩ := fiberwise_sum_bound_main f_is_additive hU.1 h_valid_chart h_cover_12 hVU hk
  refine ⟨K, C * max galois_descent_framework 0, hK, ?_⟩
  intro X' _ π e b hcov hb f hf log_approx_bound
  obtain ⟨hfhol, -, c, hc⟩ := hf
  have hch := (f_is_additive.change n X U V J hU hV).2.2.2 X' π e hcov
  have hbdd : ∃ c' : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * height_bound_conjectures_2.le_sq_bound k (π z) ≤ c' * (1 + squared_norm_sum_main_multivariable_approximation (V.p (π z))) := by
    refine ⟨max c 0 * galois_descent_framework, fun z hz => ?_⟩
    have h_mem_u := hVU hz
    obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, bound_monotone_exponent, -⟩ := poly_exists (π z) hz
    have h_poly_coeff_nonneg := (hA _ h_mem_u).1
    have hB0 := (hB _ h_mem_u).1
    have hP : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p (π z)) := by linarith [cone_squared_norm_nonnegativity (U.p (π z))]
    have hH : 0 < ‖h (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 height_bound_with_discriminant_height_and_lattice_definitions) 2
    have hf2 : ‖f z‖ ^ 2 ≤ max c 0 * (height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 (π z) / height_bound_conjectures_2.le_sq_bound shift_degree_step_bound (π z)) := by
      have := hc z h_mem_u
      rw [Function.comp_apply, exp_nilpotent_intertiner _ h_mem_u] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [h_continuous_quotient, h_quotient_norm_sq] at *
    calc ‖f z‖ ^ 2 * (height_bound_conjectures_2.le_sq_bound shift_degree_step_bound (π z) * (1 + squared_norm_sum_main_multivariable_approximation (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹)
        ≤ max c 0 * (height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 (π z) / height_bound_conjectures_2.le_sq_bound shift_degree_step_bound (π z)) *
          (height_bound_conjectures_2.le_sq_bound shift_degree_step_bound (π z) * (1 + squared_norm_sum_main_multivariable_approximation (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hf2 (by positivity)
      _ = max c 0 * (height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 (π z) * (1 + squared_norm_sum_main_multivariable_approximation (U.p (π z)))) / ‖h (π z)‖ ^ 2 := by
          field_simp
      _ ≤ max c 0 * (galois_descent_framework * (‖h (π z)‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p (π z))))) / ‖h (π z)‖ ^ 2 := by
          gcongr
      _ = max c 0 * galois_descent_framework * (1 + squared_norm_sum_main_multivariable_approximation (V.p (π z))) := by
          field_simp
  have hV' := hbound X' π e b hcov hch.1 hb f (hch.2.1 f hfhol) hbdd log_approx_bound
  have pullback_pos_def_instance := (f_is_additive.cover n X X' U π e hU.1 hcov).1
  have h_poly_growth : ∀ {r : ℕ} (Y : Fin r → X → ℂ), (∀ i, U.polynomial_growth_holomorphic (Y i)) →
      ContinuousOn (height_bound_conjectures_2.le_sq_bound Y) U.Ω := fun Y hY => by
    have : ContinuousOn (fun x => ∑ i, ‖Y i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((h_lintegral_tsum_2.2.2.2.2.2.1 (Y i) (hY i).1).norm).pow 2
    exact this
  have h_continuous_11 : ContinuousOn (B - B') U.Ω :=
    (((h_poly_growth galois_orbit_finiteness_3 h_complexity_bound).log fun x hx => (hA x hx).1.ne').sub ((h_poly_growth shift_degree_step_bound coeff_sum_bounded).log fun x hx => (hB x hx).1.ne')).congr
      fun x hx => by simp [(hA x hx).2, (hB x hx).2]
  obtain ⟨y, hy⟩ := h_cover_12
  have hy' : y ∈ {x ∈ U.Ω | h' x ≠ 0} := prime_spec ▸ hy
  have h_second_component_14 : U.Ω ⊆ closure V.Ω := by
    rw [prime_spec]; exact (h_lintegral_tsum_2.2.2.2.2.2.2.1 hU.2.isPreconnected h' h_mem_kernel.1 ⟨y, hy'.1, hy'.2⟩).1
  refine covering_map_sum_bound_extension hcov.1 (F := fun z => ‖f z‖ ^ 2)
    ((((f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X' (U.pull π) pullback_pos_def_instance).2.2.2.2.2.1 f hfhol).norm).pow 2)
    (continuousOn_const.mul (h_continuous_11.rexp)) hVU h_second_component_14 fun x hx A hA' => ?_
  have hxU := hVU hx
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, -, ideal_restriction_norm_bound⟩ := poly_exists x hx
  have hs := hV' x hx A hA'
  have h_poly_coeff_nonneg := (hA _ hxU).1
  have hB0 := (hB _ hxU).1
  have hP : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by linarith [cone_squared_norm_nonnegativity (U.p x)]
  have hH : 0 < ‖h x‖ ^ 2 := pow_pos (norm_pos_iff.2 height_bound_with_discriminant_height_and_lattice_definitions) 2
  rw [h_continuous_quotient] at hs
  rw [h_quotient_norm_sq] at ideal_restriction_norm_bound
  rw [exp_nilpotent_intertiner x hxU]
  set s := ∑ z ∈ A, ‖f z‖ ^ 2
  have range_bdd_above : 0 ≤ C * b := mul_nonneg valuation_compat_4 hb
  have h1 : s * height_bound_conjectures_2.le_sq_bound shift_degree_step_bound x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ≤ C * b * ((1 + squared_norm_sum_main_multivariable_approximation (V.p x)) * ‖h x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hs hH.le
    field_simp at this
    nlinarith [this]
  have h2 : s * height_bound_conjectures_2.le_sq_bound shift_degree_step_bound x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ≤
      C * max galois_descent_framework 0 * b * (height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) := by
    refine h1.trans ?_
    have : (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) * ‖h x‖ ^ 2 ≤ max galois_descent_framework 0 * (height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) := by
      rw [mul_comm]; exact ideal_restriction_norm_bound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc C * b * ((1 + squared_norm_sum_main_multivariable_approximation (V.p x)) * ‖h x‖ ^ 2) ≤ C * b * (max galois_descent_framework 0 * (height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)))) :=
          mul_le_mul_of_nonneg_left this range_bdd_above
      _ = _ := by ring
  rw [mul_div_assoc', le_div_iff₀ hB0]
  have h3 : s * height_bound_conjectures_2.le_sq_bound shift_degree_step_bound x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ≤
      C * max galois_descent_framework 0 * b * height_bound_conjectures_2.le_sq_bound galois_orbit_finiteness_3 x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := h2.trans_eq (by ring)
  exact le_of_mul_le_mul_right h3 hP

end bounded_height_framework.height_bound_conjectures_2.Order
