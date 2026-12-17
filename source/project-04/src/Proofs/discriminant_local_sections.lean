import Proofs.analytic_function_algebra

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

section section_main
variable {X ι : Type*} [Fintype ι] {τ : ι → X} {F : Set X}

theorem finsum_bijection_reindex_add {M : Type*} [AddCommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∑ᶠ x ∈ F, g x = ∑ i, g (τ i) := by
  rw [← finsum_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem finprod_bijection_reindex_mul {M : Type*} [CommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∏ᶠ x ∈ F, g x = ∏ i, g (τ i) := by
  rw [← finprod_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finprod_mem_univ,
    finprod_eq_prod_of_fintype]

theorem tsum_bijection_reindex_ennreal (h : BijOn τ univ F) (g : X → ℝ≥0∞) : ∑' x : F, g x = ∑ i, g (τ i) := by
  rw [← h.image_eq, tsum_image g h.injOn, tsum_univ (fun i => g (τ i)), tsum_fintype]

end section_main

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem fiber_empty_when_discriminant_vanishes (hU : U.valid_branch_chart) {ξ : complex_vector_main_multivariable_approximation n} (h : MvPolynomial.eval ξ U.Δ = 0) : U.fiber_of_p ξ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 ?_
  rw [show U.p x = ξ from hx.2, h]

theorem local_bijection_near_nonzero_discriminant (sh : covering_basic_properties) (hU : U.valid_branch_chart) {ξ : complex_vector_main_multivariable_approximation n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : Fin U.max_fiber_cardinality → complex_vector_main_multivariable_approximation n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.local_section (ball ξ r) (σ i)) ∧ ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.fiber_of_p ζ) := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (mv_polynomial_nonzero_set_open U.Δ) ξ hξ
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 (ball ξ r) isOpen_ball (convex_ball ξ r) hs
  exact ⟨r, hr, σ, hs, h1, h2⟩

theorem section_extension_over_convex_open_set (sh : covering_basic_properties) (hU : U.valid_branch_chart) {O : Set (complex_vector_main_multivariable_approximation n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.local_section O σ ∧ σ (U.p x) = x := by
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 O hO hc hΔ
  obtain ⟨i, -, hi⟩ := (h2 _ hp).surjOn (show x ∈ U.fiber_of_p (U.p x) from ⟨hx, rfl⟩)
  exact ⟨σ i, h1 i, hi⟩

theorem local_section_through_point (sh : covering_basic_properties) (hU : U.valid_branch_chart) {x : X} (hx : x ∈ U.Ω) :
    ∃ r > (0 : ℝ), ∃ σ, U.local_section (ball (U.p x) r) σ ∧ σ (U.p x) = x := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (mv_polynomial_nonzero_set_open U.Δ) _ (hU.2.1 x hx)
  exact ⟨r, hr, section_extension_over_convex_open_set sh hU isOpen_ball (convex_ball _ r) hs hx (mem_ball_self hr)⟩

theorem sections_agree_eventually (sh : covering_basic_properties) (hU : U.valid_branch_chart) {O O' : Set (complex_vector_main_multivariable_approximation n)} {σ σ' : complex_vector_main_multivariable_approximation n → X}
    (h : U.local_section O σ) (h' : U.local_section O' σ') {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) (neg_varpi_le_xi : ξ ∈ O') (e : σ ξ = σ' ξ) :
    σ =ᶠ[𝓝 ξ] σ' := by
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  rw [e] at h1
  filter_upwards [(analytic_on_tendsto h' neg_varpi_le_xi).eventually h1, h'.1.mem_nhds neg_varpi_le_xi] with ζ h2 h3
  rwa [(h'.2.2 ζ h3).2] at h2

theorem sections_agree_on_preconnected_set (sh : covering_basic_properties) (hU : U.valid_branch_chart) {O : Set (complex_vector_main_multivariable_approximation n)} {σ σ' : complex_vector_main_multivariable_approximation n → X} (h : U.local_section O σ)
    (h' : U.local_section O σ') (hO : IsPreconnected O) {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) (e : σ ξ = σ' ξ) : EqOn σ σ' O := by
  have key : O ⊆ {ζ | σ =ᶠ[𝓝 ζ] σ'} := by
    refine hO.subset_left_of_subset_union (v := {ζ | ∀ᶠ η in 𝓝 ζ, σ η ≠ σ' η})
      isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds ?_ ?_
      ⟨ξ, hξ, sections_agree_eventually sh hU h h' hξ hξ e⟩
    · exact Set.disjoint_left.2 fun ζ h1 h2 => h2.self_of_nhds (Filter.EventuallyEq.eq_of_nhds h1)
    · intro ζ hζ
      by_cases hc : σ ζ = σ' ζ
      · exact Or.inl (sections_agree_eventually sh hU h h' hζ hζ hc)
      · right
        have hΔ : MvPolynomial.eval ζ U.Δ ≠ 0 := by
          have := hU.2.1 _ (h.2.2 ζ hζ).1
          rwa [(h.2.2 ζ hζ).2] at this
        obtain ⟨r, hr, τ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant sh hU hΔ
        have hm := mem_ball_self (x := ζ) hr
        obtain ⟨i, -, hi⟩ := (h2 ζ hm).surjOn (show σ ζ ∈ U.fiber_of_p ζ from h.2.2 ζ hζ)
        obtain ⟨j, -, hj⟩ := (h2 ζ hm).surjOn (show σ' ζ ∈ U.fiber_of_p ζ from h'.2.2 ζ hζ)
        have hij : i ≠ j := fun hij => hc (by rw [← hi, ← hj, hij])
        filter_upwards [sections_agree_eventually sh hU (h1 i) h hm hζ hi, sections_agree_eventually sh hU (h1 j) h' hm hζ hj,
          ball_mem_nhds ζ hr] with η e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_with_lifting_main_implication_chains
        exact hij ((h2 η eval_rename_sum_inr_eq_aeval_map).injOn (mem_univ i) (mem_univ j) (e1.trans (bounded_rational_projection_with_lifting_main_implication_chains.trans e2.symm)))
  exact fun ζ hζ => Filter.EventuallyEq.eq_of_nhds (key hζ)

theorem section_maps_nhdp_to_nhdp (sh : covering_basic_properties) (hU : U.valid_branch_chart) {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (h : U.local_section O σ)
    {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) : map σ (𝓝 ξ) = 𝓝[U.Ω] (σ ξ) := by
  refine le_antisymm (analytic_on_tendsto h hξ) ?_
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  have h2 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    have := (sh n X U hU).1 _ (h.2.2 ξ hξ).1
    rwa [ContinuousWithinAt, (h.2.2 ξ hξ).2] at this
  intro s hs
  filter_upwards [h1, h2 hs] with x e1 e2
  rwa [mem_preimage, mem_preimage, e1] at e2

theorem fiberwise_sum_continuous (sh : covering_basic_properties) (hU : U.valid_branch_chart) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun ξ => ∑ᶠ x ∈ U.fiber_of_p ξ, φ x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant sh hU hξ
  have hm := mem_ball_self (x := ξ) hr
  have : ContinuousAt (fun ζ => ∑ i, φ (σ i ζ)) ξ :=
    tendsto_finsetSum _ fun i _ => (hφ _ ((h1 i).2.2 ξ hm).1).tendsto.comp (analytic_on_tendsto (h1 i) hm)
  refine (this.congr ?_).continuousWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using (finsum_bijection_reindex_add (h2 ζ hζ) φ).symm

theorem fiberwise_product_differentiable (sh : covering_basic_properties) (hU : U.valid_branch_chart) {f : X → ℂ} (hf : U.holomorphic_on_chart f) :
    DifferentiableOn ℂ (fun ξ => ∏ᶠ x ∈ U.fiber_of_p ξ, f x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant sh hU hξ
  have : DifferentiableAt ℂ (fun ζ => ∏ i, f (σ i ζ)) ξ :=
    (HasFDerivAt.finsetProd fun i _ =>
      ((hf _ _ (h1 i)).differentiableAt (ball_mem_nhds ξ hr)).hasFDerivAt).differentiableAt
  refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using finprod_bijection_reindex_mul (h2 ζ hζ) f

theorem fiberwise_product_is_polynomial (sh : covering_basic_properties) (li : Liouville) (hU : U.valid_branch_chart) {f : X → ℂ} (hf : U.holomorphic_on_chart f)
    {m : ℕ} {C : ℝ} (h : ∀ x ∈ U.Ω, ‖f x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ m) : ∃ Q : MvPolynomial (Fin n) ℂ,
      ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∏ᶠ x ∈ U.fiber_of_p ξ, f x = MvPolynomial.eval ξ Q := by
  obtain ⟨Q, -, hQ⟩ := li n (2 * m * U.max_fiber_cardinality) U.Δ _ ((C ^ 2) ^ U.max_fiber_cardinality) hU.1 (fiberwise_product_differentiable sh hU hf) (by
    intro ξ hξ
    obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant sh hU hξ
    have hm := mem_ball_self (x := ξ) hr
    rw [finprod_bijection_reindex_mul (h2 ξ hm) f, norm_prod, ← Finset.prod_pow, pow_mul, ← mul_pow]
    calc ∏ i, ‖f (σ i ξ)‖ ^ 2 ≤ ∏ _i : Fin U.max_fiber_cardinality, C ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (2 * m) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          have h3 := h _ ((h1 i).2.2 ξ hm).1
          rw [((h1 i).2.2 ξ hm).2] at h3
          rw [mul_comm 2 m, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := by simp)
  exact ⟨Q, hQ⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
