import Mathlib
import Proofs.weighted_norm_convergence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.B.analytic_evaluation_convergence

open scoped NNReal ENNReal Topology
open Filter ideal_geometry_conjectures.B

noncomputable section

theorem mv_power_series_coeff_eq_apply {σ : Type} (α : σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.coeff α f = f α := rfl

theorem linear_map_is_analytic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (bound_add_diophantine_approximation_bounds_7 : ∀ x y, L (x + y) = L x + L y) (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℂ) x, L (c • x) = c • L x) (x : E) :
    AnalyticAt ℂ L x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := L, map_add' := bound_add_diophantine_approximation_bounds_7, map_smul' := aeval_scaling_homogeneous_norm_and_integral_dependence } : E →ₗ[ℂ] F)).analyticAt x

theorem integral_tendsto {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E → F)
    (bound_add_diophantine_approximation_bounds_7 : ∀ x y, L (x + y) = L x + L y) (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    Tendsto L (𝓝 0) (𝓝 0) := by
  have h0 : L 0 = 0 := by simpa using aeval_scaling_homogeneous_norm_and_integral_dependence 0 0
  have := (linear_map_is_analytic L bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence 0).continuousAt.tendsto
  rwa [h0] at this

theorem exists_positive_lower_bound_finite_analytic_evaluation_convergence {ι : Type} [Fintype ι] (F : ι → ℝ≥0) (hF : ∀ i, 0 < F i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ i, δ ≤ F i := by
  refine ⟨(1 + ∑ i, (F i)⁻¹)⁻¹, inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos zero_le),
    fun i => ?_⟩
  have h1 : (F i)⁻¹ ≤ 1 + ∑ j, (F j)⁻¹ :=
    le_add_left (Finset.single_le_sum (f := fun j => (F j)⁻¹) (fun j _ => zero_le)
      (Finset.mem_univ i))
  have h2 := inv_anti₀ (inv_pos.mpr (hF i)) h1
  rwa [inv_inv] at h2

theorem uniform_radius_convergence_finite_family (span_membership : span_membership_from_ode) {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]
    (F : ι → MvPowerSeries σ ℂ) (hF : ∀ i, F i ∈ everywhere_convergent σ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ δ' : ℝ≥0, δ' ≤ δ → ∀ i, weighted_norm_sum (fun _ => δ') (F i) < ⊤ := by
  simp only [everywhere_convergent, Set.mem_setOf_eq] at hF
  choose ρ hρ hfin using hF
  obtain ⟨δ, hδ, hle⟩ := exists_positive_lower_bound_finite_analytic_evaluation_convergence (fun p : ι × σ => ρ p.1 p.2) (fun p => hρ p.1 p.2)
  exact ⟨δ, hδ, fun δ' h_delta_prime_bound i => lt_of_le_of_lt
    (span_membership σ _ _ (fun j => h_delta_prime_bound.trans (hle (i, j))) (F i)) (hfin i)⟩

theorem convergence_implies_membership_analytic_evaluation_convergence {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) {f : MvPowerSeries σ ℂ}
    (h : weighted_norm_sum (fun _ => δ) f < ⊤) : f ∈ everywhere_convergent σ := ⟨fun _ => δ, fun _ => hδ, h⟩

theorem evaluation_properties_at_convergent_point (is_hom : evaluation_is_algebra_homomorphism) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ convergent_at_weight ρ) (hg : g ∈ convergent_at_weight ρ) :
    HasSum (fun α => MvPowerSeries.coeff α f • monomial_product_monomial_span_quadratic_relation y α) (ev f y) ∧
      ‖ev f y‖ ≤ (weighted_norm_sum ρ f).toReal ∧ ev (f + g) y = ev f y + ev g y ∧
      ev (f * g) y = ev f y * ev g y ∧ ev (1 : MvPowerSeries σ ℂ) y = 1 ∧
      ∀ c : ℂ, ev (c • f) y = c * ev f y :=
  is_hom σ ℂ (by simp) ρ y hy f hf g hg

theorem add_mem_ball_of_convergent (norm_is_seminorm_3 : norm_is_seminorm) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ convergent_at_weight ρ) (hg : g ∈ convergent_at_weight ρ) : f + g ∈ convergent_at_weight ρ :=
  lt_of_le_of_lt (norm_is_seminorm_3 σ ρ f g 0).1 (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem sub_smul_mem_iff (norm_is_seminorm_3 : norm_is_seminorm) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f : MvPowerSeries σ ℂ}
    (c : ℂ) (hf : f ∈ convergent_at_weight ρ) : c • f ∈ convergent_at_weight ρ := by
  show weighted_norm_sum ρ (c • f) < ⊤
  rw [(norm_is_seminorm_3 σ ρ f f c).2.1]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf

theorem sub_eq_add_neg_smul {σ : Type} (f g : MvPowerSeries σ ℂ) : f - g = f + (-1 : ℂ) • g := by
  rw [neg_one_smul, sub_eq_add_neg]

theorem mem_iff_ev_mem (norm_is_seminorm_3 : norm_is_seminorm) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ convergent_at_weight ρ) (hg : g ∈ convergent_at_weight ρ) : f - g ∈ convergent_at_weight ρ := by
  rw [sub_eq_add_neg_smul]; exact add_mem_ball_of_convergent norm_is_seminorm_3 hf (sub_smul_mem_iff norm_is_seminorm_3 _ hg)

theorem mul_mem_ball_of_convergent (submultiplicative_hyp : norm_is_submultiplicative) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {f g : MvPowerSeries σ ℂ}
    (hf : f ∈ convergent_at_weight ρ) (hg : g ∈ convergent_at_weight ρ) : f * g ∈ convergent_at_weight ρ :=
  lt_of_le_of_lt (submultiplicative_hyp σ ρ f g) (ENNReal.mul_lt_top hf hg)

theorem finsum_mem_ball_of_convergent (norm_is_seminorm_3 : norm_is_seminorm) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) (h : ∀ i ∈ s, F i ∈ convergent_at_weight ρ) : ∑ i ∈ s, F i ∈ convergent_at_weight ρ := by
  refine Finset.sum_induction F (fun g => g ∈ convergent_at_weight ρ) (fun a b ha hb => add_mem_ball_of_convergent norm_is_seminorm_3 ha hb) ?_ h
  show weighted_norm_sum ρ 0 < ⊤
  rw [weighted_norm_zero_power_series_weighted_norm_framework]; exact ENNReal.zero_lt_top

theorem ev_sub_of_convergent (norm_is_seminorm_3 : norm_is_seminorm) (is_hom : evaluation_is_algebra_homomorphism) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {f g : MvPowerSeries σ ℂ} (hf : f ∈ convergent_at_weight ρ) (hg : g ∈ convergent_at_weight ρ) :
    ev (f - g) y = ev f y - ev g y := by
  rw [sub_eq_add_neg_smul, (evaluation_properties_at_convergent_point is_hom hy hf (sub_smul_mem_iff norm_is_seminorm_3 (-1) hg)).2.2.1, (evaluation_properties_at_convergent_point is_hom hy hg hg).2.2.2.2.2 (-1)]
  ring

theorem ev_finsum_of_convergent (norm_is_seminorm_3 : norm_is_seminorm) (is_hom : evaluation_is_algebra_homomorphism) {σ : Type} [Fintype σ] {ρ : σ → ℝ≥0} {y : σ → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, F i ∈ convergent_at_weight ρ) : ev (∑ i ∈ s, F i) y = ∑ i ∈ s, ev (F i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ev eval_general; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (evaluation_properties_at_convergent_point is_hom hy (h a (Finset.mem_insert_self a s))
        (finsum_mem_ball_of_convergent norm_is_seminorm_3 s F fun i hi => h i (Finset.mem_insert_of_mem hi))).2.2.1,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem monomial_eval_zero_analytic_evaluation_convergence {σ : Type} [Fintype σ] (α : σ →₀ ℕ) :
    monomial_product_monomial_span_quadratic_relation (0 : σ → ℂ) α = if α = 0 then 1 else 0 := by
  unfold monomial_product_monomial_span_quadratic_relation
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (Finsupp.ext fun i => by simpa using hc i)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])

theorem ev_zero_eq_coeff_zero {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) :
    ev f 0 = MvPowerSeries.coeff 0 f := by
  unfold ev eval_general
  rw [tsum_eq_single 0]
  · simp [monomial_eval_zero_analytic_evaluation_convergence]
  · intro b hb; simp [monomial_eval_zero_analytic_evaluation_convergence, hb]

theorem ev_monomial {σ : Type} [Fintype σ] (α : σ →₀ ℕ) (y : σ → ℂ) :
    ev (MvPowerSeries.monomial α (1 : ℂ)) y = monomial_product_monomial_span_quadratic_relation y α := by
  classical
  unfold ev eval_general
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem wt_monomial_one {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    weighted_norm_sum ρ (MvPowerSeries.monomial α (1 : ℂ)) = wt ρ α := by
  classical
  unfold weighted_norm_sum
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro b hb; simp [MvPowerSeries.coeff_monomial, hb]

theorem analytic_at_ev (h_analytic_6 : analytic_at_zero_iff_power_series_power_series_weighted_norm_framework) {σ : Type} [Fintype σ] {f : MvPowerSeries σ ℂ} (hf : f ∈ everywhere_convergent σ) :
    AnalyticAt ℂ (ev f) 0 :=
  (h_analytic_6 σ (ev f)).mpr ⟨f, hf, EventuallyEq.rfl⟩

theorem eventually_for_large_C0 {E : Type} [NormedAddCommGroup E] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : E), ‖w‖ < ε := by
  have : Tendsto (fun w : E => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : E))
  exact this.eventually (gt_mem_nhds hε)

theorem ennnorm_le_of_le_toReal {z : ℂ} {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : ‖z‖ ≤ a.toReal) :
    (‖z‖₊ : ℝ≥0∞) ≤ a := by
  rw [← ENNReal.coe_toNNReal ha, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  exact h

theorem wt_const_ne_zero {σ : Type} [Fintype σ] {δ : ℝ≥0} (hδ : 0 < δ) (β : σ →₀ ℕ) :
    wt (fun _ => δ) β ≠ 0 := by
  unfold wt
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hδ.ne')

theorem wt_ne_top_weighted_norm_multilinear_series {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (β : σ →₀ ℕ) : wt ρ β ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem lt_top_of_mul_lt_top {a b : ℝ≥0∞} (h : a * b < ⊤) (hb : b ≠ 0) : a < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_mul hb] at h
  exact lt_irrefl _ h

theorem rank_deficient_implies_analytic_curve_selection (cone_element_from_finset : rank_deficient_analytic_curve) : ideal_geometry_conjectures.F.analytic_curve_selection := by
  intro M r h hh exists_orthogonal_nilpotent_element hrk
  have det_ratio_eq : ∀ x (k : ℕ) (e₁ : Fin k → Fin r) (e₂ : Fin k → Fin M),
      (twisted_discriminant h x).submatrix e₁ e₂ =
        Matrix.of fun a b => fderiv ℂ h x (Pi.single (e₂ b) 1) (e₁ a) := by
    intro x k e₁ e₂; ext a b; simp [twisted_discriminant, LinearMap.toMatrix'_apply]
  obtain ⟨γ, h0, ha, hd, he⟩ := cone_element_from_finset (Fin M) (Fin r) h hh.contDiffAt
    (fun k e₁ e₂ differentiability_of_matrix_determinant => by
      rw [det_ratio_eq] at differentiability_of_matrix_determinant
      filter_upwards [exists_orthogonal_nilpotent_element k e₁ e₂ differentiability_of_matrix_determinant] with x hx
      rw [det_ratio_eq]; exact hx)
    (by
      rw [Fintype.card_fin]
      have : (twisted_discriminant h 0).rank =
          Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) := by
        unfold Matrix.rank twisted_discriminant
        rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      rw [this]; exact hrk)
  exact ⟨γ, ha, h0, hd, he⟩

def decompose_sum_triple {Λ structure_admissible_data I : Type} (v : Λ ⊕ (structure_admissible_data ⊕ I) → ℂ) : (Λ → ℂ) × (structure_admissible_data → ℂ) × (I → ℂ) :=
  (fun i => v (Sum.inl i), fun j => v (Sum.inr (Sum.inl j)), fun k => v (Sum.inr (Sum.inr k)))

def recombine_sum_triple {Λ structure_admissible_data I : Type} (w : (Λ → ℂ) × (structure_admissible_data → ℂ) × (I → ℂ)) : Λ ⊕ (structure_admissible_data ⊕ I) → ℂ :=
  Sum.elim w.1 (Sum.elim w.2.1 w.2.2)

theorem recombine_sum_triple_continuous {Λ structure_admissible_data I : Type} [Fintype Λ] [Fintype structure_admissible_data] [Fintype I] :
    Tendsto (recombine_sum_triple (Λ := Λ) (structure_admissible_data := structure_admissible_data) (I := I)) (𝓝 0) (𝓝 0) :=
  integral_tendsto _ (fun x y => by funext k; rcases k with i | i | i <;> rfl)
    (fun c x => by funext k; rcases k with i | i | i <;> rfl)

def finsupp_of_fin_valued {structure_admissible_data I : Type} [Fintype structure_admissible_data] [Fintype I] {n : ℕ} (α : I → Fin n) : structure_admissible_data ⊕ I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => 0) (fun i => (α i : ℕ)))

theorem finsupp_of_fin_valued_apply {structure_admissible_data I : Type} [Fintype structure_admissible_data] [Fintype I] {n : ℕ} (α : I → Fin n) (k : structure_admissible_data ⊕ I) :
    finsupp_of_fin_valued α k = Sum.elim (fun _ => 0) (fun i => (α i : ℕ)) k := rfl

def finset_inr_univ (structure_admissible_data I : Type) [Fintype I] : Finset (structure_admissible_data ⊕ I) := Finset.univ.map Function.Embedding.inr

theorem ev_truncation_expansion (structure_admissible_data I : Type) [Fintype structure_admissible_data] [Fintype I] [DecidableEq I] (n : ℕ)
    (g : MvPowerSeries (structure_admissible_data ⊕ I) ℂ) (ν : structure_admissible_data → ℂ) (t : I → ℂ) :
    ev (trunc_lt (finset_inr_univ structure_admissible_data I) n g) (Sum.elim ν t) =
      ∑ α : I → Fin n, (if ∑ i, (α i : ℕ) < n then g (finsupp_of_fin_valued α) * ∏ i, t i ^ (α i : ℕ) else 0) := by
  classical
  have h_next_component : Function.Injective (finsupp_of_fin_valued (structure_admissible_data := structure_admissible_data) (I := I) (n := n)) := by
    intro α α' h
    funext i
    have := DFunLike.congr_fun h (Sum.inr i)
    simp only [finsupp_of_fin_valued_apply, Sum.elim_inr] at this
    exact Fin.ext this
  have hS : ∀ β : structure_admissible_data ⊕ I →₀ ℕ, ∑ k ∈ finset_inr_univ structure_admissible_data I, β k = ∑ i, β (Sum.inr i) := by
    intro β; simp [finset_inr_univ, Finset.sum_map]
  unfold ev eval_general
  rw [tsum_eq_sum (s := (Finset.univ.filter fun α : I → Fin n => ∑ i, (α i : ℕ) < n).image finsupp_of_fin_valued)]
  · rw [Finset.sum_image (fun a _ b _ h => h_next_component h), Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with h
    · have h_nilpotent_2 : (∑ k ∈ finset_inr_univ structure_admissible_data I, (finsupp_of_fin_valued α) k) < n ∧ ∀ k, k ∉ finset_inr_univ structure_admissible_data I → (finsupp_of_fin_valued α) k = 0 := by
        refine ⟨by rw [hS]; simpa [finsupp_of_fin_valued_apply] using h, fun k hk => ?_⟩
        rcases k with j | i
        · rfl
        · exact absurd (by simp [finset_inr_univ]) hk
      simp only [mv_power_series_coeff_eq_apply, trunc_lt]
      rw [if_pos h_nilpotent_2]
      simp [monomial_product_monomial_span_quadratic_relation, Fintype.prod_sum_type, finsupp_of_fin_valued_apply, smul_eq_mul]
    · rfl
  · intro β hβ
    simp only [mv_power_series_coeff_eq_apply, trunc_lt]
    split_ifs with hc
    · exfalso; apply hβ
      rw [Finset.mem_image]
      refine ⟨fun i => ⟨β (Sum.inr i), ?_⟩, ?_, ?_⟩
      · have h1 : β (Sum.inr i) ≤ ∑ k ∈ finset_inr_univ structure_admissible_data I, β k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [finset_inr_univ])
        exact lt_of_le_of_lt h1 hc.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hS]; exact hc.1
      · ext k; rcases k with j | i
        · rw [finsupp_of_fin_valued_apply]; exact (hc.2 (Sum.inl j) (by simp [finset_inr_univ])).symm
        · rfl
    · simp

theorem weight_truncation_le {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (ρ : σ → ℝ≥0)
    (f : MvPowerSeries σ ℂ) : weighted_norm_sum ρ (trunc_lt S n f) ≤ weighted_norm_sum ρ f := by
  unfold weighted_norm_sum
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  simp only [mv_power_series_coeff_eq_apply, trunc_lt]
  split_ifs <;> simp

def slice_and_evaluate {Λ X : Type} [Fintype Λ] (f : MvPowerSeries (Λ ⊕ X) ℂ) (lam : Λ → ℂ) :
    MvPowerSeries X ℂ := fun β => ev (slice f β) lam

theorem analytic_approximation_bound_from_six_hypotheses (norm_is_seminorm_3 : norm_is_seminorm) (span_membership : span_membership_from_ode) (is_hom : evaluation_is_algebra_homomorphism) (h_analytic_6 : analytic_at_zero_iff_power_series_power_series_weighted_norm_framework) (h_analytic_deriv : analytic_derivative_vanishing) (norm_slice_decomp : norm_slice_decomposition)
    (h_analytic_bound_2 : slice_evaluation_and_reindex_laws) : ideal_geometry_conjectures.F.analytic_approximation_bound_analytic_properties_cover_refinement := by
  intro Λ structure_admissible_data I _ _ _ _ φ hφ n'
  classical
  have hφ' : AnalyticAt ℂ (fun v => φ (decompose_sum_triple v)) 0 :=
    AnalyticAt.comp (g := φ) (f := decompose_sum_triple) (x := 0) hφ
      (linear_map_is_analytic (decompose_sum_triple (Λ := Λ) (structure_admissible_data := structure_admissible_data) (I := I)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨fs, bilinear_form_sub_left, hfe⟩ := (h_analytic_6 _ _).mp hφ'
  obtain ⟨ρ₀, h_q_pow_le_rho, h_uniform_radius⟩ := uniform_radius_convergence_finite_family span_membership (fun _ : Unit => fs) (fun _ => bilinear_form_sub_left)
  have hW : weighted_norm_sum (fun _ => ρ₀) fs < ⊤ := h_uniform_radius ρ₀ le_rfl ()
  have he : (Sum.elim (fun _ : Λ => ρ₀) (fun _ : structure_admissible_data ⊕ I => ρ₀)) = fun _ => ρ₀ := by
    funext k; rcases k with i | i <;> rfl
  have hsum : weighted_norm_sum (fun _ => ρ₀) fs =
      ∑' β : structure_admissible_data ⊕ I →₀ ℕ, weighted_norm_sum (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β := by
    have := norm_slice_decomp Λ (structure_admissible_data ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs
    rw [he] at this; exact this
  have group_action_jet_smoothness : ∀ β : structure_admissible_data ⊕ I →₀ ℕ, weighted_norm_sum (fun _ : Λ => ρ₀) (slice fs β) < ⊤ := by
    intro β
    have h1 : weighted_norm_sum (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β ≤ weighted_norm_sum (fun _ => ρ₀) fs := by
      rw [hsum]
      exact ENNReal.le_tsum (f := fun β => weighted_norm_sum (fun _ : Λ => ρ₀) (slice fs β) * wt (fun _ => ρ₀) β) β
    exact lt_top_of_mul_lt_top (lt_of_le_of_lt h1 hW) (wt_const_ne_zero h_q_pow_le_rho β)
  set W₀ : ℝ := (weighted_norm_sum (fun _ => ρ₀) fs).toReal with h_min_model
  set centralizing_element : ℝ := ∑ α : I → Fin n', (weighted_norm_sum (fun _ : Λ => ρ₀) (slice fs (finsupp_of_fin_valued (structure_admissible_data := structure_admissible_data) α))).toReal
    with h_divisibility_3
  have h_lift_nonneg : 0 ≤ centralizing_element := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h_w_nonneg : 0 ≤ W₀ := ENNReal.toReal_nonneg
  have hq : (0 : ℝ) ≤ (ρ₀ : ℝ)⁻¹ := inv_nonneg.mpr ρ₀.2
  refine ⟨centralizing_element + W₀ * ((ρ₀ : ℝ)⁻¹ ^ n' + (ρ₀ : ℝ)⁻¹),
    fun α => ev (slice fs (finsupp_of_fin_valued (structure_admissible_data := structure_admissible_data) α)),
    fun α => analytic_at_ev h_analytic_6 (convergence_implies_membership_analytic_evaluation_convergence h_q_pow_le_rho (group_action_jet_smoothness _)), ?_⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (structure_admissible_data → ℂ) × (I → ℂ)), φ w = ev fs (recombine_sum_triple w) :=
    recombine_sum_triple_continuous.eventually hfe
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, eventually_for_large_C0 (E := (Λ → ℂ) × (structure_admissible_data → ℂ) × (I → ℂ)) (ρ₀ : ℝ)
    (by exact_mod_cast h_q_pow_le_rho)] with w hw P_holds_for_algebra_map
  rcases w with ⟨lam, ν, t⟩
  have norm_lam_lt : ‖lam‖ < ρ₀ := lt_of_le_of_lt (norm_fst_le (lam, ν, t)) P_holds_for_algebra_map
  have h_21 : ‖ν‖ < ρ₀ := lt_of_le_of_lt ((norm_fst_le (ν, t)).trans (norm_snd_le (lam, ν, t))) P_holds_for_algebra_map
  have applied_result : ‖t‖ < ρ₀ := lt_of_le_of_lt ((norm_snd_le (ν, t)).trans (norm_snd_le (lam, ν, t))) P_holds_for_algebra_map
  have is_homogeneous_2 : ∀ i, ‖lam i‖ ≤ (ρ₀ : ℝ) := fun i => (norm_le_pi_norm lam i).trans norm_lam_lt.le
  have hx : ∀ k, ‖Sum.elim ν t k‖ ≤ (ρ₀ : ℝ) := by
    intro k; rcases k with j | i
    · exact (norm_le_pi_norm ν j).trans h_21.le
    · exact (norm_le_pi_norm t i).trans applied_result.le
  have hcb : ∀ α : I → Fin n', ‖ev (slice fs (finsupp_of_fin_valued (structure_admissible_data := structure_admissible_data) α)) lam‖ ≤ centralizing_element := by
    intro α
    refine ((evaluation_properties_at_convergent_point is_hom (ρ := fun _ => ρ₀) is_homogeneous_2 (group_action_jet_smoothness (finsupp_of_fin_valued α)) (group_action_jet_smoothness (finsupp_of_fin_valued α))).2.1).trans ?_
    exact Finset.single_le_sum (f := fun α : I → Fin n' =>
      (weighted_norm_sum (fun _ : Λ => ρ₀) (slice fs (finsupp_of_fin_valued (structure_admissible_data := structure_admissible_data) α))).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ α)
  refine ⟨fun α => (hcb α).trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  set g : MvPowerSeries (structure_admissible_data ⊕ I) ℂ := slice_and_evaluate fs lam with hg
  have h_valuation_bound : weighted_norm_sum (fun _ => ρ₀) g ≤ weighted_norm_sum (fun _ => ρ₀) fs := by
    rw [hsum]
    unfold weighted_norm_sum
    refine ENNReal.tsum_le_tsum fun β => ?_
    gcongr
    exact ennnorm_le_of_le_toReal (group_action_jet_smoothness β).ne
      (evaluation_properties_at_convergent_point is_hom (ρ := fun _ => ρ₀) is_homogeneous_2 (group_action_jet_smoothness β) (group_action_jet_smoothness β)).2.1
  have h_support_finite_8 : weighted_norm_sum (fun _ => ρ₀) g < ⊤ := lt_of_le_of_lt h_valuation_bound hW
  have sum_erase_bound : weighted_norm_sum (Sum.elim (fun _ : Λ => ρ₀) (fun _ : structure_admissible_data ⊕ I => ρ₀)) fs < ⊤ := by
    rw [he]; exact hW
  have h_ev_recombine : ev g (Sum.elim ν t) = ev fs (recombine_sum_triple (lam, ν, t)) :=
    (h_analytic_bound_2.1 Λ (structure_admissible_data ⊕ I) (fun _ => ρ₀) (fun _ => ρ₀) fs sum_erase_bound lam (Sum.elim ν t) is_homogeneous_2 hx).tsum_eq
  have diag_conjugator_low_eigenvalue : trunc_lt (finset_inr_univ structure_admissible_data I) n' g ∈ convergent_at_weight (fun _ => ρ₀) :=
    lt_of_le_of_lt (weight_truncation_le _ _ _ _) h_support_finite_8
  have hsub := ev_sub_of_convergent norm_is_seminorm_3 is_hom hx (show g ∈ convergent_at_weight (fun _ => ρ₀) from h_support_finite_8) diag_conjugator_low_eigenvalue
  have ring_equiv_mul_div_identity := ev_truncation_expansion structure_admissible_data I n' g ν t
  have hB := h_analytic_deriv (structure_admissible_data ⊕ I) (finset_inr_univ structure_admissible_data I) ρ₀ ‖t‖₊ ‖ν‖₊ n' g (Sum.elim ν t) h_q_pow_le_rho
    (by exact_mod_cast applied_result.le) (by exact_mod_cast h_21.le) h_support_finite_8
    (fun k hk => by
      rcases k with j | i
      · exact absurd hk (by simp [finset_inr_univ])
      · simpa using norm_le_pi_norm t i)
    (fun k hk => by
      rcases k with j | i
      · simpa using norm_le_pi_norm ν j
      · exact absurd (by simp [finset_inr_univ]) hk)
  have key : φ (lam, ν, t) - ∑ α : I → Fin n', (if ∑ i, (α i : ℕ) < n' then
      ev (slice fs (finsupp_of_fin_valued (structure_admissible_data := structure_admissible_data) α)) lam * ∏ i, t i ^ (α i : ℕ) else 0) =
      ev (g - trunc_lt (finset_inr_univ structure_admissible_data I) n' g) (Sum.elim ν t) := by
    rw [hsub, ring_equiv_mul_div_identity, h_ev_recombine, ← hw]; rfl
  simp only
  rw [key]
  refine hB.trans ?_
  have h_first_4 : (weighted_norm_sum (fun _ => ρ₀) g).toReal ≤ W₀ := ENNReal.toReal_mono hW.ne h_valuation_bound
  have hr1 : (0 : ℝ) ≤ ‖t‖ := norm_nonneg _
  have norm_inv_two_real_le_one : (0 : ℝ) ≤ ‖ν‖ := norm_nonneg _
  have hpos : 0 ≤ ((‖t‖₊ : ℝ) / ρ₀) ^ n' + (‖ν‖₊ : ℝ) / ρ₀ := by positivity
  refine (mul_le_mul_of_nonneg_right h_first_4 hpos).trans ?_
  rw [coe_nnnorm, coe_nnnorm, div_eq_mul_inv, div_eq_mul_inv, mul_pow]
  nlinarith [mul_nonneg h_w_nonneg (mul_nonneg (pow_nonneg hq n') norm_inv_two_real_le_one),
    mul_nonneg h_w_nonneg (mul_nonneg hq (pow_nonneg hr1 n')),
    mul_nonneg h_lift_nonneg (add_nonneg (pow_nonneg hr1 n') norm_inv_two_real_le_one),
    mul_nonneg h_w_nonneg (mul_nonneg (pow_nonneg hq n') (pow_nonneg hr1 n')),
    mul_nonneg h_w_nonneg (mul_nonneg hq norm_inv_two_real_le_one)]

def option_eval_analytic_evaluation_convergence {Y : Type} (u : ℂ) : Option Y → ℂ := fun o => o.elim u fun _ => 0

def finsupp_option_from_unit {Y : Type} (k : Unit →₀ ℕ) : Option Y →₀ ℕ := Finsupp.single none (k ())

def restrict_to_unit {Y : Type} (P : MvPowerSeries (Option Y) ℂ) : MvPowerSeries Unit ℂ :=
  fun k => P (finsupp_option_from_unit k)

theorem unit_finsupp_single_injective {Y : Type} : Function.Injective (finsupp_option_from_unit (Y := Y)) := by
  intro k k' h
  have h1 : k () = k' () := by simpa [finsupp_option_from_unit] using DFunLike.congr_fun h none
  exact Finsupp.ext fun u => by cases u; exact h1

theorem eval_unit_finsupp_single {Y : Type} [Fintype Y] (u : ℂ) (k : Unit →₀ ℕ) :
    monomial_product_monomial_span_quadratic_relation (option_eval_analytic_evaluation_convergence (Y := Y) u) (finsupp_option_from_unit k) = u ^ (k ()) := by
  simp [monomial_product_monomial_span_quadratic_relation, Fintype.prod_option, option_eval_analytic_evaluation_convergence, finsupp_option_from_unit, Finsupp.single_apply]

theorem eval_unit_finsupp (v : Unit → ℂ) (k : Unit →₀ ℕ) : monomial_product_monomial_span_quadratic_relation v k = v () ^ (k ()) := by
  simp [monomial_product_monomial_span_quadratic_relation]

theorem ev_option_eq_ev_some {Y : Type} [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (u : ℂ) :
    ev P (option_eval_analytic_evaluation_convergence u) = ev (restrict_to_unit P) (fun _ => u) := by
  unfold ev eval_general
  rw [← (unit_finsupp_single_injective (Y := Y)).tsum_eq (f := fun α => MvPowerSeries.coeff α P • monomial_product_monomial_span_quadratic_relation (option_eval_analytic_evaluation_convergence u) α)]
  · refine tsum_congr fun k => ?_
    simp only [mv_power_series_coeff_eq_apply, restrict_to_unit, eval_unit_finsupp_single, eval_unit_finsupp]
  · intro α hα
    rw [Function.mem_support] at hα
    have hx : monomial_product_monomial_span_quadratic_relation (option_eval_analytic_evaluation_convergence u) α ≠ 0 := fun h => hα (by simp only [h, smul_zero])
    have hz : ∀ y, α (some y) = 0 := by
      intro y; by_contra hy
      apply hx; unfold monomial_product_monomial_span_quadratic_relation
      exact Finset.prod_eq_zero (Finset.mem_univ (some y)) (by simp [option_eval_analytic_evaluation_convergence, zero_pow hy])
    refine ⟨Finsupp.single () (α none), ?_⟩
    ext o; rcases o with _ | y
    · simp [finsupp_option_from_unit]
    · simp [finsupp_option_from_unit, hz y]

theorem wt_option_unit_finsupp {Y : Type} [Fintype Y] (ρ : ℝ≥0) (k : Unit →₀ ℕ) :
    wt (fun _ : Option Y => ρ) (finsupp_option_from_unit k) = wt (fun _ => ρ) k := by
  simp [wt, Fintype.prod_option, finsupp_option_from_unit, Finsupp.single_apply]

theorem norm_some_le_norm {Y : Type} [Fintype Y] (ρ : ℝ≥0) (P : MvPowerSeries (Option Y) ℂ) :
    weighted_norm_sum (fun _ => ρ) (restrict_to_unit P) ≤ weighted_norm_sum (fun _ => ρ) P := by
  unfold weighted_norm_sum
  have := ENNReal.tsum_comp_le_tsum_of_injective (unit_finsupp_single_injective (Y := Y))
    (fun α => (‖MvPowerSeries.coeff α P‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
  simp only [wt_option_unit_finsupp] at this
  exact this

theorem analytic_order_coeff_vanishing (submultiplicative_hyp : norm_is_submultiplicative) (span_membership : span_membership_from_ode) (is_hom : evaluation_is_algebra_homomorphism) (h_analytic_6 : analytic_at_zero_iff_power_series_power_series_weighted_norm_framework) (h_eval_injective : evaluation_injective_on_unit)
    {Y : Type} [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ) (Ps : MvPowerSeries (Option Y) ℂ)
    (hPs : Ps ∈ everywhere_convergent (Option Y)) (hPe : P =ᶠ[𝓝 0] ev Ps) (hP : AnalyticAt ℂ P 0)
    (add_order_eq_n_2 : analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞)) :
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) Ps = 0) ∧
      MvPowerSeries.coeff (Finsupp.single none μ) Ps ≠ 0 := by
  classical
  have h_linear_map : Tendsto (option_eval_analytic_evaluation_convergence (Y := Y)) (𝓝 0) (𝓝 0) :=
    integral_tendsto _ (fun x y => by funext o; rcases o with _ | y <;> simp [option_eval_analytic_evaluation_convergence])
      (fun c x => by funext o; rcases o with _ | y <;> simp [option_eval_analytic_evaluation_convergence])
  have surj_witness_2 : AnalyticAt ℂ (fun u : ℂ => P (option_eval_analytic_evaluation_convergence u)) 0 :=
    AnalyticAt.comp (g := P) (f := option_eval_analytic_evaluation_convergence) (x := 0)
      (by have h0 : option_eval_analytic_evaluation_convergence (Y := Y) 0 = 0 := (by funext o; rcases o with _ | y <;> rfl)
          rw [h0]; exact hP)
      (linear_map_is_analytic _ (fun x y => by funext o; rcases o with _ | y <;> simp [option_eval_analytic_evaluation_convergence])
        (fun c x => by funext o; rcases o with _ | y <;> simp [option_eval_analytic_evaluation_convergence]) 0)
  obtain ⟨g, hg, hg0, independent_on_Z⟩ := (surj_witness_2.analyticOrderAt_eq_natCast).mp add_order_eq_n_2
  have hunit : Tendsto (fun v : Unit → ℂ => v ()) (𝓝 0) (𝓝 0) :=
    integral_tendsto _ (fun _ _ => rfl) (fun _ _ => rfl)
  have hG : AnalyticAt ℂ (fun v : Unit → ℂ => g (v ())) 0 :=
    AnalyticAt.comp (g := g) (f := fun v : Unit → ℂ => v ()) (x := 0) hg
      (linear_map_is_analytic _ (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨gt, hgt, h_gt_witness⟩ := (h_analytic_6 Unit _).mp hG
  obtain ⟨ρ₁, h_psi_prop_4, uniform_radius_data⟩ := uniform_radius_convergence_finite_family span_membership (fun _ : Unit => gt) (fun _ => hgt)
  have gt_convergent : gt ∈ convergent_at_weight (fun _ : Unit => ρ₁) := uniform_radius_data ρ₁ le_rfl ()
  set h_monomial_2 : MvPowerSeries Unit ℂ := MvPowerSeries.monomial (Finsupp.single () μ) (1 : ℂ) with h_monomial_def
  have hXB : h_monomial_2 ∈ convergent_at_weight (fun _ : Unit => ρ₁) := by
    show weighted_norm_sum _ h_monomial_2 < ⊤
    rw [h_monomial_def, wt_monomial_one]; exact lt_top_iff_ne_top.mpr (wt_ne_top_weighted_norm_multilinear_series _ _)
  have h_prod_in_set := mul_mem_ball_of_convergent submultiplicative_hyp hXB gt_convergent
  have hq : restrict_to_unit Ps ∈ everywhere_convergent Unit := by
    obtain ⟨ρ₂, rho_two_exists, h_uniform_radius_2⟩ := uniform_radius_convergence_finite_family span_membership (fun _ : Unit => Ps) (fun _ => hPs)
    exact convergence_implies_membership_analytic_evaluation_convergence rho_two_exists (lt_of_le_of_lt (norm_some_le_norm ρ₂ Ps) (h_uniform_radius_2 ρ₂ le_rfl ()))
  have heq : restrict_to_unit Ps = h_monomial_2 * gt := by
    refine h_eval_injective _ hq _ (convergence_implies_membership_analytic_evaluation_convergence h_psi_prop_4 h_prod_in_set) ?_
    have h1 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (option_eval_analytic_evaluation_convergence (v ())) = ev Ps (option_eval_analytic_evaluation_convergence (v ())) :=
      (h_linear_map.comp hunit).eventually hPe
    have h2 : ∀ᶠ v in 𝓝 (0 : Unit → ℂ), P (option_eval_analytic_evaluation_convergence (v ())) = (v () - 0) ^ μ • g (v ()) :=
      hunit.eventually independent_on_Z
    filter_upwards [h1, h2, h_gt_witness, eventually_for_large_C0 (E := Unit → ℂ) (ρ₁ : ℝ) (by exact_mod_cast h_psi_prop_4)]
      with v hv1 global_presentation_existence_conjecture_trivial h_projection h_four_le_v
    have h_mul_self_sqrt : (fun _ : Unit => v ()) = v := by funext u; cases u; rfl
    have hy : ∀ i, ‖v i‖ ≤ ((fun _ : Unit => ρ₁) i : ℝ) := fun i => (norm_le_pi_norm v i).trans h_four_le_v.le
    rw [(evaluation_properties_at_convergent_point is_hom hy hXB gt_convergent).2.2.2.1, h_monomial_def, ev_monomial, eval_unit_finsupp, ← h_mul_self_sqrt, ← ev_option_eq_ev_some, ← hv1, global_presentation_existence_conjecture_trivial]
    simp only [sub_zero, smul_eq_mul, Finsupp.single_eq_same]
    rw [h_mul_self_sqrt, ← h_projection]
  have hc : ∀ k, MvPowerSeries.coeff (Finsupp.single none k) Ps =
      MvPowerSeries.coeff (Finsupp.single () k) (h_monomial_2 * gt) := by
    intro k; rw [← heq]
    show Ps (Finsupp.single none k) = Ps (finsupp_option_from_unit (Finsupp.single () k))
    simp [finsupp_option_from_unit]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hc, h_monomial_def, MvPowerSeries.coeff_monomial_mul, if_neg]
    rw [Finsupp.single_le_iff]; simpa using hk
  · rw [hc, h_monomial_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
      ← ev_zero_eq_coeff_zero, ← h_gt_witness.self_of_nhds]
    exact hg0

def option_finsupp_of_finsupp_nat {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim i fun y => γ y)

theorem option_finsupp_of_finsupp_nat_apply {Y : Type} [Fintype Y] (γ : Y →₀ ℕ) (i : ℕ) (o : Option Y) :
    option_finsupp_of_finsupp_nat γ i o = o.elim i fun y => γ y := rfl

def slice_power_series {Y : Type} [Fintype Y] (R : MvPowerSeries (Option Y) ℂ) (i : ℕ) : MvPowerSeries Y ℂ :=
  fun γ => R (option_finsupp_of_finsupp_nat γ i)

theorem option_finsupp_lift_injective {Y : Type} [Fintype Y] (i : ℕ) : Function.Injective fun γ : Y →₀ ℕ => option_finsupp_of_finsupp_nat γ i := by
  intro γ γ' h
  exact Finsupp.ext fun y => by simpa [option_finsupp_of_finsupp_nat_apply] using DFunLike.congr_fun h (some y)

theorem wt_option_finsupp_lift {Y : Type} [Fintype Y] (ρ : ℝ≥0) (γ : Y →₀ ℕ) (i : ℕ) :
    wt (fun _ : Option Y => ρ) (option_finsupp_of_finsupp_nat γ i) = (ρ : ℝ≥0∞) ^ i * wt (fun _ => ρ) γ := by
  simp [wt, Fintype.prod_option, option_finsupp_of_finsupp_nat_apply]

theorem eval_option_finsupp_lift {Y : Type} [Fintype Y] (w : Option Y → ℂ) (γ : Y →₀ ℕ) (i : ℕ) :
    monomial_product_monomial_span_quadratic_relation w (option_finsupp_of_finsupp_nat γ i) = w none ^ i * monomial_product_monomial_span_quadratic_relation (fun y => w (some y)) γ := by
  simp [monomial_product_monomial_span_quadratic_relation, Fintype.prod_option, option_finsupp_of_finsupp_nat_apply]

theorem slice_preserves_convergence {Y : Type} [Fintype Y] {ρ : ℝ≥0} (hρ : 0 < ρ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : R ∈ convergent_at_weight (fun _ => ρ)) (i : ℕ) : slice_power_series R i ∈ convergent_at_weight (fun _ => ρ) := by
  have h1 : (ρ : ℝ≥0∞) ^ i * weighted_norm_sum (fun _ => ρ) (slice_power_series R i) ≤ weighted_norm_sum (fun _ => ρ) R := by
    unfold weighted_norm_sum
    rw [← ENNReal.tsum_mul_left]
    have := ENNReal.tsum_comp_le_tsum_of_injective (option_finsupp_lift_injective (Y := Y) i)
      (fun α => (‖MvPowerSeries.coeff α R‖₊ : ℝ≥0∞) * wt (fun _ => ρ) α)
    simp only [wt_option_finsupp_lift] at this
    refine le_trans (le_of_eq (tsum_congr fun γ => ?_)) this
    simp only [mv_power_series_coeff_eq_apply, slice_power_series]; ring
  have h2 : weighted_norm_sum (fun _ => ρ) (slice_power_series R i) * (ρ : ℝ≥0∞) ^ i < ⊤ := by
    rw [mul_comm]; exact lt_of_le_of_lt h1 hR
  exact lt_top_of_mul_lt_top h2 (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hρ.ne'))

theorem ev_option_finite_sum {Y : Type} [Fintype Y] (μ : ℕ) (R : MvPowerSeries (Option Y) ℂ)
    (hR : ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α R = 0) (w : Option Y → ℂ)
    (hs : ∀ i : Fin μ, HasSum (fun γ => MvPowerSeries.coeff γ (slice_power_series R i) • monomial_product_monomial_span_quadratic_relation (fun y => w (some y)) γ)
      (ev (slice_power_series R i) (fun y => w (some y)))) :
    ev R w = ∑ i : Fin μ, ev (slice_power_series R i) (fun y => w (some y)) * w none ^ (i : ℕ) := by
  classical
  let F : Fin μ → (Option Y →₀ ℕ) → ℂ := fun i α =>
    if α none = (i : ℕ) then MvPowerSeries.coeff α R • monomial_product_monomial_span_quadratic_relation w α else 0
  have hF : ∀ i : Fin μ, HasSum (F i) (ev (slice_power_series R i) (fun y => w (some y)) * w none ^ (i : ℕ)) := by
    intro i
    rw [← (option_finsupp_lift_injective (Y := Y) i).hasSum_iff]
    · have h_sum_elim_eq : (F i ∘ fun γ => option_finsupp_of_finsupp_nat γ i) = fun γ =>
          (MvPowerSeries.coeff γ (slice_power_series R i) • monomial_product_monomial_span_quadratic_relation (fun y => w (some y)) γ) * w none ^ (i : ℕ) := by
        funext γ
        simp only [F, Function.comp_apply, option_finsupp_of_finsupp_nat_apply, Option.elim_none, if_true, mv_power_series_coeff_eq_apply, slice_power_series,
          eval_option_finsupp_lift, smul_eq_mul]
        ring
      rw [h_sum_elim_eq]; exact (hs i).mul_right _
    · intro α hα
      simp only [F]
      split_ifs with h
      · exact absurd ⟨Finsupp.equivFunOnFinite.symm (fun y => α (some y)),
          Finsupp.ext fun o => by rcases o with _ | y <;> simp [option_finsupp_of_finsupp_nat_apply, h]⟩ hα
      · rfl
  have cubic_diophantine_bound_for_helper_fn := hasSum_sum (s := Finset.univ) fun i _ => hF i
  unfold ev eval_general at *
  rw [← cubic_diophantine_bound_for_helper_fn.tsum_eq]
  refine tsum_congr fun α => ?_
  by_cases hα : α none < μ
  · rw [Finset.sum_eq_single ⟨α none, hα⟩]
    · simp [F]
    · intro j _ hj
      simp only [F]
      rw [if_neg]
      intro h; apply hj; exact Fin.ext h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hR α (not_lt.mp hα), zero_smul]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    simp only [F]
    rw [if_neg]
    intro h; exact hα (h ▸ j.isLt)

theorem weierstrass_preparation_main (norm_is_seminorm_3 : norm_is_seminorm) (submultiplicative_hyp : norm_is_submultiplicative) (span_membership : span_membership_from_ode) (is_hom : evaluation_is_algebra_homomorphism) (h_analytic_6 : analytic_at_zero_iff_power_series_power_series_weighted_norm_framework) (h_eval_injective : evaluation_injective_on_unit)
    (weierstrass_prep_refinement : division_by_prepared_polynomial) : ideal_geometry_conjectures.F.weierstrass_preparation_analytic_properties_cover_refinement := by
  intro Y _ P μ hP add_order_eq_n_2 f hf
  classical
  obtain ⟨Ps, hPs, hPe⟩ := (h_analytic_6 _ P).mp hP
  obtain ⟨fs, bilinear_form_sub_left, hfe⟩ := (h_analytic_6 _ f).mp hf
  obtain ⟨hk, hμ⟩ := analytic_order_coeff_vanishing submultiplicative_hyp span_membership is_hom h_analytic_6 h_eval_injective P μ Ps hPs hPe hP add_order_eq_n_2
  obtain ⟨h, hh, hR⟩ := weierstrass_prep_refinement Y Ps μ hPs hk hμ fs bilinear_form_sub_left
  obtain ⟨ρ, hρ, h_uniform_radius⟩ := uniform_radius_convergence_finite_family span_membership ![Ps, fs, h]
    (fun i => by fin_cases i <;> simpa using ‹_›)
  have theta_in_nonunits : Ps ∈ convergent_at_weight (fun _ => ρ) := by show weighted_norm_sum _ _ < ⊤; simpa using h_uniform_radius ρ le_rfl 0
  have hfB : fs ∈ convergent_at_weight (fun _ => ρ) := by show weighted_norm_sum _ _ < ⊤; simpa using h_uniform_radius ρ le_rfl 1
  have card_bound_7 : h ∈ convergent_at_weight (fun _ => ρ) := by show weighted_norm_sum _ _ < ⊤; simpa using h_uniform_radius ρ le_rfl 2
  set R := fs - h * Ps with r_def
  have h_bound_4 : h * Ps ∈ convergent_at_weight (fun _ => ρ) := mul_mem_ball_of_convergent submultiplicative_hyp card_bound_7 theta_in_nonunits
  have h_subalgebra_le : R ∈ convergent_at_weight (fun _ => ρ) := mem_iff_ev_mem norm_is_seminorm_3 hfB h_bound_4
  refine ⟨ev h, fun i => ev (slice_power_series R i), analytic_at_ev h_analytic_6 hh,
    fun i => analytic_at_ev h_analytic_6 (convergence_implies_membership_analytic_evaluation_convergence hρ (slice_preserves_convergence hρ R h_subalgebra_le i)), ?_⟩
  filter_upwards [hPe, hfe, eventually_for_large_C0 (E := Option Y → ℂ) (ρ : ℝ) (by exact_mod_cast hρ)]
    with w hw1 exists_lift_with_decomposition h_decomp_5
  have hy : ∀ o, ‖w o‖ ≤ ((fun _ : Option Y => ρ) o : ℝ) := fun o => (norm_le_pi_norm w o).trans h_decomp_5.le
  have hy' : ∀ y, ‖w (some y)‖ ≤ ((fun _ : Y => ρ) y : ℝ) := fun y => hy (some y)
  have h_frobenius_defect_eq := ev_option_finite_sum μ R hR w
    (fun i => (evaluation_properties_at_convergent_point is_hom hy' (slice_preserves_convergence hρ R h_subalgebra_le i) (slice_preserves_convergence hρ R h_subalgebra_le i)).1)
  have fs_decompose : fs = R + h * Ps := (sub_add_cancel fs (h * Ps)).symm
  rw [exists_lift_with_decomposition, fs_decompose, (evaluation_properties_at_convergent_point is_hom hy h_subalgebra_le h_bound_4).2.2.1, (evaluation_properties_at_convergent_point is_hom hy card_bound_7 theta_in_nonunits).2.2.2.1, h_frobenius_defect_eq, hw1]
  ring

theorem analyticAt_comp_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : F → ℂ} (hg : AnalyticAt ℂ g 0) (L : E → F)
    (bound_add_diophantine_approximation_bounds_7 : ∀ x y, L (x + y) = L x + L y) (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℂ) x, L (c • x) = c • L x) :
    AnalyticAt ℂ (fun x => g (L x)) 0 := by
  have h0 : L 0 = 0 := by simpa using aeval_scaling_homogeneous_norm_and_integral_dependence 0 0
  exact AnalyticAt.comp (g := g) (f := L) (x := 0) (by rw [h0]; exact hg) (linear_map_is_analytic L bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence 0)

theorem slice_preserves_radius_of_convergence (norm_slice_decomp : norm_slice_decomposition) {Λ X : Type} [Fintype Λ] [Fintype X] {δ : ℝ≥0} (hδ : 0 < δ)
    (f : MvPowerSeries (Λ ⊕ X) ℂ) (hf : weighted_norm_sum (fun _ => δ) f < ⊤) (β : X →₀ ℕ) :
    weighted_norm_sum (fun _ => δ) (slice f β) < ⊤ := by
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := norm_slice_decomp Λ X (fun _ => δ) (fun _ => δ) f
  rw [he] at hs
  have h1 : weighted_norm_sum (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β ≤ weighted_norm_sum (fun _ => δ) f := by
    rw [hs]
    exact ENNReal.le_tsum (f := fun β => weighted_norm_sum (fun _ : Λ => δ) (slice f β) * wt (fun _ => δ) β) β
  exact lt_top_of_mul_lt_top (lt_of_le_of_lt h1 hf) (wt_const_ne_zero hδ β)

theorem sum_inl_eq_gamma {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (a : Λ) :
    sum_finsupp_equiv γ β (Sum.inl a) = γ a := by
  simp [sum_finsupp_equiv, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem sum_inr_eq_beta {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (x : X) :
    sum_finsupp_equiv γ β (Sum.inr x) = β x := by
  simp [sum_finsupp_equiv, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]

theorem equivProdFinsupp_fst_inl {A B : Type} (β : A ⊕ B →₀ ℕ) (a : A) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).1 a = β (Sum.inl a) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem equivProdFinsupp_snd_inr {A B : Type} (β : A ⊕ B →₀ ℕ) (b : B) :
    (Finsupp.sumFinsuppEquivProdFinsupp β).2 b = β (Sum.inr b) := by
  simp [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]

theorem nested_sum_inr_inr {Y R structure_admissible_data : Type} (γ : Y ⊕ (R ⊕ structure_admissible_data) →₀ ℕ) (j : structure_admissible_data) :
    extract_third_component_finsupp γ j = γ (Sum.inr (Sum.inr j)) := by
  simp only [extract_third_component_finsupp, equivProdFinsupp_snd_inr]

open Classical in
theorem slice_of_single_var_series {Λ X : Type} (a : MvPowerSeries Λ ℂ) (β : X →₀ ℕ) :
    slice (embed_no_x_vars (X := X) a) β = if β = 0 then a else 0 := by
  classical
  funext γ
  simp only [slice, embed_no_x_vars, sum_finsupp_equiv, mv_power_series_coeff_eq_apply, Equiv.apply_symm_apply]
  split_ifs <;> rfl

theorem radius_of_single_var_series_eq (norm_slice_decomp : norm_slice_decomposition) {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0)
    (a : MvPowerSeries Λ ℂ) : weighted_norm_sum (fun _ => δ) (embed_no_x_vars (X := X) a) = weighted_norm_sum (fun _ => δ) a := by
  classical
  have he : (Sum.elim (fun _ : Λ => δ) (fun _ : X => δ)) = fun _ => δ := by
    funext k; rcases k with i | i <;> rfl
  have hs := norm_slice_decomp Λ X (fun _ => δ) (fun _ => δ) (embed_no_x_vars (X := X) a)
  rw [he] at hs
  rw [hs, tsum_eq_single 0]
  · simp [slice_of_single_var_series, wt]
  · intro b hb; simp [slice_of_single_var_series, hb, weighted_norm_zero_power_series_weighted_norm_framework]

theorem mono_equals_monomial_product {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : ideal_geometry_conjectures.F.mono v α = monomial_product_monomial_span_quadratic_relation v α := by
  unfold ideal_geometry_conjectures.F.mono monomial_product_monomial_span_quadratic_relation
  rw [Finsupp.prod_fintype]
  intro i; simp

theorem mono_sum_elim_mul {I structure_admissible_data : Type} [Fintype I] [Fintype structure_admissible_data] (t : I → ℂ) (ν : structure_admissible_data → ℂ)
    (β : I ⊕ structure_admissible_data →₀ ℕ) :
    monomial_product_monomial_span_quadratic_relation (Sum.elim t ν) β = ideal_geometry_conjectures.F.mono t (Finsupp.sumFinsuppEquivProdFinsupp β).1 *
      ideal_geometry_conjectures.F.mono ν (Finsupp.sumFinsuppEquivProdFinsupp β).2 := by
  rw [mono_equals_monomial_product, mono_equals_monomial_product]
  simp only [monomial_product_monomial_span_quadratic_relation, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, equivProdFinsupp_fst_inl, equivProdFinsupp_snd_inr]

theorem ev_of_monomial_eq_monomial_eval {Λ X : Type} [Fintype Λ] [Fintype X] (β : X →₀ ℕ) (l : Λ → ℂ) (x : X → ℂ) :
    ev (monomial_from_finsupp (Λ := Λ) β) (Sum.elim l x) = monomial_product_monomial_span_quadratic_relation x β := by
  unfold monomial_from_finsupp
  rw [ev_monomial]
  simp [monomial_product_monomial_span_quadratic_relation, Fintype.prod_sum_type, sum_inl_eq_gamma, sum_inr_eq_beta]

theorem radius_of_monomial_finite {Λ X : Type} [Fintype Λ] [Fintype X] (δ : ℝ≥0) (β : X →₀ ℕ) :
    weighted_norm_sum (fun _ => δ) (monomial_from_finsupp (Λ := Λ) β) < ⊤ := by
  unfold monomial_from_finsupp
  rw [wt_monomial_one]; exact lt_top_iff_ne_top.mpr (wt_ne_top_weighted_norm_multilinear_series _ _)

theorem equivMapDomain_symm_comp_id {σ τ : Type} (e : σ ≃ τ) (α : σ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e α) = α := by
  ext s; simp [Finsupp.equivMapDomain_apply]

theorem weight_invariant_under_equiv_analytic_evaluation_convergence {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0) (α : σ →₀ ℕ) :
    wt (fun _ => δ) (Finsupp.equivMapDomain e α) = wt (fun _ => δ) α := by
  unfold wt
  simp only [Finsupp.equivMapDomain_apply]
  exact Equiv.prod_comp e.symm (fun s => (δ : ℝ≥0∞) ^ α s)

theorem radius_invariant_under_reindex {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (δ : ℝ≥0)
    (f : MvPowerSeries σ ℂ) : weighted_norm_sum (fun _ => δ) (equiv_reindex_power_series e f) = weighted_norm_sum (fun _ => δ) f := by
  unfold weighted_norm_sum
  rw [← (Finsupp.domCongr e).toEquiv.tsum_eq]
  refine tsum_congr fun α => ?_
  have h1 : (Finsupp.domCongr e).toEquiv α = Finsupp.equivMapDomain e α := rfl
  rw [h1, weight_invariant_under_equiv_analytic_evaluation_convergence]
  simp only [mv_power_series_coeff_eq_apply, equiv_reindex_power_series, equivMapDomain_symm_comp_id]

def sum_swap_assoc_equiv (Λ I R structure_admissible_data : Type) : (Λ ⊕ I) ⊕ (R ⊕ structure_admissible_data) ≃ (Λ ⊕ R) ⊕ (I ⊕ structure_admissible_data) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inl i)))
    (Sum.elim (fun k => Sum.inl (Sum.inr k)) (fun j => Sum.inr (Sum.inr j)))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun k => Sum.inr (Sum.inl k)))
    (Sum.elim (fun i => Sum.inl (Sum.inr i)) (fun j => Sum.inr (Sum.inr j)))
  left_inv := by intro x; rcases x with (a | i) | (k | j) <;> rfl
  right_inv := by intro x; rcases x with (a | k) | (i | j) <;> rfl

def restrict_upper {Λ R I structure_admissible_data : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (structure_admissible_data → ℂ)) :
    (Λ ⊕ R) ⊕ (I ⊕ structure_admissible_data) → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.1) (Sum.elim w.2.2.1 w.2.2.2)

def decompose_sum_to_tuple {Λ I structure_admissible_data : Type} (v : (Λ ⊕ I) ⊕ structure_admissible_data → ℂ) : (Λ → ℂ) × (I → ℂ) × (structure_admissible_data → ℂ) :=
  (fun a => v (Sum.inl (Sum.inl a)), fun i => v (Sum.inl (Sum.inr i)), fun j => v (Sum.inr j))

def inverse_sq_list {Λ R I structure_admissible_data : Type} (w : (Λ → ℂ) × (R → ℂ) × (I → ℂ) × (structure_admissible_data → ℂ)) : (Λ ⊕ I) ⊕ structure_admissible_data → ℂ :=
  Sum.elim (Sum.elim w.1 w.2.2.1) w.2.2.2

theorem analytic_division_monomial_main (norm_is_seminorm_3 : norm_is_seminorm) (submultiplicative_hyp : norm_is_submultiplicative) (span_membership : span_membership_from_ode) (is_hom : evaluation_is_algebra_homomorphism) (h_analytic_6 : analytic_at_zero_iff_power_series_power_series_weighted_norm_framework) (norm_slice_decomp : norm_slice_decomposition)
    (h_analytic_bound_2 : slice_evaluation_and_reindex_laws) (h_p_adic_completion : p_adic_quotient_completion) (h_valuation_lift : gl_valuation_lift) : ideal_geometry_conjectures.F.analytic_division_monomial := by
  intro Λ I structure_admissible_data _ _ _ ℓ lt hlt bound_add_diophantine_approximation_bounds_7 h0 κ
  classical
  obtain ⟨r, β, β', hββ', dioph_approx_bound_2⟩ := h_valuation_lift (Λ ⊕ I) structure_admissible_data ℓ lt hlt bound_add_diophantine_approximation_bounds_7 h0 κ
  refine ⟨r, β, β', hββ', ?_⟩
  intro Φ hΦ
  have diagonalize_cover_result : AnalyticAt ℂ (fun v => Φ (decompose_sum_to_tuple v)) 0 :=
    AnalyticAt.comp (g := Φ) (f := decompose_sum_to_tuple) (x := 0) hΦ
      (linear_map_is_analytic (decompose_sum_to_tuple (Λ := Λ) (I := I) (structure_admissible_data := structure_admissible_data)) (fun _ _ => rfl) (fun _ _ => rfl) 0)
  obtain ⟨h_first_component_8, hΦs, h_phi_prop⟩ := (h_analytic_6 _ _).mp diagonalize_cover_result
  obtain ⟨h_obtain_6, h_poly_subst, h_obtain_var, term_zojbou, mv_poly_subst, h_poly_subst_2, mv_poly_subst_adjoin, heval⟩ := dioph_approx_bound_2 h_first_component_8 hΦs
  set Ψ : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ structure_admissible_data)) ℂ := equiv_reindex_power_series (sum_swap_assoc_equiv Λ I (Fin r) structure_admissible_data) h_obtain_6 with hΨ
  have h_everywhere_conv : Ψ ∈ everywhere_convergent _ := by
    obtain ⟨δ, hδ, h_radius⟩ := uniform_radius_convergence_finite_family span_membership (fun _ : Unit => h_obtain_6) (fun _ => h_poly_subst)
    exact convergence_implies_membership_analytic_evaluation_convergence hδ (by rw [hΨ, radius_invariant_under_reindex]; exact h_radius δ le_rfl ())
  obtain ⟨A, U, hA, hU, h_frobenius_defect_eq⟩ := h_p_adic_completion (Λ ⊕ Fin r) (I ⊕ structure_admissible_data) Ψ h_everywhere_conv
  obtain ⟨δ, hδ, h_radius⟩ := uniform_radius_convergence_finite_family span_membership
    (fun o : Option A => o.elim Ψ fun b => U b.1)
    (fun o => by
      rcases o with _ | b
      · exact h_everywhere_conv
      · exact (hU b.1 b.2).1)
  have psi_convergent : Ψ ∈ convergent_at_weight (fun _ => δ) := h_radius δ le_rfl none
  have h_dep_2 : ∀ b ∈ A, U b ∈ convergent_at_weight (fun _ => δ) := fun b hb => h_radius δ le_rfl (some ⟨b, hb⟩)
  have h_slice_convergent : ∀ b, slice Ψ b ∈ convergent_at_weight (fun _ => δ) := fun b => slice_preserves_radius_of_convergence norm_slice_decomp hδ Ψ psi_convergent b
  have h_convergent_at_weight : ∀ b, embed_no_x_vars (X := I ⊕ structure_admissible_data) (slice Ψ b) ∈ convergent_at_weight (fun _ => δ) := fun b => by
    show weighted_norm_sum _ _ < ⊤; rw [radius_of_single_var_series_eq norm_slice_decomp]; exact h_slice_convergent b
  have h_monomial_convergent : ∀ b : I ⊕ structure_admissible_data →₀ ℕ, monomial_from_finsupp (Λ := Λ ⊕ Fin r) b ∈ convergent_at_weight (fun _ => δ) :=
    fun b => radius_of_monomial_finite δ b
  have h_convergent : ∀ b ∈ A, embed_no_x_vars (X := I ⊕ structure_admissible_data) (slice Ψ b) * monomial_from_finsupp b * U b ∈ convergent_at_weight (fun _ => δ) :=
    fun b hb => mul_mem_ball_of_convergent submultiplicative_hyp (mul_mem_ball_of_convergent submultiplicative_hyp (h_convergent_at_weight b) (h_monomial_convergent b)) (h_dep_2 b hb)
  refine ⟨A.map Finsupp.sumFinsuppEquivProdFinsupp.toEmbedding,
    fun q p => ev (slice Ψ (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (Sum.elim p.1 p.2),
    fun q w => ev (U (Finsupp.sumFinsuppEquivProdFinsupp.symm q)) (restrict_upper w), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator, rfl⟩ := hx
    obtain ⟨pm_identity, norm_inv_two_rat_le_one, rfl⟩ := hy
    obtain ⟨bound_iterated, hb1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp integral_valued_implies_bounded_denominator)
    obtain ⟨k_leq_R_bound, hb2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp norm_inv_two_rat_le_one)
    simp only [Equiv.toEmbedding_apply] at hxy ⊢
    have hnz : ∀ b ∈ A, ∃ γ : (Λ ⊕ I) ⊕ (Fin r ⊕ structure_admissible_data) →₀ ℕ, MvPowerSeries.coeff γ h_obtain_6 ≠ 0 ∧
        extract_third_component_finsupp γ = (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
      intro b hb
      have kernel_nonzero := hA b hb
      obtain ⟨h_gamma_nonneg, h_diag_bound_2⟩ : ∃ h_gamma_nonneg, slice Ψ b h_gamma_nonneg ≠ 0 := by
        by_contra hc; push Not at hc; exact kernel_nonzero (funext hc)
      refine ⟨Finsupp.equivMapDomain (sum_swap_assoc_equiv Λ I (Fin r) structure_admissible_data).symm (sum_finsupp_equiv h_gamma_nonneg b), h_diag_bound_2, ?_⟩
      ext j
      rw [nested_sum_inr_inr, equivProdFinsupp_snd_inr, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      exact sum_inr_eq_beta h_gamma_nonneg b (Sum.inr j)
    obtain ⟨h_gamma_lt, h1, e1⟩ := hnz bound_iterated hb1
    obtain ⟨h_intro_104, h2, e2⟩ := hnz k_leq_R_bound hb2
    rw [← e1, ← e2] at hxy ⊢
    exact h_obtain_var h_gamma_lt h_intro_104 h1 h2 hxy
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hq
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    refine ⟨analyticAt_comp_linear (analytic_at_ev h_analytic_6 (convergence_implies_membership_analytic_evaluation_convergence hδ (h_slice_convergent b)))
        (fun p : (Λ → ℂ) × (Fin r → ℂ) => Sum.elim p.1 p.2)
        (fun x y => by funext k; rcases k with i | i <;> rfl)
        (fun c x => by funext k; rcases k with i | i <;> rfl),
      analyticAt_comp_linear (analytic_at_ev h_analytic_6 (hU b hb).1) restrict_upper
        (fun x y => by funext k; rcases k with (i | i) | (i | i) <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | (i | i) <;> rfl), ?_⟩
    have hc0 : restrict_upper (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (structure_admissible_data → ℂ)) = 0 := by
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    show ev (U b) (restrict_upper 0) = 1
    rw [hc0, ev_zero_eq_coeff_zero]
    have h1 : MvPowerSeries.coeff (sum_finsupp_equiv 0 0) (U b) =
        MvPowerSeries.coeff 0 (1 : MvPowerSeries ((Λ ⊕ Fin r) ⊕ (I ⊕ structure_admissible_data)) ℂ) :=
      congrFun (hU b hb).2 0
    have hs0 : sum_finsupp_equiv (0 : Λ ⊕ Fin r →₀ ℕ) (0 : I ⊕ structure_admissible_data →₀ ℕ) = 0 := by simp [sum_finsupp_equiv]
    rw [hs0] at h1
    rw [h1]; simp
  · have complexification_tensor_lift_2 : Tendsto (inverse_sq_list (Λ := Λ) (R := Fin r) (I := I) (structure_admissible_data := structure_admissible_data)) (𝓝 0) (𝓝 0) :=
      integral_tendsto _ (fun x y => by funext k; rcases k with (i | i) | i <;> rfl)
        (fun c x => by funext k; rcases k with (i | i) | i <;> rfl)
    have h_eventually_in_poly := complexification_tensor_lift_2.eventually h_phi_prop
    have hε : 0 < min (min (term_zojbou : ℝ) ((term_zojbou : ℝ) ^ mv_poly_subst_adjoin)) (δ : ℝ) := by
      have : (0 : ℝ) < term_zojbou := by exact_mod_cast mv_poly_subst
      have : (0 : ℝ) < δ := by exact_mod_cast hδ
      positivity
    filter_upwards [h_eventually_in_poly, eventually_for_large_C0 (E := (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (structure_admissible_data → ℂ)) _ hε]
      with w hw1 exists_lift_with_decomposition hrel
    rcases w with ⟨a, l, t, ν⟩
    have n1 : ‖a‖ ≤ ‖(a, l, t, ν)‖ := norm_fst_le (a, l, t, ν)
    have shift_two : ‖l‖ ≤ ‖(a, l, t, ν)‖ := (norm_fst_le (l, t, ν)).trans (norm_snd_le (a, l, t, ν))
    have degree_triple : ‖t‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_fst_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have square_cubic_bound : ‖ν‖ ≤ ‖(a, l, t, ν)‖ :=
      ((norm_snd_le (t, ν)).trans (norm_snd_le (l, t, ν))).trans (norm_snd_le (a, l, t, ν))
    have hm1 : ‖(a, l, t, ν)‖ < term_zojbou :=
      lt_of_lt_of_le exists_lift_with_decomposition ((min_le_left _ _).trans (min_le_left _ _))
    have exponential_inverse_for_level_two : ‖(a, l, t, ν)‖ < (term_zojbou : ℝ) ^ mv_poly_subst_adjoin :=
      lt_of_lt_of_le exists_lift_with_decomposition ((min_le_left _ _).trans (min_le_right _ _))
    have m_ge_three : ‖(a, l, t, ν)‖ < δ := lt_of_lt_of_le exists_lift_with_decomposition (min_le_right _ _)
    have z_sub_x_ne_zero := heval (Sum.elim a t) l ν
      (fun k => by
        rcases k with i | i
        · exact lt_of_le_of_lt ((norm_le_pi_norm a i).trans n1) hm1
        · exact lt_of_le_of_lt ((norm_le_pi_norm t i).trans degree_triple) hm1)
      (fun j => lt_of_le_of_lt ((norm_le_pi_norm ν j).trans square_cubic_bound) hm1)
      (fun i => ((norm_le_pi_norm l i).trans shift_two).trans exponential_inverse_for_level_two.le)
      (fun i => by rw [← mono_equals_monomial_product, ← mono_equals_monomial_product]; exact hrel i)
    have sym_index_var : ∀ k, ‖restrict_upper (a, l, t, ν) k‖ ≤ ((fun _ => δ) k : ℝ) := by
      intro k; rcases k with (i | i) | (i | i)
      · exact ((norm_le_pi_norm a i).trans n1).trans m_ge_three.le
      · exact ((norm_le_pi_norm l i).trans shift_two).trans m_ge_three.le
      · exact ((norm_le_pi_norm t i).trans degree_triple).trans m_ge_three.le
      · exact ((norm_le_pi_norm ν i).trans square_cubic_bound).trans m_ge_three.le
    have h_aeval_decompose : ev Ψ (restrict_upper (a, l, t, ν)) = ev h_obtain_6 (Sum.elim (Sum.elim a t) (Sum.elim l ν)) := by
      rw [hΨ, h_analytic_bound_2.2.2]
      congr 1
      funext k; rcases k with (i | i) | (i | i) <;> rfl
    have eval_expansion : ev Ψ (restrict_upper (a, l, t, ν)) = ∑ b ∈ A, ev (slice Ψ b) (Sum.elim a l) *
        monomial_product_monomial_span_quadratic_relation (Sum.elim t ν) b * ev (U b) (restrict_upper (a, l, t, ν)) := by
      conv_lhs => rw [h_frobenius_defect_eq]
      rw [ev_finsum_of_convergent norm_is_seminorm_3 is_hom sym_index_var A (fun b => embed_no_x_vars (X := I ⊕ structure_admissible_data) (slice Ψ b) * monomial_from_finsupp b * U b)
        h_convergent]
      refine Finset.sum_congr rfl fun b hb => ?_
      beta_reduce
      rw [(evaluation_properties_at_convergent_point is_hom sym_index_var (mul_mem_ball_of_convergent submultiplicative_hyp (h_convergent_at_weight b) (h_monomial_convergent b)) (h_dep_2 b hb)).2.2.2.1,
        (evaluation_properties_at_convergent_point is_hom sym_index_var (h_convergent_at_weight b) (h_monomial_convergent b)).2.2.2.1]
      congr 2
      · exact h_analytic_bound_2.2.1 (Λ ⊕ Fin r) (I ⊕ structure_admissible_data) (slice Ψ b) (Sum.elim a l) (Sum.elim t ν)
      · exact ev_of_monomial_eq_monomial_eval b (Sum.elim a l) (Sum.elim t ν)
    show Φ (a, t, ν) = _
    rw [Finset.sum_map]
    have w_j_eq_val : Φ (a, t, ν) = ev h_first_component_8 (Sum.elim (Sum.elim a t) ν) := hw1
    rw [w_j_eq_val, ← z_sub_x_ne_zero, ← h_aeval_decompose, eval_expansion]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, mono_sum_elim_mul]
    ring

end

end ideal_geometry_conjectures.B.analytic_evaluation_convergence

namespace ideal_geometry_conjectures.B

theorem namespace_b_main_theorem : ideal_geometry_conjectures.B.gl_final_implication := by
  intro norm_is_seminorm_3 submultiplicative_hyp span_membership intro_param is_hom h_analytic_6 h_eval_injective h_analytic_deriv norm_slice_decomp intro_vars h_analytic_bound_2 h_intro_var_39 h_intro_var_50 weierstrass_prep_refinement h_last_intro h_intro_65 h_p_adic_completion h_valuation_lift
    auxiliary_hypothesis h_28
  exact ⟨analytic_evaluation_convergence.weierstrass_preparation_main norm_is_seminorm_3 submultiplicative_hyp span_membership is_hom h_analytic_6 h_eval_injective weierstrass_prep_refinement,
    analytic_evaluation_convergence.analytic_division_monomial_main norm_is_seminorm_3 submultiplicative_hyp span_membership is_hom h_analytic_6 norm_slice_decomp h_analytic_bound_2 h_p_adic_completion h_valuation_lift,
    analytic_evaluation_convergence.analytic_approximation_bound_from_six_hypotheses norm_is_seminorm_3 span_membership is_hom h_analytic_6 h_analytic_deriv norm_slice_decomp h_analytic_bound_2, analytic_evaluation_convergence.rank_deficient_implies_analytic_curve_selection auxiliary_hypothesis, h_28⟩

end ideal_geometry_conjectures.B
