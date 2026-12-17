import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.module_map_composition
import Proofs.closed_subgroup_scalar

namespace transcendence_period_bounds.B.G

open Filter Topology
variable {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E']

theorem trivial_fiber_of_countable_subgroup [NormedSpace ℝ E'] {S : AddSubgroup (E × E')} (n : {b | (0, b) ∈ S}.Countable)
    {b : E'} (h : ∀ s : ℝ, (0, s • b) ∈ S) : b = 0 := by
  by_contra h0
  exact Set.not_countable_univ (α := ℝ) (n.preimage_of_injOn (f := fun s : ℝ => s • b)
    (smul_left_injective ℝ h0).injOn |>.mono fun s _ => h s)

theorem compact_selection_from_closed_subgroup [NormedSpace ℝ E] [NormedSpace ℝ E'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {S : AddSubgroup (E × E')} (c : IsClosed (S : Set (E × E'))) {C : Set E'} (k : IsCompact C)
    (o : ∀ a, ∃ b ∈ C, (a, b) ∈ S) (n : {b | (0, b) ∈ S}.Countable) (a : E) :
    ∃ b, ∀ s : ℝ, s • (a, b) ∈ S := by
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, fun s => by rw [Prod.mk_zero_zero, smul_zero]; exact S.zero_mem⟩
  have t0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • a) atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  choose b₀ ceiling_quotient_formula degree_formula_local_embedding_approximation using fun n : ℕ => o ((1 / ((n : ℝ) + 1)) • a)
  obtain ⟨y, -, φ, hφ, product_le_exponential⟩ := k.tendsto_subseq ceiling_quotient_formula
  have card_le_two_pow_threshold : ((0 : E), y) ∈ S := c.mem_of_tendsto
    ((t0.comp hφ.tendsto_atTop).prodMk_nhds product_le_exponential) (Eventually.of_forall fun n => degree_formula_local_embedding_approximation _)
  let g : ℕ → E × E' := fun n => ((1 / ((φ n : ℝ) + 1)) • a, b₀ (φ n) - y)
  have g1 (n) : g n ∈ S := by simpa [g] using S.sub_mem (degree_formula_local_embedding_approximation (φ n)) card_le_two_pow_threshold
  have g2 : Tendsto g atTop (𝓝 0) :=
    (t0.comp hφ.tendsto_atTop).prodMk_nhds (tendsto_sub_nhds_zero_iff.2 product_le_exponential)
  have eta2_over_eta3_cubed (n) : g n ≠ 0 := fun e =>
    smul_ne_zero (by positivity : 1 / ((φ n : ℝ) + 1) ≠ 0) a0 (congrArg Prod.fst e)
  have := FiniteDimensional.proper_real (E × E')
  have hK : IsCompact (Metric.sphere (0 : E × E') 1 ∩ Prod.fst ⁻¹' (Submodule.span ℝ {a})) :=
    (isCompact_sphere _ _).inter_right
      ((Submodule.closed_of_finiteDimensional _).preimage continuous_fst)
  obtain ⟨w, ⟨period_matrix_col0, between_points_inequality⟩, ψ, hψ, hw⟩ := hK.tendsto_subseq (x := fun n => ‖g n‖⁻¹ • g n) fun n =>
    ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (eta2_over_eta3_cubed n)), Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))⟩
  have key := transcendence_period_bounds.Y.closed_subgroup_scalar_limit c (fun n => g1 (ψ n)) (fun n => norm_pos_iff.2 (eta2_over_eta3_cubed (ψ n)))
    (tendsto_zero_iff_norm_tendsto_zero.1 (g2.comp hψ.tendsto_atTop)) hw
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 between_points_inequality
  have t1 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    have : w.2 = 0 := trivial_fiber_of_countable_subgroup n fun s => by
      have := key s
      rwa [← Prod.mk.eta (p := w), ← ht, Prod.smul_mk, smul_zero] at this
    rw [show w = 0 from Prod.ext ht.symm this] at period_matrix_col0
    simp at period_matrix_col0
  refine ⟨t⁻¹ • w.2, fun s => ?_⟩
  have := key (s * t⁻¹)
  rwa [mul_smul, ← Prod.mk.eta (p := w), ← ht, Prod.smul_mk t⁻¹, inv_smul_smul₀ t1] at this

theorem linear_selection_from_closed_subgroup [NormedSpace ℝ E] [NormedSpace ℝ E'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {S : AddSubgroup (E × E')} (c : IsClosed (S : Set (E × E'))) {C : Set E'} (k : IsCompact C)
    (o : ∀ a, ∃ b ∈ C, (a, b) ∈ S) (n : {b | (0, b) ∈ S}.Countable) :
    ∃ L : E →ₗ[ℝ] E', ∀ a, (a, L a) ∈ S := by
  choose T hT using compact_selection_from_closed_subgroup c k o n
  have valuation_subalgebra_well_defined (a b) (h : ∀ s : ℝ, s • (a, b) ∈ S) : T a = b :=
    sub_eq_zero.1 (trivial_fiber_of_countable_subgroup n fun s => by
      simpa [smul_sub] using S.sub_mem (hT a s) (h s))
  refine ⟨⟨⟨T, fun a b => valuation_subalgebra_well_defined _ _ fun s => ?_⟩, fun t a => valuation_subalgebra_well_defined _ _ fun s => ?_⟩, fun a => ?_⟩
  · simpa [smul_add] using S.add_mem (hT a s) (hT b s)
  · simpa [mul_smul] using hT a (s * t)
  · have := hT a 1
    rwa [one_smul] at this

theorem analytic_zero_set_real_implies_complex {f : ℂ → ℂ} {r : ℝ} (poly_f : 0 < r) (h : AnalyticOnNhd ℂ f (Metric.ball 0 r))
    (z : ∀ t : ℝ, |t| < r → f t = 0) : ∀ s ∈ Metric.ball (0 : ℂ) r, f s = 0 := by
  refine h.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self poly_f) ?_
  have t : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x hx => by simpa using hx⟩
  refine t.frequently (Eventually.frequently (Eventually.filter_mono nhdsWithin_le_nhds ?_))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) poly_f] with x hx
  exact z x (by simpa using hx)

theorem analytic_vanishing_near_real_embedding {F : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ F 0)
    (z : ∀ᶠ p : ℝ × ℝ in 𝓝 0, F (p.1, p.2) = 0) : ∀ᶠ p in 𝓝 0, F p = 0 := by
  obtain ⟨r₁, a₁, h₁⟩ := Metric.eventually_nhds_iff_ball.1 h.eventually_analyticAt
  obtain ⟨r₂, a₂, h₂⟩ := Metric.eventually_nhds_iff_ball.1 z
  have poly_f : 0 < min r₁ r₂ := lt_min a₁ a₂
  have cone_eval_polynomial_analytic (s t : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) (min r₁ r₂)) (ht : t ∈ Metric.ball (0 : ℂ) (min r₁ r₂)) :
      AnalyticAt ℂ F (s, t) := h₁ _ (by
    rw [mem_ball_zero_iff] at hs ht ⊢
    exact max_lt (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) poly_f] with p hp
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, ← mem_ball_zero_iff, ← mem_ball_zero_iff] at hp
  refine analytic_zero_set_real_implies_complex (f := fun s => F (s, p.2)) poly_f
    (fun s hs => (cone_eval_polynomial_analytic s p.2 hs hp.2).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
    (fun s hs => ?_) p.1 hp.1
  refine analytic_zero_set_real_implies_complex (f := fun t => F (s, t)) poly_f
    (fun t ht => (cone_eval_polynomial_analytic s t (by simpa using hs) ht).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
    (fun t ht => h₂ (s, t) ?_) p.2 hp.2
  rw [mem_ball_zero_iff]
  exact max_lt (hs.trans_le (min_le_right _ _)) (ht.trans_le (min_le_right _ _))

theorem analytic_system_linear_matrix {I ν J : Type} [Fintype I] [Fintype ν] [Finite J] (L : (I → ℂ) →ₗ[ℝ] ν → ℂ)
    {Φ : J → (I → ℂ) × (ν → ℂ) → ℂ} {a : I → ℂ} (h : ∀ j, AnalyticAt ℂ (Φ j) (a, L a))
    (z : ∀ᶠ x in 𝓝 a, ∀ j, Φ j (x, L x) = 0) {U : Set (ν → ℂ)} (u : U ∈ 𝓝 (L a))
    (n : {b ∈ U | ∀ j, Φ j (a, b) = 0}.Countable) : ∃ M : Matrix ν I ℂ, ∀ x, L x = M.mulVec x := by
  classical
  have hI (x : I → ℂ) : L (Complex.I • x) = Complex.I • L x := by
    let β : ℂ × ℂ → (I → ℂ) × (ν → ℂ) := fun p =>
      (a + p.1 • x + p.2 • Complex.I • x, L a + p.1 • L x + p.2 • L (Complex.I • x))
    have fin_basis_adjoin : AnalyticAt ℂ β 0 := by
      refine AnalyticAt.prod ?_ ?_ <;>
      exact (analyticAt_const.add (analyticAt_fst.smul analyticAt_const)).add
        (analyticAt_snd.smul analyticAt_const)
    have h_beta_3 : β 0 = (a, L a) := by simp [β]
    have t : Tendsto (fun p : ℝ × ℝ => a + p.1 • x + p.2 • Complex.I • x) (𝓝 0) (𝓝 a) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have e (j) : ∀ᶠ p in 𝓝 0, Φ j (β p) = 0 :=
      analytic_vanishing_near_real_embedding (F := fun p => Φ j (β p)) ((h j).comp_of_eq fin_basis_adjoin h_beta_3) ((t.eventually z).mono fun p hp => by
        have := hp j
        rw [map_add, map_add, map_smul, map_smul] at this
        simpa only [β, Complex.coe_smul] using this)
    have t₂ : Tendsto (fun s : ℂ => (s, Complex.I * s)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    let w := L x + Complex.I • L (Complex.I • x)
    have t₃ : Tendsto (fun s : ℂ => L a + s • w) (𝓝 0) (𝓝 (L a)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have u_2 (s : ℂ) : β (s, Complex.I * s) = (a, L a + s • w) := by
      refine Prod.ext ?_ ?_
      · change a + s • x + (Complex.I * s) • Complex.I • x = a
        rw [smul_smul, mul_right_comm, Complex.I_mul_I, neg_one_mul, neg_smul, add_neg_cancel_right]
      · change L a + s • L x + (Complex.I * s) • L (Complex.I • x) = L a + s • w
        simp only [w, smul_add, smul_smul, add_assoc, mul_comm]
    have e₂ : (fun s : ℂ => L a + s • w) ⁻¹' {b ∈ U | ∀ j, Φ j (a, b) = 0} ∈ 𝓝 0 := by
      filter_upwards [t₃.eventually u, t₂.eventually (eventually_all.2 e)] with s h₁ h₂
      exact ⟨h₁, fun j => u_2 s ▸ h₂ j⟩
    have kronecker_delta_index : w = 0 := by
      by_contra kronecker_delta_index
      have c := n.preimage_of_injOn (f := fun s : ℂ => L a + s • w)
        ((add_right_injective _).comp (smul_left_injective ℂ kronecker_delta_index)).injOn
      obtain ⟨s, h₁, h₂⟩ := (c.dense_compl ℝ).inter_nhds_nonempty e₂
      exact h₁ h₂
    have := congrArg (Complex.I • ·) kronecker_delta_index
    simp only [w, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at this
    exact (add_neg_eq_zero.1 this).symm
  have k : ∀ {κ : Type} (c : ℂ) (z : κ → ℂ), c • z = c.re • z + c.im • Complex.I • z := fun c z => by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  refine ⟨LinearMap.toMatrix' ⟨L.toAddHom, fun c z => ?_⟩, fun z => by
    rw [LinearMap.toMatrix'_mulVec]; rfl⟩
  change L (c • z) = c • L z
  rw [k c z, k c (L z), map_add, map_smul, map_smul, hI]

end transcendence_period_bounds.B.G
