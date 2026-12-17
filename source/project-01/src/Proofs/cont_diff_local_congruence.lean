import Proofs.manifold_chart_structure

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

namespace second_deriv_exists_at
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

theorem respects_aeq {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.vec_val_eq_is_prop f y = G.vec_val_eq_is_prop g y := by
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, primrec_list_int_get, power_basis_from_adjoin, h.fderiv_eq]

theorem cont_diff_local_zero (y : E n) : G.vec_val_eq_is_prop (fun _ => 0) y = 0 := by
  simp [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, primrec_list_int_get, power_basis_from_adjoin]

theorem of_target {M : Type} [TopologicalSpace M] (c : refined_local_solution_data n M) {x : M} (hx : x ∈ c.source) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ U := by
  have h1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have h2 : U ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  exact (show ∀ᶠ z in 𝓝 (c x), z ∈ c.target from c.open_target.mem_nhds (c.map_source hx)).and (h1 h2)

end second_deriv_exists_at

open second_deriv_exists_at in
theorem theorem_implication : base_hypotheses_spectral_sl2_analytic_3 → smooth_and_lifting_property → rep_bundle_conditions := by
  intro l hC n V _ _ _ G Z
  obtain ⟨g1, g2, -⟩ := l.G2 n V G
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, -⟩ := hC n Z
  have eta2_over_eta3_cubed : ∀ A B v, G.Γ B (G.Γ A v) = G.Γ (A ∘L B) v := fun A B v => by rw [g2]; rfl
  have analytic_zeta_polynomial_dependence_result : ∀ v, G.Γ (ContinuousLinearMap.id ℝ (E n)) v = v := fun v => by rw [g1]; rfl
  have sum_is_type_fn : ∀ x : Z.M, smooth_chart_with_positive_determinant (chartAt (E n) x) := fun x => (c1 _ (Z.c_prime_is_valid x)).1
  have b : ∀ (u : Z.M → V) x (c : refined_local_solution_data n Z.M), smooth_chart_with_positive_determinant c → x ∈ c.source → u x = G.Γ (continuous_linear_map c (c x)) (G.rep u c (c x)) := by
    intro u x c hc hx
    rw [clifford_module_structure.rep, eta2_over_eta3_cubed, (matrix_divisibility_implies_subspace_preservation c hc _ (c.map_source hx)).1, analytic_zeta_polynomial_dependence_result, c.left_inv hx]
  have t : ∀ (u : Z.M → V) x (c c' : refined_local_solution_data n Z.M), smooth_chart_with_positive_determinant c → x ∈ c.source → smooth_chart_with_positive_determinant c' → x ∈ c'.source →
      G.rep u c (c x) = G.Γ (sqrt_eight_lambda_eta c c' (c x)) (G.rep u c' (c' x)) := by
    intro u x c c' hc hx hc' hx'
    rw [clifford_module_structure.rep, clifford_module_structure.rep, eta2_over_eta3_cubed, (four_element_fin_vector c c' hc hc' x ⟨hx, hx'⟩).2.2.1, c.left_inv hx, c'.left_inv hx']
  have fin_measurable : ∀ (u : Z.M → V) x (c c' : refined_local_solution_data n Z.M), smooth_chart_with_positive_determinant c → x ∈ c.source → smooth_chart_with_positive_determinant c' → x ∈ c'.source →
      ContDiffAt ℝ ∞ (G.rep u c') (c' x) → ContDiffAt ℝ ∞ (G.rep u c) (c x) ∧
        G.vec_val_eq_is_prop (G.rep u c) (c x) = G.Γ (sqrt_eight_lambda_eta c c' (c x)) (G.vec_val_eq_is_prop (G.rep u c') (c' x)) := by
    intro u x c c' hc hx hc' hx' h
    have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hx)
    have e : G.rep u c =ᶠ[𝓝 (c x)] fun z => G.Γ (fderiv ℝ (c' ∘ c.symm) z) (G.rep u c' ((c' ∘ c.symm) z)) := by
      filter_upwards [of_target c hx (c'.open_source.mem_nhds hx')] with z hz
      have := t u (c.symm z) c c' hc (c.map_target hz.1) hc' hz.2
      rw [c.right_inv hz.1] at this
      exact this
    obtain ⟨h1, h2⟩ := l.E2 n V G (G.rep u c') (c' ∘ c.symm) (c x) (four_element_fin_vector c c' hc hc' x ⟨hx, hx'⟩).1 (by rw [e0]; exact h)
    refine ⟨h1.congr_of_eventuallyEq e, ?_⟩
    rw [respects_aeq G e, h2, e0]
    rfl
  have all : ∀ u : Z.M → V, (∀ x, ∃ c, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) →
      ∀ c, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.rep u c) y := by
    intro u h c hc y hy
    obtain ⟨c', hc', hx', h'⟩ := h (c.symm y)
    have := (fin_measurable u _ c c' hc (c.map_target hy) hc' hx' h').1
    rwa [c.right_inv hy] at this
  have two : ∀ u : Z.M → V, (∀ x, ∃ c, smooth_chart_with_positive_determinant c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → locally_smooth_on_charts (G.rep u) := by
    intro u h x
    refine ⟨chartAt (E n) x, Z.c_prime_is_valid x, mem_chart_source _ x, ?_⟩
    filter_upwards [of_target _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact all u h _ (sum_is_type_fn x) z hz.1
  have three : ∀ u : Z.M → V, locally_smooth_on_charts (G.rep u) → ∀ c, smooth_chart_with_positive_determinant c → ∀ y ∈ c.target,
      ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.matrix_fderiv u) c y = G.vec_val_eq_is_prop (G.rep u c) y := by
    intro u h c hc y hy
    have ha := all u fun x => by
      obtain ⟨c', h1, h2, h3⟩ := h x
      exact ⟨c', (c1 c' h1).1, h2, h3.self_of_nhds⟩
    refine ⟨ha c hc y hy, ?_⟩
    have := (fin_measurable u (c.symm y) c _ hc (c.map_target hy) (sum_is_type_fn _) (mem_chart_source _ _)
      (ha _ (sum_is_type_fn _) _ (mem_chart_target _ _))).2
    rw [c.right_inv hy] at this
    rw [this]
    rfl
  refine ⟨fun u x => ⟨?_, fun c hc hx => ⟨b u x c hc hx, fun c' hc' hx' => t u x c c' hc hx hc' hx'⟩⟩, two,
    fun u h => ⟨two _ fun x => ⟨chartAt (E n) x, sum_is_type_fn x, mem_chart_source _ x, ?_⟩, three u h⟩, fun c K f hc hK hf => ?_⟩
  · rw [clifford_module_structure.rep, (c2 x).1, analytic_zeta_polynomial_dependence_result, (chartAt (E n) x).left_inv (mem_chart_source _ x)]
  · obtain ⟨h1, h2, -⟩ := l.weighted_finsupp_sum_def n V G _ _ (three u h _ (sum_is_type_fn x) _ (mem_chart_target _ x)).1
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [of_target _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact (three u h _ (sum_is_type_fn x) z hz.1).2
  · have r : ∀ y ∈ c.target, G.rep (G.ext c f) c y = f y := by
      intro y hy
      rw [clifford_module_structure.rep, clifford_module_structure.ext, Set.indicator_of_mem (c.map_target hy), c.right_inv hy, eta2_over_eta3_cubed, (matrix_divisibility_implies_subspace_preservation c hc y hy).2.1, analytic_zeta_polynomial_dependence_result]
    have r' : ∀ x ∈ c.source, G.rep (G.ext c f) c =ᶠ[𝓝 (c x)] f := fun x hx => by
      filter_upwards [of_target c hx univ_mem] with z hz
      exact r z hz.1
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (c.symm '' K) := (hf.1.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
    have z : ∀ x ∉ c.source, G.rep (G.ext c f) (chartAt (E n) x) =ᶠ[𝓝 (chartAt (E n) x x)] fun _ => 0 := by
      intro x hx
      have hx' : (c.symm '' K)ᶜ ∈ 𝓝 x := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isOpen_compl.mem_nhds <| by
        rintro ⟨y, hy, rfl⟩
        exact hx (c.map_target (hK hy))
      filter_upwards [of_target _ (mem_chart_source (E n) x) hx'] with w hw
      have : G.ext c f ((chartAt (E n) x).symm w) = 0 := by
        by_cases hs : (chartAt (E n) x).symm w ∈ c.source
        · rw [clifford_module_structure.ext, Set.indicator_of_mem hs, hf.2.2 _ fun hk => hw.2 ⟨_, hk, c.left_inv hs⟩, map_zero]
        · rw [clifford_module_structure.ext, Set.indicator_of_notMem hs]
      rw [clifford_module_structure.rep, this, map_zero]
    have val_le_sup : locally_smooth_on_charts (G.rep (G.ext c f)) := two _ fun x => by
      by_cases hx : x ∈ c.source
      · exact ⟨c, hc, hx, hf.2.1.contDiffAt.congr_of_eventuallyEq (r' x hx)⟩
      · exact ⟨_, sum_is_type_fn x, mem_chart_source _ x, contDiffAt_const.congr_of_eventuallyEq (z x hx)⟩
    refine ⟨val_le_sup, r, funext fun x => ?_⟩
    by_cases hx : x ∈ c.source
    · rw [b (G.matrix_fderiv (G.ext c f)) x c hc hx, (three _ val_le_sup c hc _ (c.map_source hx)).2, respects_aeq G (r' x hx), clifford_module_structure.ext,
        Set.indicator_of_mem hx]
    · rw [clifford_module_structure.matrix_fderiv, respects_aeq G (z x hx), cont_diff_local_zero, clifford_module_structure.ext, Set.indicator_of_notMem hx]

end ideal_saturation_main_theorems.spectral_sl2_analytic
