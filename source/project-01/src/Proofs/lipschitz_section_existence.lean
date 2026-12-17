import Proofs.manifold_chart_structure
import Proofs.bounded_lipschitz_estimates

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open MeasureTheory

theorem bounded_linear_approximation.one_2 (c₀ : extended_hypotheses_spectral_sl2_analytic_3) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : clifford_module_structure n V}
    {Z : compact_riemannian_manifold_data n} (K : cone_data_transcendence_cone_existence G Z) {c : refined_local_solution_data n Z.M} {A : Set (E n)} {χ κ : E n → ℝ} {ε : ℝ} (sum_is_type_fn : smooth_chart_with_positive_determinant c) (sub : A ⊆ c.target)
    (t : compact_support_smooth A χ) (hκ : mollifier_structure_spectral_sl2_analytic κ) (ε0 : 0 < ε) : ∃ (T : E n → K.S →L[ℂ] V) (C D : ℝ), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ u y y', ‖T y u - T y' u‖ ≤ C * ‖u‖ * dist y y') ∧ ∀ u (B : ℝ), 0 ≤ B → (∀ y ∈ A, ‖T y u‖ ≤ B) →
        ∃ s, K.ι s = comp_linear_map_distrib G c (fun y => χ y • 1) (mollified_function_spectral_sl2_analytic κ ε) (fun y => χ y • 1) (K.ι u) ∧ ‖s‖ ≤ D * B := by
  obtain ⟨-, -, r1, r2⟩ := c₀.D2 n V G Z
  obtain ⟨C₁, p₁, h₁⟩ := (c₀.quadratic_form_bounds_and_norm_estimates n V G Z K).2.2.1 c A sum_is_type_fn t.1 sub
  obtain ⟨C₂, h₂⟩ := (c₀.E6 n V G κ hκ).2 ε ε0
  obtain ⟨_, h₃⟩ := c₀.valuation_integrality_spectral.2 n V G κ hκ
  obtain ⟨M, hM⟩ := t.1.exists_bound_of_continuousOn t.2.1.continuous.continuousOn
  have d := fun u => fun y hy => ((r1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c sum_is_type_fn y hy).1
  have fin_measurable : ∀ u, compact_support_smooth A fun y => χ y • G.rep (K.ι u) c y := fun u =>
    (c₀.symmetric_maps_and_von_mangoldt_structure.2 n V A c.target _ t.1 c.open_target sub fun y hy => (d u y hy).contDiffWithinAt).2 ℝ V
      (ContinuousLinearMap.lsmul ℝ ℝ) χ t
  have torus_section : ∀ u, C₂ * sum_type_cardinality_bound (fun y => χ y • G.rep (K.ι u) c y) ≤ |C₂| * Real.sqrt (M ^ 2 * C₁) * ‖u‖ := fun u => by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (bounded_linear_approximation.step_indicator_diff_orthogonal_pair_lattice_steps t.1 t.2.2 hM (fun y hy => (d u y (sub hy)).continuousAt.norm.continuousWithinAt)
      (fun _ _ => le_rfl) p₁ (norm_nonneg u) (h₁ u).1) (Real.sqrt_nonneg _) (abs_nonneg _)
  choose T hT using fun y => bounded_linear_approximation.contDiff_comp_continuous_linear (fun u => mollified_function_spectral_sl2_analytic κ ε (fun y => χ y • G.rep (K.ι u) c y) y) (fun a u u' => by
    refine Eq.trans (congrArg (mollified_function_spectral_sl2_analytic κ ε · y) (funext fun z => ?_))
      (congrFun ((h₃ ε ε0 A _ (fin_measurable u)).2.2.2.2.2.2.2 A _ a (fin_measurable u')).1 y)
    simp only [clifford_module_structure.rep, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (χ z) a])
    fun u => ((h₂ A _ (fin_measurable u)).2 y).1.trans (torus_section u)
  refine ⟨T, _, C₁ * Real.sqrt (M ^ 2 * volume.real A), mul_nonneg (abs_nonneg C₂) (Real.sqrt_nonneg (M ^ 2 * C₁)),
    mul_nonneg p₁ (Real.sqrt_nonneg _), fun u y y' => ?_, fun u B e_base_sequence hB => ?_⟩
  · rw [hT, hT]
    exact bounded_linear_approximation.realized_L_lipschitz (h₃ ε ε0 A _ (fin_measurable u)).1.2.1 (fun z => ((h₂ A _ (fin_measurable u)).2 z).2.trans (torus_section u)) y y'
  · have tg : compact_support_smooth A fun y => χ y • mollified_function_spectral_sl2_analytic κ ε (fun y => χ y • G.rep (K.ι u) c y) y :=
      ⟨t.1, t.2.1.smul (h₃ ε ε0 A _ (fin_measurable u)).1.2.1, fun y hy => by simp only [t.2.2 y hy, zero_smul]⟩
    obtain ⟨s, hs⟩ := (K.range _).2 (r2 c A _ sum_is_type_fn sub tg).1
    refine ⟨s, hs, ((h₁ s).2 _ tg hs).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bounded_linear_approximation.step_indicator_diff_orthogonal_pair_lattice_steps t.1 t.2.2 hM continuousOn_const (fun y hy => (congrArg norm (hT y u)).ge.trans (hB y hy))
      measureReal_nonneg e_base_sequence (bounded_linear_approximation.const_nat_is_pred A B)) p₁

theorem extended_hypotheses_to_approximate_finite_rank : extended_hypotheses_spectral_sl2_analytic_3 → approximate_finite_rank_property := by
  intro c₀ n V _ _ _ G Z K m c A χ κ J hp hκ left_kernel_of_one_minus_eps k δ δ0
  choose T C D C0 norm_quotient_bound realized_L_lipschitz h using fun l => bounded_linear_approximation.one_2 c₀ K ((c₀.D1 n Z).1 _ (hp.c_prime_is_valid l)).1 (hp.sub l) (hp.test l) hκ
    (Nat.one_div_pos_of_nat (n := k))
  refine bounded_linear_approximation.multivariate_eval (fun l => (hp.test l).1) T C0 realized_L_lipschitz (p := fun u => ‖J k u‖) (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => norm_quotient_bound l)
    (fun u B e_base_sequence hB => ?_) δ0
  choose s hs b using fun l => h l u B e_base_sequence (hB l)
  have e : J k u = ∑ l, s l := K.inj (by rw [left_kernel_of_one_minus_eps, map_sum]; exact Finset.sum_congr rfl fun l _ => (hs l).symm)
  rw [e, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun l _ => b l

end ideal_saturation_main_theorems.spectral_sl2_analytic
