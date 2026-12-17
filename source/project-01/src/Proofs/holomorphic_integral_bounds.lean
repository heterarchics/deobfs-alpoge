import Proofs.weighted_approximation_bounds_3
import Proofs.lintegral_smoothness_bounds

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology bounded_height_framework_2.main_multivariable_approximation
open scoped ContDiff

namespace ideal_saturation_main_theorems

namespace lintegral_smoothness_bounds
variable {n : ℕ}

theorem squared_norm_nonnegative (v : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_vector v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tag_of (L : second_derivative_axioms) {l : ℝ} (hl : 1 ≤ l) (y : complex_vector_main_multivariable_approximation n) (q v : complex_vector_main_multivariable_approximation (n + 1)) : squared_norm_vector (T n v) ≤
    (1 + squared_norm_vector (T n q - y)) ^ 2 * quadratic_defect (fun q : complex_vector_main_multivariable_approximation (n + 1) => l * Real.log (1 + squared_norm_vector (T n q - y))) q v := by
  have c2 : ∀ z, ContDiffAt ℝ 2 (squared_norm_vector : complex_vector_main_multivariable_approximation n → ℝ) z := fun z => (cont_diff_sum_sq_norm.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨d0, d1, d2⟩ := theta_ratio_nonneg_valuation l (squared_norm_nonnegative (T n q - y))
  have e := L.2.1 _ _ ((fun x => l * Real.log (1 + x)) ∘ (squared_norm_vector : complex_vector_main_multivariable_approximation n → ℝ)) (fun q => T n q - y) q v (d0.comp _ (c2 _))
    (((T n).analyticAt q).fun_sub analyticAt_const)
  have f : fderiv ℂ (fun q => T n q - y) q = T n := ((T n).hasFDerivAt.sub_const y).fderiv
  have e' := L.2.2.1 _ (fun x => l * Real.log (1 + x)) squared_norm_vector (T n q - y) (T n v) (c2 _) d0
  rw [d1, d2, (L.2.2.2 n _ _).1, (L.2.2.2 n _ _).2] at e'
  rw [f] at e
  exact (le_of_le_default hl (squared_norm_nonnegative _) (squared_norm_nonnegative _) (cauchy_schwarz_conj_dot _ _)).trans_eq (congrArg ((1 + squared_norm_vector (T n q - y)) ^ 2 * ·) (e.trans e').symm)

theorem partition_log_bound (P : equiv_two_solution_concepts) {Ω : Set (complex_vector_main_multivariable_approximation (n + 1))} (o : IsOpen Ω) {W : complex_vector_main_multivariable_approximation (n + 1) → ℝ}
    (h : ∀ q ∈ Ω, ∃ U w, IsOpen U ∧ T n q ∈ U ∧ usc_locally_bounded_below U w ∧ viscosity_subsolution U w ∧ W =ᶠ[𝓝 q] w ∘ T n) : subharmonic_on_domain Ω W := by
  have c := (T n).continuous
  have lift : ∀ U w, usc_locally_bounded_below U w → usc_locally_bounded_below (T n ⁻¹' U) (w ∘ T n) := fun U w k =>
    ⟨usc_on_composition k.1 c, fun q m => (k.2 _ m).imp fun b e => c.continuousAt.eventually e⟩
  have wt : usc_locally_bounded_below Ω W := by
    refine ⟨usc_on_local_agreement fun q m => ?_, fun q m => ?_⟩ <;> obtain ⟨U, w, C_r2_times_combined_plus_T_pow, mU, k, -, e⟩ := h q m
    · exact ⟨_, (C_r2_times_combined_plus_T_pow.preimage c).mem_nhds mU, _, (lift U w k).1, e⟩
    · exact ((lift U w k).2 q mU).imp fun b p => (p.and e).mono fun _ u => u.1.trans_eq u.2.symm
  refine (P _ Ω W o wt).1 fun q m ψ s max_valuation v => ?_
  obtain ⟨U, w, C_r2_times_combined_plus_T_pow, mU, k, s_component_2, e⟩ := h q m
  have p' : subharmonic_on_domain (T n ⁻¹' U) (w ∘ T n) := ⟨lift U w k, fun y v H => by
    have := ((P _ U w C_r2_times_combined_plus_T_pow k).1 s_component_2).2 (T n y) (T n v) fun ζ m => by simpa only [mem_preimage, map_add, map_smul] using H ζ m
    simpa only [Function.comp_apply, map_add, map_smul] using this⟩
  exact (P _ _ _ (C_r2_times_combined_plus_T_pow.preimage c) (lift U w k)).2 p' q mU ψ s (max_valuation.congr (e.mono fun x u => congrArg (· - ψ x) u)) v

theorem step_mean (L : cauchy_integral_torus) {f : ℂ → ℂ} {c : ℂ} {γ e : ℝ} (h_gamma_nonneg : 0 < γ) (e0 : 0 ≤ e) (d : DifferentiableOn ℂ f (ball c √γ)) :
    ENNReal.ofReal (γ * ‖f c‖ ^ 2 * e) ≤ ∫⁻ s in ball c √γ, ENNReal.ofReal (‖f s‖ ^ 2 * e) :=
  field_sum_sq_bound (u := fun s => ‖f s‖ ^ 2) h_gamma_nonneg e0 (((L 1 (ball (fun _ => c) √γ) isOpen_ball).1 (fun z => f (z 0))
    (d.comp (differentiable_apply 0).differentiableOn fun _ m => (pre c (Real.sqrt_pos.2 h_gamma_nonneg)).ge m)).2 _ _ (Real.sqrt_pos.2 h_gamma_nonneg) subset_rfl)

theorem affine_set (L : second_derivative_axioms) {Ω : Set (complex_vector_main_multivariable_approximation (n + 1))} {G : complex_vector_main_multivariable_approximation (n + 1) → ℂ} {F : complex_vector_main_multivariable_approximation (n + 1) → ℝ} {g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n}
    {r l : ℝ} (hl : 1 ≤ l) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ Ω, (T n q ∈ ball y r ∧ G =ᶠ[𝓝 q] g ∘ T n ∧
      F =ᶠ[𝓝 q] fun q => (1 + n * r ^ 2) ^ 2 * squared_norm_vector fun j => complex_holomorphic_derivative g (T n q) (pigeonhole_large_coordinate j)) ∨
        (G =ᶠ[𝓝 q] fun _ => 0) ∧ F =ᶠ[𝓝 q] fun _ => 0) :
    valuation_bound_def Ω G F fun q => l * Real.log (1 + squared_norm_vector (T n q - y)) := by
  refine ⟨fun q m => ?_, (cont_diff_log_one_plus_scaled_dist_sq l y).contDiffOn, fun q m => ?_, fun q m => ?_⟩
  · rcases h q m with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact ((hg.comp cont_diff_T_n).contDiffAt.congr_of_eventuallyEq e).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
  · rcases h q m with ⟨-, -, e⟩ | ⟨-, e⟩
    · have c : Continuous fun ξ => squared_norm_vector fun j => complex_holomorphic_derivative g ξ (pigeonhole_large_coordinate j) := continuous_sum_fderiv_complex_part_sq hg pigeonhole_large_coordinate
      exact ((continuous_const.mul (c.comp (T n).continuous)).continuousAt.congr e.symm).continuousWithinAt
    · exact (continuousAt_const.congr e.symm).continuousWithinAt
  have integral_operator_analytic := fun v => (mul_nonneg_iff_of_pos_left (pow_pos (add_pos_of_pos_of_nonneg one_pos (squared_norm_nonnegative _)) 2)).1
    ((squared_norm_nonnegative _).trans (tag_of L hl y q v))
  rcases h q m with ⟨b, e, f⟩ | ⟨e, f⟩ <;> rw [f.self_of_nhds]
  · refine ⟨mul_nonneg (sq_nonneg _) (squared_norm_nonnegative _), fun v => ⟨integral_operator_analytic v, ?_⟩⟩
    have d : complex_holomorphic_derivative G q v = complex_holomorphic_derivative g (T n q) (T n v) := by rw [complex_holomorphic_derivative, complex_holomorphic_derivative, e.fderiv_eq, fderiv_comp_T_n hg, fderiv_comp_T_n hg, map_smul]
    have a : ‖complex_holomorphic_derivative g (T n q) (T n v)‖ ^ 2 ≤ (squared_norm_vector fun j => complex_holomorphic_derivative g (T n q) (pigeonhole_large_coordinate j)) * squared_norm_vector (T n v) := P_monotone_decreasing _ _
    rw [d]
    refine a.trans ((mul_le_mul_of_nonneg_left ((tag_of L hl y q v).trans (mul_le_mul_of_nonneg_right (mollified_bound b) (integral_operator_analytic v))) (squared_norm_nonnegative _)).trans_eq ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  · refine ⟨le_rfl, fun v => ⟨integral_operator_analytic v, ?_⟩⟩
    rw [complex_holomorphic_derivative, e.fderiv_eq]
    simp

end lintegral_smoothness_bounds
open lintegral_smoothness_bounds

theorem implies_main_result_ideal_saturation_main_theorems : full_assumptions_bundle_extended → local_approximation_bound := by
  classical
  intro z n Z
  obtain ⟨Ω, root, a, substitution_hom, height_data_distance, h1, h2⟩ := z.analytic_continuation_imaginary_axis n Z
  have o := substitution_hom.1
  have c_k_in_T := (T n).continuous
  replace h1 : ∀ q ∈ Ω, (T n q, root q) ∈ Z.matrix_factorization_consequence ∧ ‖q 0 - root q‖ ≤ 1 := h1
  have cr : ∀ q ∈ Ω, ContinuousAt root q := fun q m => height_data_distance.continuousOn.continuousAt (o.mem_nhds m)
  have equiv_centers : ∀ U t, Z.valid_local_branch U t → ∀ q ∈ Ω, T n q ∈ U → root q = t (T n q) → ∀ᶠ q' in 𝓝 q, root q' = t (T n q') :=
    fun U t s q m u e => by
      have k := (z.analytic_solution_set n 0 0 Z Fin.elim0).2.1 _ (h1 q m).1 U t s u e.symm
      have : Tendsto (fun q' => (T n q', root q')) (𝓝 q) (𝓝[Z.matrix_factorization_consequence] (T n q, root q)) := tendsto_nhdsWithin_iff.2
        ⟨c_k_in_T.continuousAt.prodMk (cr q m), eventually_of_mem (o.mem_nhds m) fun q' m' => (h1 q' m').1⟩
      exact (this.eventually k).mono fun _ => Eq.symm
  have gp : ∀ p ∈ Z.matrix_factorization_consequence, 0 < Z.distance_p1X_2L a p.1 := fun p m =>
    pow_pos (div_pos (norm_pos_iff.2 m.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (squared_norm_nonnegative _)) _)) _
  refine ⟨a, fun U t y r sh hU => ⟨2 * (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2)), fun w l g hw hl hg => ?_⟩⟩
  have power_sum_product_bound : subharmonic_on_domain Ω fun q => w (T n q, root q) := partition_log_bound z.equiv_solution_concepts o fun q m => by
    have d : Differentiable ℂ fun ξ : complex_vector_main_multivariable_approximation n => (Fin.cons (q 0) ξ : complex_vector_main_multivariable_approximation (n + 1)) :=
      Differentiable.finCons (F' := fun _ => ℂ) (differentiable_const _) differentiable_id
    have e : (Fin.cons (q 0) (T n q) : complex_vector_main_multivariable_approximation (n + 1)) = q := Fin.cons_self_tail q
    have s : Z.valid_local_branch ((fun ξ : complex_vector_main_multivariable_approximation n => (Fin.cons (q 0) ξ : complex_vector_main_multivariable_approximation (n + 1))) ⁻¹' Ω) fun ξ => root (Fin.cons (q 0) ξ) :=
      ⟨o.preimage d.continuous, height_data_distance.comp d.differentiableOn (mapsTo_preimage _ _), fun ξ u => by
        have := (h1 _ u).1
        rwa [tail_projection_cons] at this⟩
    have u : T n q ∈ (fun ξ : complex_vector_main_multivariable_approximation n => (Fin.cons (q 0) ξ : complex_vector_main_multivariable_approximation (n + 1))) ⁻¹' Ω := mem_preimage.2 (mem_of_eq_of_mem e m)
    exact ⟨_, _, s.1, u, (hw _ _ s).1, (hw _ _ s).2,
      (equiv_centers _ _ s q m u (congrArg root e.symm)).mono fun q' p => congrArg (fun x => w (T n q', x)) p⟩
  obtain ⟨G, ideal_dimension_formula, germ_at_zero⟩ : ∃ G : complex_vector_main_multivariable_approximation (n + 1) → ℂ, (∀ q, root q = t (T n q) → G q = g (T n q)) ∧ ∀ q, root q ≠ t (T n q) → G q = 0 :=
    ⟨fun q => if root q = t (T n q) then g (T n q) else 0, fun _ e => if_pos e, fun _ e => if_neg e⟩
  obtain ⟨F, weighted_summable_submodule, ackermann_13⟩ : ∃ F : complex_vector_main_multivariable_approximation (n + 1) → ℝ, (∀ q, root q = t (T n q) →
      F q = (1 + n * r ^ 2) ^ 2 * squared_norm_vector fun j => complex_holomorphic_derivative g (T n q) (pigeonhole_large_coordinate j)) ∧ ∀ q, root q ≠ t (T n q) → F q = 0 :=
    ⟨fun q => if root q = t (T n q) then (1 + n * r ^ 2) ^ 2 * squared_norm_vector fun j => complex_holomorphic_derivative g (T n q) (pigeonhole_large_coordinate j) else 0,
      fun _ e => if_pos e, fun _ e => if_neg e⟩
  have off : ∀ q, T n q ∉ tsupport g → G q = 0 ∧ F q = 0 := fun q s => by
    by_cases e : root q = t (T n q)
    · have : (squared_norm_vector fun j => complex_holomorphic_derivative g (T n q) (pigeonhole_large_coordinate j)) = 0 := g_function_construction pigeonhole_large_coordinate s
      rw [ideal_dimension_formula q e, weighted_summable_submodule q e, this, mul_zero]
      exact ⟨image_eq_zero_of_notMem_tsupport s, rfl⟩
    · exact ⟨germ_at_zero q e, ackermann_13 q e⟩
  have half_rank := affine_set z.second_derivative_axioms_2 (Ω := Ω) (G := G) (F := F) (y := y) (r := r) hl hg.1 fun q m => by
    by_cases s : T n q ∈ tsupport g
    · have b := hg.2.2 s
      have u := hU (ball_subset_closedBall b)
      by_cases e : root q = t (T n q)
      · exact Or.inl ⟨b, (equiv_centers U t sh q m u e).mono ideal_dimension_formula, (equiv_centers U t sh q m u e).mono weighted_summable_submodule⟩
      · have c0 : ContinuousAt (fun q => t (T n q)) q :=
          (sh.2.1.continuousOn.continuousAt (sh.1.mem_nhds u)).tendsto.comp c_k_in_T.continuousAt.tendsto
        have c : ContinuousAt (fun q => root q - t (T n q)) q := (cr q m).sub c0
        have k : ∀ᶠ q' in 𝓝 q, root q' ≠ t (T n q') := (c.eventually_ne (sub_ne_zero.2 e)).mono fun _ p => sub_ne_zero.1 p
        exact Or.inr ⟨k.mono germ_at_zero, k.mono ackermann_13⟩
    · have k : ∀ᶠ q' in 𝓝 q, T n q' ∉ tsupport g := c_k_in_T.continuousAt.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds s)
      exact Or.inr ⟨k.mono fun q' p => (off q' p).1, k.mono fun q' p => (off q' p).2⟩
  obtain ⟨H, hom_exists, monoid_inequality_bound⟩ := z.weighted_approximation_2 _ Ω G F _ _ substitution_hom power_sum_product_bound half_rank
  refine ⟨fun p => H (Fin.cons p.2 p.1), fun U' t' s' => ?_, fun U' t' s' => ?_⟩
  · exact hom_exists.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) s'.2.1 differentiableOn_id) fun ξ m =>
      (h2 _ (s'.2.2 ξ m) (t' ξ) (by simpa using gp _ (s'.2.2 ξ m))).1
  refine le_trans ?_ (monoid_inequality_bound.trans ?_)
  · refine low o (image_measurable_set o ((half_rank.1.continuousOn.sub hom_exists.continuousOn).norm.pow 2) power_sum_product_bound.1.1 half_rank.2.1.continuousOn) s'.1 fun ξ m => ?_
    have b : ∀ s ∈ ball (t' ξ) √(Z.distance_p1X_2L a ξ), (Fin.cons s ξ : complex_vector_main_multivariable_approximation (n + 1)) ∈ Ω ∧ root (Fin.cons s ξ) = t' ξ := fun s u =>
      h2 (ξ, t' ξ) (s'.2.2 ξ m) s ((Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_iff_norm.1 u))
    have d : DifferentiableOn ℂ (fun s => H (Fin.cons s ξ)) (ball (t' ξ) √(Z.distance_p1X_2L a ξ)) :=
      hom_exists.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) differentiableOn_id (differentiableOn_const ξ)) fun s u => (b s u).1
    have key : ∀ c : ℂ, (t' ξ = t ξ → c = g ξ) → (t' ξ ≠ t ξ → c = 0) → ∃ (c' : ℂ) (ρ : ℝ) (u : ℂ → ENNReal),
        (∀ s ∈ ball c' ρ, (Fin.cons s ξ : complex_vector_main_multivariable_approximation (n + 1)) ∈ Ω ∧ u s = ENNReal.ofReal (‖G (Fin.cons s ξ) - H (Fin.cons s ξ)‖ ^ 2 *
          Real.exp (-(w (T n (Fin.cons s ξ), root (Fin.cons s ξ)) + l * Real.log (1 + squared_norm_vector (T n (Fin.cons s ξ) - y)))))) ∧
        ENNReal.ofReal (Z.distance_p1X_2L a ξ * ‖c - H (Fin.cons (t' ξ) ξ)‖ ^ 2 * Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + squared_norm_vector (ξ - y))))) ≤
          ∫⁻ s in ball c' ρ, u s := fun c c1 c0 => by
      have k := step_mean z.cauchy_integral_torus_2 (f := fun s => c - H (Fin.cons s ξ)) (c := t' ξ) (γ := Z.distance_p1X_2L a ξ) (gp (ξ, t' ξ) (s'.2.2 ξ m))
        (Real.exp_nonneg (-(w (ξ, t' ξ) + l * Real.log (1 + squared_norm_vector (ξ - y))))) (d.const_sub c)
      refine ⟨_, _, _, fun s u => ⟨(b s u).1, ?_⟩, k⟩
      have g1 := ideal_dimension_formula (Fin.cons s ξ)
      have g_at_base := germ_at_zero (Fin.cons s ξ)
      rw [tail_projection_cons, (b s u).2] at g1 g_at_base
      have gb_result : G (Fin.cons s ξ) = c := (em (t' ξ = t ξ)).elim (fun e => (g1 e).trans (c1 e).symm) fun e => (g_at_base e).trans (c0 e).symm
      simp only [tail_projection_cons, (b s u).2, gb_result]
    exact key _ (fun e => if_pos e) fun e => if_neg e
  · have k : top_val Ω F ((fun q => w (T n q, root q)) + fun q => l * Real.log (1 + squared_norm_vector (T n q - y))) ≤
        (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2) : NNReal) *
          top_val (ball y r) (fun ξ => squared_norm_vector fun j => complex_holomorphic_derivative g ξ (pigeonhole_large_coordinate j)) fun ξ => w (ξ, t ξ) + valuation_log_sup l y (ξ, t ξ) := by
      refine up o isOpen_ball (c := t) fun q m pair_zero_eq_eq => ?_
      have f1 : F q ≠ 0 := fun e => pair_zero_eq_eq (by simp only [e, zero_mul, ENNReal.ofReal_zero])
      have e : root q = t (T n q) := by_contra fun e => f1 (ackermann_13 q e)
      refine ⟨hg.2.2 (by_contra fun s => f1 (off q s).2), (congrArg (fun x => ‖q 0 - x‖) e).symm.trans_le (h1 q m).2, le_of_eq ?_⟩
      show ENNReal.ofReal (F q * Real.exp (-(w (T n q, root q) + l * Real.log (1 + squared_norm_vector (T n q - y))))) =
        ENNReal.ofReal ((1 + n * r ^ 2) ^ 2) * ENNReal.ofReal ((squared_norm_vector fun j => complex_holomorphic_derivative g (T n q) (pigeonhole_large_coordinate j)) *
          Real.exp (-(w (T n q, t (T n q)) + l * Real.log (1 + squared_norm_vector (T n q - y)))))
      rw [weighted_summable_submodule q e, e, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    refine (mul_le_mul' le_rfl k).trans_eq ?_
    rw [← mul_assoc]
    exact congrArg (· * _) (ENNReal.coe_mul 2 _).symm

end ideal_saturation_main_theorems
