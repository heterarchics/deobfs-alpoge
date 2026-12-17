module
public import Proofs.stein_inequality_bounds
public import Proofs.ultrafilter_height_convergence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
variable {R : ultrafilter_growth_data}

theorem exists_pow_two_bound {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k : ι, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp (fun x => f x.1), Fintype.sum_sigma]
  simp

theorem floor_division_existence {t v : ℝ} (ht : 0 < t) (boolean_component_weight : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  have hq : 0 < t / v := div_pos ht boolean_component_weight
  have h1 : 1 ≤ ⌈t / v⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq).ne'
  refine ⟨⌈t / v⌉₊ - 1, ?_, ?_⟩ <;> push_cast [h1]
  · linarith [(lt_div_iff₀ boolean_component_weight).1 (show (⌈t / v⌉₊ : ℝ) - 1 < t / v by linarith [Nat.ceil_lt_add_one hq.le])]
  · linarith [(div_le_iff₀ boolean_component_weight).1 (Nat.le_ceil (t / v))]

theorem log_growth_implies_property {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), ultrafilter_growth_data.tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  rw [div_lt_iff₀ left_kernel_of_one_minus_eps] at hi
  simpa [ring_hom_agreement_on_vanishing_elements] using (Real.le_exp_log _).trans (Real.exp_le_exp.2 hi.le)

theorem log_growth_eventually_bounded_below {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hlt
  obtain h' | h' : u i = 0 ∨ u i = 1 := by omega
  all_goals simp [h'] at hi

theorem log_growth_implies_divisibility {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (transcendental_witness.fin u).base_change_data R :=
  ⟨log_growth_eventually_bounded_below hw h, log_growth_implies_property h, fun _ h' => nomatch h'⟩

theorem tendsto_log_product_over_normalizer {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  push_cast
  rw [Real.log_prod fun b _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h0 b i).ne'), Finset.sum_div]
  simp [Real.log_pow, mul_div_assoc]

theorem divisibility_preserves_relation_log_growth_and_coprime_approximation_3 {Q Q' : ℕ → ℕ} {Z Z' : indexed_integer_family_abbrev} (h : R.SubmoduleRelation Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.SubmoduleRelation Q' Z Z' := by
  refine ultrafilter_growth_data.negligible_vs_inverse_J.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd] with i hi
  exact measureReal_mono fun ω hω hc => hω (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hi) hc)

theorem bounded_fiber_partition (d : main_structure_measure_minkowski_constructions.theta_structure_torus_fourier_theta_series R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.fromBlocks_2 α = c b → R.SubmoduleRelation (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  let Q : d.ι → ℕ → ℕ := fun k i => ∏ b with c b = k, u b i ^ r
  have h_q_plus_one_bound : ∀ k i, 1 ≤ Q k i := fun k i =>
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b i).ne')
  have h_error_bound_eq : ∀ k, Tendsto (fun i => Real.log (Q k i : ℕ) / R.J i) (R.U : Filter ℕ)
      (𝓝 (∑ b with c b = k, r * w)) := fun k => tendsto_log_product_over_normalizer _ h0 hu r
  have hunif : R.modular_uniform_product d.Z fun α => Q (d.fromBlocks_2 α) :=
    d.equiv_extension_preserves_injectivity Q h_q_plus_one_bound fun k => ⟨log_growth_implies_property (h_error_bound_eq k), (ultrafilter_growth_data.ultralimit_unique (h_error_bound_eq k)).trans_lt (ht k)⟩
  have two : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ u b i ^ r) ∧
      Pairwise fun b b' => Nat.Coprime (u b i ^ r) (u b' i ^ r) := by
    filter_upwards [Filter.eventually_all.2 fun b => log_growth_eventually_bounded_below hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' hbb' => (hcop i hbb').pow r r⟩
  exact ultrafilter_growth_data.coprime_product_local_condition (fun α => ((d.indexed_family_indep (d.fromBlocks_2 α)).1 ⟨α, rfl⟩)) d.fromBlocks_2 c
    (fun b i => u b i ^ r) two hunif

theorem maximal_ideal_quotient (W : cone_framework R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (h_ball_bound_2 : ∀ i, Ps i ⊆ R.holds_for_small_eta i)
    (cone_satisfaction : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.good_function_structure_probabilistic_independence_bounds 𝔖 P)
    (ok : (transcendental_witness.fin fun i => ∏ P ∈ Ps i, P).base_change_data R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, cone_framework.flat_sequence R 𝔖 (z α) ∧ 0 < R.weight_function_sieve_bilinear_intersection_axioms (z α)) {Z : σ → indexed_integer_family_abbrev} (h : R.indexed_family_independence Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ideal_saturation_main_theorems)
    (hG : ∀ g ∈ G, ∀ α, R.SubmoduleRelation (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ scaled_sqrt_expression R.n r * r * √W.total_scale := by
  set polynomial_function_family : transcendental_witness := .fin fun i => ∏ P ∈ Ps i, P
  set e := scaled_sqrt_expression R.n r * r * √W.total_scale
  set y : W.X := (r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2
  have sizes : ∀ α, ∃ z, R.equidistribution_bound_probabilistic_independence_bounds (Z α) z := fun α => ⟨_, h.sum_satisfies α⟩
  have prime : ∀ i, ∀ P ∈ Ps i, P.Prime := fun i P hP => (Finset.mem_filter.1 (h_ball_bound_2 i hP)).2
  have move : ∀ g : G, dist (g • W.ν polynomial_function_family y) (W.ν polynomial_function_family y) ≤ e := by
    intro g
    have hg := g.2
    rw [Subgroup.smul_def, ← W.nu_equivariant _ _ _ ok, W.smul_commute, W.entropy_scalar_mul_commutes _ _ _ sizes]
    refine W.finite_product_vn_bound Ps _ _ e prime ok fun P hP => ?_
    rw [dist_comm]
    refine W.wasserstein_multi_var_bound (hP.mono fun i hi => h_ball_bound_2 i hi) (cone_satisfaction P hP) hσ hz h (h.smul g) hr
      fun α => divisibility_preserves_relation_log_growth_and_coprime_approximation_3 (hG g hg α) ?_
    filter_upwards [hP] with i hi
    exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r
  have : IsIsometricSMul G (W.B polynomial_function_family) := ⟨fun g => isometry_smul (W.B polynomial_function_family) (g : ideal_saturation_main_theorems)⟩
  obtain ⟨p, hfix, hp⟩ := entropy_decomposition_determinant.katet_metric_space.exists_fixed_point_near_orbit (G := G) (W.ν polynomial_function_family y) e move
  exact ⟨p, fun g hg => hfix ⟨g, hg⟩, hp⟩

end entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
