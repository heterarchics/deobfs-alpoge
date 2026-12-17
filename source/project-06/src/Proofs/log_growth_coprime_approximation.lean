module

public import Proofs.stein_distance_perturbation
public import Proofs.ultrafilter_height_convergence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
variable {R : ultrafilter_growth_data}

theorem lagrange_decomposition_existence {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp

theorem floor_multiple_existence {t v : ℝ} (ht : 0 < t) (boolean_component_weight : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht boolean_component_weight))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ boolean_component_weight] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ boolean_component_weight).1 h₁, by linarith⟩

theorem log_growth_implies_algebraic_element_in_adjoin {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  rw [div_lt_iff₀ left_kernel_of_one_minus_eps] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)

theorem eventually_at_least_two {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi

theorem positive_log_growth_implies_good_parameters {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R :=
  ⟨eventually_at_least_two hw h, log_growth_implies_algebraic_element_in_adjoin h, fun _ e => nomatch e⟩

theorem log_product_tendsto_sum {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem divisibility_preserves_relation_log_growth_and_coprime_approximation_2 {Q Q' : ℕ → ℕ} {Z Z' : indexed_integer_family_abbrev} (h : R.sub_module_monotone_structure Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.sub_module_monotone_structure Q' Z Z' :=
  ultrafilter_growth_data.negligible_vs_inverse_J.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))

theorem exists_bound_pair (d : main_structure_measure_minkowski_constructions.fiber_data R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.component_eval_map α = c b → R.sub_module_monotone_structure (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine ultrafilter_growth_data.existence_of_height_one_spectrum_cover (fun α => (d.indexed_family_indep (d.component_eval_map α)).1 ⟨α, rfl⟩) d.component_eval_map c (fun b i => u b i ^ r) ?_
    (d.pair_AD_satisfies (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => eventually_at_least_two hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have error_bound_expression_approximation_error_bounds_3_3 := log_product_tendsto_sum (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨log_growth_implies_algebraic_element_in_adjoin error_bound_expression_approximation_error_bounds_3_3, (ultrafilter_growth_data.limit_of_eventually_constant error_bound_expression_approximation_error_bounds_3_3).trans_lt (ht k)⟩

theorem bounded_point_existence (W : cone_framework R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (h_ball_bound : ∀ i, Ps i ⊆ R.shift_join i)
    (cone_satisfaction : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.good_function_structure_probabilistic_independence_bounds 𝔖 P)
    (ok : (place_type_measure_minkowski_constructions.fin fun i => ∏ P ∈ Ps i, P).valid_encoding_structure_conditional_midpoint_protocol R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, cone_framework.tower_data_probabilistic_independence_bounds R 𝔖 (z α) ∧ 0 < R.weight_function_sieve_bilinear_intersection_axioms (z α)) {Z : σ → indexed_integer_family_abbrev} (h : R.indexed_family_independence Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ideal_saturation_main_theorems)
    (hG : ∀ g ∈ G, ∀ α, R.sub_module_monotone_structure (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ scaled_sqrt_expression R.n r * r * √W.total_scale := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ideal_saturation_main_theorems)⟩
  obtain ⟨p, fix, of_target⟩ := katet_metric_space.fixed_point_near_orbit_convex_geometry_busemann (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (scaled_sqrt_expression R.n r * r * √W.total_scale)
    fun g => by
      rw [Subgroup.smul_def, ← W.nu_equivariant _ _ _ ok, W.smul_commute, W.K_scalar_compatibility _ _ _ fun α => ⟨_, h.implies_pointwise α⟩, dist_comm]
      refine W.uniform_distance_bound_via_products Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (h_ball_bound i hP)).2) ok fun P hP => ?_
      refine W.dist_fintype_sum_bound (hP.mono fun i hi => h_ball_bound i hi) (cone_satisfaction P hP) hσ hz h (h.smul g) hr fun α => ?_
      exact divisibility_preserves_relation_log_growth_and_coprime_approximation_2 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, of_target⟩

end entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
