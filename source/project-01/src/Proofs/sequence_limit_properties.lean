module

public import Proofs.staircase_indicator_bound
import Proofs.eventually_bounded_seq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
open ultrafilter_growth_data
variable {R : ultrafilter_growth_data}

theorem epsilon_le_one_implies_le {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem tendsto_ratio_order_gives_eventually_le {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
  exact ((div_lt_div_iff_of_pos_right left_kernel_of_one_minus_eps).1 hi).le

theorem positive_limit_between_zero_and_two_implies_growth {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.sequence_growth_bounds f :=
  (characterize_by_limit (tendsto_ratio_order_gives_eventually_le ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp ultrafilter_J_tendsto_atTop)
    hf h0) h2 hf).1

theorem exp_ratio_tendsto_preservation {Y : indexed_integer_family_abbrev} (hY : R.choice_admissibility Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.equiv_structure Y fun i => Real.exp (f i) / R.J i := by
  refine negligible_vs_inverse_J.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [tendsto_ratio_order_gives_eventually_le (log_asymptotics.linear_log_ratio_tendsto_s (s / 2) 1) hf (half_lt_self h0), entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ left_kernel_of_one_minus_eps, ← Real.exp_log left_kernel_of_one_minus_eps, ← Real.exp_add, Real.exp_log left_kernel_of_one_minus_eps]
  exact Real.exp_le_exp.2 (by linarith)

theorem sum_preserves_convergence_property {Z Y : indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.distribution_approximation Z z) (hz : 0 < R.weight_function_sieve_bilinear_intersection_axioms z) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω => (Z i ω, Y i ω)) ((homogeneous_prime_annihilator.map (Z i)).prod (homogeneous_prime_annihilator.map (Y i))))
    (hb : R.choice_admissibility Y) : R.distribution_approximation (Z + Y) z := by
  have ind : R.joint_independence Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => total_variation_nonneg _ _) fun i => ?_
    have := total_variation_map_le (homogeneous_prime_annihilator.map fun ω => (Z i ω, Y i ω)) ((homogeneous_prime_annihilator.map (Z i)).prod (homogeneous_prime_annihilator.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((loc_implies_measurable_measure_minkowski_constructions_2 (morphism_evaluation_at_points.1 () i)).prodMk (loc_implies_measurable_measure_minkowski_constructions_2 (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_2 (hY i))] at this
  refine (perturbation_preserves_regularity morphism_evaluation_at_points (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using exp_ratio_tendsto_preservation hb (morphism_evaluation_at_points.2.1 ()).density_is_limit hz

theorem exists_upper_inf {s : ℝ} (hs : 0 < s) : ∃ u, (place_type_measure_minkowski_constructions.inf u).density_condition_good_points_density R ∧ (place_type_measure_minkowski_constructions.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop 2] with i left_kernel_of_one_minus_eps
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (place_type_measure_minkowski_constructions.inf u).depth R = s := by
    refine ultrafilter_growth_data.limit_of_eventually_constant
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (log_asymptotics.linear_log_ratio_tendsto_s s 0) (log_asymptotics.linear_log_ratio_tendsto_s s 1) ?_ ?_)
    · filter_upwards [entropy_asymptotic_bounds.J_eventually_positive] with i left_kernel_of_one_minus_eps
      refine div_le_div_of_nonneg_right ?_ left_kernel_of_one_minus_eps.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) left_kernel_of_one_minus_eps.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [entropy_asymptotic_bounds.J_eventually_positive] with i left_kernel_of_one_minus_eps
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs left_kernel_of_one_minus_eps)
  · filter_upwards [up, entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self left_kernel_of_one_minus_eps.le]

noncomputable def enumerate_inl_index (R : ultrafilter_growth_data) (𝔭 : place_type_measure_minkowski_constructions) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : place_type_measure_minkowski_constructions} {z : ℕ → ℝ}

theorem adjusted_sequence_at_zero_is_identity : enumerate_inl_index R 𝔭 z 0 = z := by
  funext i
  simp [enumerate_inl_index]

private theorem step_val_tendsto (h_intro_var_16 : 𝔭.density_condition_good_points_density R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, place_type_measure_minkowski_constructions.depth] using
    h_intro_var_16.2.1.tendsto_log_approximation.1.add (log_asymptotics.log_over_x_tendsto_zero_log_asymptotics_2.const_mul k)

theorem log_J_ratio_tends_zero (h_intro_var_16 : 𝔭.density_condition_good_points_density R) (hz : R.sequence_growth_bounds z) (α : ℕ) :
    Tendsto (fun i => enumerate_inl_index R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms z - α * 𝔭.depth R)) := by
  simpa only [enumerate_inl_index, sub_div, mul_div_assoc] using hz.density_is_limit.sub ((step_val_tendsto h_intro_var_16 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)

theorem g_interpolation_def (hn : 0 < R.n) (h_intro_var_16 : 𝔭.density_condition_good_points_density R) (hd : 0 < 𝔭.depth R) (hz : R.sequence_growth_bounds z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.weight_function_sieve_bilinear_intersection_axioms z) : W.tocone_framework.step_condition 𝔭 Set.univ ρ (enumerate_inl_index R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.weight_function_sieve_bilinear_intersection_axioms z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.sequence_growth_bounds (enumerate_inl_index R 𝔭 z α) := fun α hα =>
    positive_limit_between_zero_and_two_implies_growth (log_J_ratio_tends_zero h_intro_var_16 hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.limit_in_zero_two.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.point_weighted_log_bound hn h_intro_var_16 hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using tendsto_ratio_order_gives_eventually_le (step_val_tendsto h_intro_var_16 1) (log_J_ratio_tends_zero h_intro_var_16 hz _) (above (α + 1) hα)
    · simp only [enumerate_inl_index]
      push_cast
      ring
  · filter_upwards [log_asymptotics.eventually_bounded_by_upper h_intro_var_16, h_intro_var_16.1, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hm hu left_kernel_of_one_minus_eps
    have e : enumerate_inl_index R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + enumerate_inl_index R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [enumerate_inl_index]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.summand_weight i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ left_kernel_of_one_minus_eps (by norm_num)

end entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
