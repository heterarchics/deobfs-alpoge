module

public import Proofs.indicator_offset_bounds
import Proofs.eventually_bounded_ideal

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
open ultrafilter_growth_data
variable {R : ultrafilter_growth_data}

theorem le_of_eps_bound {x y : ℝ} (K : ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  refine ge_of_tendsto (f := fun ε : ℝ≥0 => y + ε * K) (x := 𝓝[>] 0) ?_ ?_
  · simpa using (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto 0).mul_const K)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using h ε hε.1 hε.2

theorem eventually_le_from_limit_order {f g : ℕ → ℝ} {s t : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [tendsto_R_J_atTop.eventually_gt_atTop 0,
    (hg.sub hf).eventually (lt_mem_nhds (sub_pos.2 h))] with i left_kernel_of_one_minus_eps hi
  rw [← sub_div] at hi
  linarith [(div_pos_iff_of_pos_right left_kernel_of_one_minus_eps).1 hi]

theorem positive_limit_implies_property {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.sequence_growth_bounds f := by
  have hm : Tendsto (fun i => R.log_J_squared i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto tendsto_R_J_atTop).tendsto_div_nhds_zero
  exact (property_from_lower_bound_and_limit (eventually_le_from_limit_order hm hf h0) h2 hf).1

theorem exp_sequence_property {Y : indexed_integer_family_abbrev} (hY : R.choice_admissibility Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.morphism_structure Y fun i => Real.exp (f i) / R.J i := by
  refine (hY (s / 2) (by positivity)).mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [eventually_le_from_limit_order (log_asymptotics.linear_log_asymptotic (s / 2) 1) hf (by linarith),
    tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  have hle : Real.exp (s / 2 * R.J i) ≤ Real.exp (f i) / R.J i := calc
    _ = Real.exp (s / 2 * R.J i + Real.log (R.J i)) / R.J i := by
      rw [Real.exp_add, Real.exp_log left_kernel_of_one_minus_eps, mul_div_cancel_right₀ _ left_kernel_of_one_minus_eps.ne']
    _ ≤ _ := by gcongr; linarith
  exact measureReal_mono fun ω hω => lt_of_le_of_lt hle hω

theorem sum_preserves_convergence {Z Y : indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.equidistribution_bound_probabilistic_independence_bounds Z z) (hz : 0 < R.weight_function_sieve_bilinear_intersection_axioms z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i))))
    (hb : R.choice_admissibility Y) : R.equidistribution_bound_probabilistic_independence_bounds (Z + Y) z := by
  have hs : R.sequence_growth_bounds z := one_point_weighted_sum_probabilistic_independence_bounds.2.1 ()
  have hn : R.joint_independence Z fun _ : Unit => Y := by
    refine hi.mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => ?_
    have mZ := loc_implies_measurable_measure_minkowski_constructions_3 (one_point_weighted_sum_probabilistic_independence_bounds.1 () i)
    have def_height_bounds_and_constructions_5 := loc_implies_measurable_measure_minkowski_constructions_3 (hY i)
    have map_ofReal_formula : Measurable fun y : ℤ => fun _ : Unit => y := by fun_prop
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × ℤ)
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × (Unit → ℤ))
    convert total_variation_map_leq _ _ (Prod.map id fun y : ℤ => fun _ : Unit => y) using 2
    · rw [Measure.map_map (measurable_id.prodMap map_ofReal_formula) (mZ.prodMk def_height_bounds_and_constructions_5)]; rfl
    · rw [← Measure.map_prod_map _ _ measurable_id map_ofReal_formula, Measure.map_id, Measure.map_map map_ofReal_formula def_height_bounds_and_constructions_5]; rfl
    all_goals infer_instance
  exact (add_function_preserves_regularity one_point_weighted_sum_probabilistic_independence_bounds (fun _ => hY) hn (fun _ v => v ())
    ⟨1, by simpa using exp_sequence_property hb hs.limit_converges_to_c hz⟩).1

theorem exists_inf_of_dense_pair {s : ℝ} (hs : 0 < s) : ∃ u, (transcendental_witness.inf u).base_change_data R ∧ (transcendental_witness.inf u).depth R = s := by
  set u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 1 < (u i : ℝ) ∧ s * R.J i ≤ Real.log (u i) ∧
      Real.log (u i) ≤ s * R.J i + Real.log 2 := by
    filter_upwards [tendsto_R_J_atTop.eventually_ge_atTop 1] with i hi
    have h1 : 1 < Real.exp (s * R.J i) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
    have hu : Real.exp (s * R.J i) ≤ u i := Nat.le_ceil _
    have hu' : (u i : ℝ) ≤ 2 * Real.exp (s * R.J i) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (s * R.J i)).le]
    refine ⟨hi, by linarith, (Real.le_log_iff_exp_le (by linarith)).2 hu, ?_⟩
    calc Real.log (u i) ≤ Real.log (2 * Real.exp (s * R.J i)) := Real.log_le_log (by linarith) hu'
      _ = _ := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  have bound_monotone_exponent := (tendsto_const_nhds (x := s)).add
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop (tendsto_R_J_atTop (R := R)))
  rw [add_zero] at bound_monotone_exponent
  have ht : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound_monotone_exponent ?_ ?_ <;>
      filter_upwards [hb] with i ⟨left_kernel_of_one_minus_eps, _, h2, h3⟩
    · exact (le_div_iff₀ (by linarith)).2 h2
    · rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]; linarith
  have hd : (transcendental_witness.inf u).depth R = s := ultrafilter_growth_data.ultralimit_unique ht
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => (by rw [hd]; exact hs)⟩, hd⟩ <;>
    filter_upwards [hb] with i ⟨left_kernel_of_one_minus_eps, h1, _, h3⟩
  · exact_mod_cast h1
  · simp only [ring_hom_agreement_on_vanishing_elements, Int.cast_natCast, Nat.abs_cast]
    change (u i : ℝ) ≤ _
    rw [← Real.exp_log (by linarith : (0 : ℝ) < u i)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])

noncomputable def enumerate_inl_index (R : ultrafilter_growth_data) (𝔭 : transcendental_witness) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : transcendental_witness} {z : ℕ → ℝ}

theorem zeroth_order_is_identity : enumerate_inl_index R 𝔭 z 0 = z := by
  funext i; simp [enumerate_inl_index]

private theorem step_continuity (h_intro_var_8 : 𝔭.base_change_data R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ)
    (𝓝 (𝔭.depth R)) := by
  have := h_intro_var_8.2.1.log_limit_convergence.1.add ((log_asymptotics.log_over_x_tendsto_zero_log_asymptotics_3 (R := R)).const_mul k)
  rw [mul_zero, add_zero] at this
  exact this.congr fun i => by ring

theorem over_J_tends_zero (h_intro_var_8 : 𝔭.base_change_data R) (hz : R.sequence_growth_bounds z) (α : ℕ) :
    Tendsto (fun i => enumerate_inl_index R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms z - α * 𝔭.depth R)) :=
  (hz.limit_converges_to_c.sub ((step_continuity h_intro_var_8 5).const_mul (α : ℝ))).congr fun i => by simp only [enumerate_inl_index]; ring

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)

theorem g_interpolation_def (hn : 0 < R.n) (h_intro_var_8 : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) (hz : R.sequence_growth_bounds z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.weight_function_sieve_bilinear_intersection_axioms z) : W.tocone_framework.step_condition 𝔭 Set.univ ρ (enumerate_inl_index R 𝔭 z) := by
  have hle : ∀ α ≤ ρ, (α : ℝ) * 𝔭.depth R ≤ ρ * 𝔭.depth R := fun α hα => by gcongr
  have hsize : ∀ α ≤ ρ, R.sequence_growth_bounds (enumerate_inl_index R 𝔭 z α) := fun α hα =>
    positive_limit_implies_property (over_J_tends_zero h_intro_var_8 hz α) (by linarith [hle α hα])
      (by linarith [hz.limit_bounded_by_two.2, mul_nonneg (Nat.cast_nonneg α) hd.le])
  have reduce_polynomial_identity_to_S : ∀ α i, enumerate_inl_index R 𝔭 z α i =
      enumerate_inl_index R 𝔭 z (α + 1) i + (Real.log (𝔭.u i) + 5 * Real.log (R.J i)) :=
    fun α i => by simp only [enumerate_inl_index]; push_cast; ring
  refine ⟨fun α hα => ⟨trivial, hsize α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.depth_positive_weighted_bound hn h_intro_var_8 hd (hsize α hα.le) (hsize _ hα) ?_
      (Eventually.of_forall fun i => le_of_eq (by rw [reduce_polynomial_identity_to_S α i, add_assoc]))
    refine (eventually_le_from_limit_order (step_continuity h_intro_var_8 1) (over_J_tends_zero h_intro_var_8 hz (α + 1)) ?_).mono
      fun i h => by linarith
    have := hle (α + 1) hα
    push_cast at this ⊢; linarith
  · filter_upwards [log_asymptotics.eventually_bounded_by_u h_intro_var_8, tendsto_R_J_atTop.eventually_ge_atTop 1, h_intro_var_8.1]
      with i hm left_kernel_of_one_minus_eps hu
    have hu0 : (0 : ℝ) < 𝔭.u i := by exact_mod_cast (by omega : 0 < 𝔭.u i)
    have h5 : Real.exp (5 * Real.log (R.J i)) = R.J i ^ 5 := by
      rw [show (5 : ℝ) * _ = ((5 : ℕ) : ℝ) * Real.log (R.J i) by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [reduce_polynomial_identity_to_S α, Real.exp_add, Real.exp_add, Real.exp_log hu0, h5]
    have hm' : R.J i * 𝔭.summand_weight i ≤ R.J i ^ 5 * 𝔭.u i := calc
      R.J i * 𝔭.summand_weight i ≤ R.J i * 𝔭.u i := mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ left_kernel_of_one_minus_eps (by norm_num)) hu0.le
    calc _ ≤ R.J i ^ 5 * 𝔭.u i * Real.exp (enumerate_inl_index R 𝔭 z (α + 1) i) :=
          mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
      _ = _ := by ring

end entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
