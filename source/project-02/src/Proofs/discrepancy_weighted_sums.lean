module

public import Proofs.stein_distance_perturbation
public import Proofs.ultrafilter_height_convergence
import Proofs.coprime_height_approximation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

private theorem exists_small_positive_r (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ scaled_sqrt_expression n r ≤ 1 ∧ c * scaled_sqrt_expression n r ≤ ε := by
  have h : Tendsto (fun r => c * scaled_sqrt_expression n r) atTop (𝓝 0) := by simpa using (error_tends_to_zero n).const_mul c
  exact ((eventually_gt_atTop 0).and (((error_tends_to_zero n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem exists_small_positive_v_measure_minkowski_constructions (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem power_inequality_m_v {m v T : ℝ} (hm : 0 ≤ m) (frame_derivative_formula : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add frame_derivative_formula]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm frame_derivative_formula.le]
  gcongr

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
set_option linter.unusedVariables false in
theorem approximation_with_coprime_filter (hn : 0 < R.n) (d : geometric_setup_linear_recurrence_and_polynomial_bounds R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.tocone_framework.geometric_data, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.fiber_weighted_sum d x - ε * norm_from_origin x ≤ τ.modified_energy_functional x := by
  set T := ∑ k, d.t k
  set M := ∑ k, norm_from_origin (log_growth_and_coprime_approximation.coordinate_projection_log_growth_and_coprime_approximation W d k)
  set s := √W.tocone_framework.total_scale
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN valuation_bound_submodule_2 ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_small_positive_r R.n (T * s) (half_pos hε)
  obtain ⟨v, frame_derivative_formula, hv₁, hv₂⟩ := exists_small_positive_v_measure_minkowski_constructions M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, depth_dist_bound, modified_energy_functional⟩ := log_growth_and_coprime_approximation.dual_element_existence W d hN valuation_bound_submodule_2 hr frame_derivative_formula
  have h_tau_bound_2 : τ.𝔞 ≤ v * (M + s) := by
    rw [depth_dist_bound]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (modified_energy_functional x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [cone_framework.geometric_data.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact power_inequality_m_v τ.m.cast_nonneg frame_derivative_formula count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem bounded_by_D_fiber_weighted_sums_and_approximation (hn : 0 < R.n) (d : geometric_setup_linear_recurrence_and_polynomial_bounds R) (x : W.X) : W.fiber_weighted_sum d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.approximation_with_coprime_filter hn d
  have hx : 0 ≤ norm_from_origin x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, modified_energy_functional⟩ := hC 1 (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (fun _ => one_pos) (δ / (2 * norm_from_origin x + 1)) (by positivity)
  have small : δ / (2 * norm_from_origin x + 1) * (2 * norm_from_origin x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.defect_bound_inequality τ x, modified_energy_functional x, mul_le_mul_of_nonneg_right bound hx]

theorem weighted_sum_bounded_by_D (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.distribution_approximation (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α)) (hu : R.entropy_condition Z t) (x : W.X) :
    ∑ α, t α * inner_product_form x (W.tocone_framework.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have indexed_family_indep : ∀ k : {α // 0 < t α}, R.indexed_family_independence (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert ultrafilter_growth_data.indexed_family_independence.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : geometric_setup_linear_recurrence_and_polynomial_bounds R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, component_eval_map := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, good_state_pos := fun k => k.2, indexed_family_indep := indexed_family_indep
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      divisor_valuation_pos := fun α => α.2.trans_le (ht α).2
      pair_AD_satisfies := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.bounded_by_D_fiber_weighted_sums_and_approximation hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.tocone_framework.K_equiv_invariant (cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro (indexed_family_indep k)) (e k)]
  rfl

theorem discrepancy_of_K_construction (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, top_val R.n W.κ (fun j => w (α, j)) * R.weight_function_sieve_bilinear_intersection_axioms (z α) := by
  refine le_antisymm (W.tocone_framework.kernel_diameter_bound h.implies_pointwise h.independence_implies w) (le_trans (le_of_eq ?_)
    (W.weighted_sum_bounded_by_D hn h.implies_pointwise (fun α => ⟨(h.2.1 α).limit_in_zero_two.1, le_rfl⟩) h.inverse_weighted_sup _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.tocone_framework.kernel_zeta_interaction (cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h), mul_comm]

theorem p_adic_property_univ (hn : 0 < R.n) {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) : W.tocone_framework.range_isometry_property 𝔭 Set.univ := by
  intro σ _ Z z morphism_evaluation_at_points _
  have flat_case_split := cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro morphism_evaluation_at_points
  refine W.tocone_framework.convexity_from_linearity h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.tocone_framework.K_smul flat_case_split, ← W.tocone_framework.K_additive flat_case_split, W.discrepancy_of_K_construction hn morphism_evaluation_at_points, W.discrepancy_of_K_construction hn morphism_evaluation_at_points, W.discrepancy_of_K_construction hn morphism_evaluation_at_points,
    ← Finset.sum_add_distrib]
  simp only [top_val, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end main_structure_measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions
