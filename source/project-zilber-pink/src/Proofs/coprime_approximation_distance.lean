module
public import Proofs.stein_inequality_bounds
public import Proofs.ultrafilter_height_convergence
import Proofs.coprime_weighted_approximation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

private theorem exists_small_tail_bound (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ scaled_sqrt_expression n r ≤ 1 ∧ c * scaled_sqrt_expression n r ≤ ε := by
  have hc : Tendsto (fun r => c * scaled_sqrt_expression n r) atTop (𝓝 0) := by
    simpa using (tendsto_zero_measure_minkowski_constructions n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_zero_measure_minkowski_constructions n).eventually (ge_mem_nhds one_pos)).and
    (hc.eventually (ge_mem_nhds hε)))).exists

private theorem small_positive_scalar_existence (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have c₁ : Continuous fun v : ℝ => v * M := continuous_id.mul continuous_const
  have c₂ : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := c₁.tendsto' 0 0 (zero_mul M)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    c₂.tendsto' 0 0 (by rw [Real.zero_rpow (by norm_num), mul_zero])
  obtain ⟨v, boolean_component_weight, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((h₁.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)).and
      ((h₂.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)))).exists
  exact ⟨v, boolean_component_weight, h₁, h₂⟩

private theorem power_interpolation_inequality {m v T : ℝ} (hm : 0 ≤ m) (boolean_component_weight : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hm boolean_component_weight.le, mul_assoc, ← Real.rpow_add boolean_component_weight]
    norm_num
  rw [split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hm boolean_component_weight.le) h (by norm_num))
    (Real.rpow_nonneg boolean_component_weight.le _)

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
set_option linter.unusedVariables false in
theorem coprime_approximation_bound (hn : 0 < R.n) (d : theta_structure_torus_fourier_theta_series R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.tocone_framework.geometric_data, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.transfer_structure_linear_algebra_transfer d x - ε * p_adic_norm_formula x ≤ τ.power_param x := by
  set S := ∑ k, p_adic_norm_formula (log_growth_and_coprime_approximation.alternating_bilinear_form_siegel_parabolic_covering W d k)
  set T := ∑ k, d.t k
  set q := √W.tocone_framework.total_scale
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => (d.good_state_pos k).le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨T * (S + q), fun N hN valuation_bound_submodule_2 ε hε => ?_⟩
  obtain ⟨r, hr, hr1, hrε⟩ := exists_small_tail_bound R.n (T * q) (half_pos hε)
  obtain ⟨v, boolean_component_weight, h_mem_set_3, h_exists_poly⟩ := small_positive_scalar_existence S (5 * (S + q) * T ^ (3 / 4 : ℝ)) (half_pos hε)
  obtain ⟨τ, hcop, hm, depth_dist_bound, cl_plus_aj_bound⟩ := log_growth_and_coprime_approximation.tower_cover_bound W d hN valuation_bound_submodule_2 hr boolean_component_weight
  have he : 0 ≤ scaled_sqrt_expression R.n r := by unfold scaled_sqrt_expression; positivity
  have alg_hom_result : 0 ≤ (τ.m : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) boolean_component_weight.le
  have h_bilinear_bound_2 : S + scaled_sqrt_expression R.n r * q ≤ S + q := by nlinarith
  refine ⟨τ, fun k => Eventually.of_forall (hcop k), ?_, ?_, fun x => ?_⟩
  · calc τ.bound = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (S + scaled_sqrt_expression R.n r * q) := by
          rw [cone_framework.geometric_data.bound, depth_dist_bound]; ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (S + q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (power_interpolation_inequality (Nat.cast_nonneg _) boolean_component_weight hm) (by norm_num))
            h_bilinear_bound_2 (add_nonneg hS (mul_nonneg he hq)) ?_
          exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg boolean_component_weight.le _))
      _ = 5 * (S + q) * T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by ring
      _ ≤ ε := by linarith
  · calc (τ.m : ℝ) * τ.𝔞 = ((τ.m : ℝ) * v) * (S + scaled_sqrt_expression R.n r * q) := by rw [depth_dist_bound]; ring
      _ ≤ T * (S + q) := mul_le_mul hm h_bilinear_bound_2 (add_nonneg hS (mul_nonneg he hq)) hT
  · have small : v * S + T * (scaled_sqrt_expression R.n r * q) ≤ ε := by
      have : T * (scaled_sqrt_expression R.n r * q) = T * q * scaled_sqrt_expression R.n r := by ring
      linarith
    have := mul_le_mul_of_nonneg_right small (dist_nonneg : 0 ≤ p_adic_norm_formula x)
    linarith [cl_plus_aj_bound x]

theorem distance_upper_bound_fiber_weighted_sums_and_approximation (hn : 0 < R.n) (d : theta_structure_torus_fourier_theta_series R) (x : W.X) : W.transfer_structure_linear_algebra_transfer d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.coprime_approximation_bound hn d
  have one : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements fun _ => 1) := by
    have e : ring_hom_agreement_on_vanishing_elements (fun _ => 1) = fun _ => (1 : ℤ) := funext fun _ => Nat.cast_one
    rw [e]
    exact ultrafilter_growth_data.constant_is_subexponential 1
  have hx : 0 ≤ p_adic_norm_formula x := dist_nonneg
  have Z_satisfies_relation : ∀ ε > 0, W.transfer_structure_linear_algebra_transfer d x ≤ W.D x + 2 * ε * p_adic_norm_formula x := fun ε hε => by
    obtain ⟨τ, -, hb, -, hg⟩ := hC _ one (fun _ => one_pos) ε hε
    have := mul_le_mul_of_nonneg_right hb hx
    linarith [W.defect_bound_inequality τ x, hg x]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < 2 * p_adic_norm_formula x + 1 := by linarith
  have h := Z_satisfies_relation (δ / (2 * p_adic_norm_formula x + 1)) (div_pos hδ hpos)
  have : 2 * (δ / (2 * p_adic_norm_formula x + 1)) * p_adic_norm_formula x ≤ δ := by
    rw [show 2 * (δ / (2 * p_adic_norm_formula x + 1)) * p_adic_norm_formula x = δ * (2 * p_adic_norm_formula x) / (2 * p_adic_norm_formula x + 1) by ring,
      div_le_iff₀ hpos]
    nlinarith
  linarith

theorem weighted_sum_bound_by_distance (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.equidistribution_bound_probabilistic_independence_bounds (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.weight_function_sieve_bilinear_intersection_axioms (z α)) (hu : R.submodule_extension_structure Z t) (x : W.X) :
    ∑ α, t α * fin_sum_inclusion x (W.tocone_framework.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let d : theta_structure_torus_fourier_theta_series R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, fromBlocks_2 := id, Z := fun α => Z α.1, z := fun α => z α.1,
      t := fun α => t α.1, good_state_pos := fun α => α.2,
      card := fun k => (Finset.card_le_one.2 fun a ha b hb => by simp_all).trans (by norm_num)
      indexed_family_indep := fun k => by
        have one_point_weighted_sum_probabilistic_independence_bounds : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
        have hz : (fun α : {a : {α // 0 < t α} // id a = k} => z α.1.1) = fun _ => z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => z a.1) α.2
        show R.indexed_family_independence (fun α : {a // id a = k} => Z α.1.1) fun α => z α.1.1
        rw [one_point_weighted_sum_probabilistic_independence_bounds, hz]
        exact (h k.1).comp ⟨fun _ => (), fun a b _ => Subtype.ext (a.2.trans b.2.symm)⟩
      divisor_valuation_pos := fun α => α.2.trans_le (ht α.1).2
      equiv_extension_preserves_injectivity := fun Q hQ h_matrix_eq_4 =>
        hu.comp (fun α i => (h α).1 () i) (Function.Embedding.subtype _) Q hQ (fun k => (h_matrix_eq_4 k).1)
          fun k => Or.inr (h_matrix_eq_4 k).2 }
  have block : ∀ k : {α // 0 < t α},
      W.K (fun α : {a // id a = k} => Z α.1.1) (fun p => top R.n 1 p.2) = W.tocone_framework.ζ 1 (Z k.1) := by
    intro k
    have one_point_weighted_sum_probabilistic_independence_bounds : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
      funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
    let e : {a : {α // 0 < t α} // id a = k} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨k, rfl⟩, left_inv := fun a => Subtype.ext a.2.symm,
        right_inv := fun _ => rfl }
    rw [one_point_weighted_sum_probabilistic_independence_bounds]
    exact W.tocone_framework.kernel_equiv_invariant (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (h k.1)) e fun p => top R.n 1 p.2
  have lam : W.transfer_structure_linear_algebra_transfer d x = ∑ α, t α * fin_sum_inclusion x (W.tocone_framework.ζ 1 (Z α)) := by
    rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ kernel_nonzero =>
      lt_of_le_of_ne (ht α).1 fun h0 => kernel_nonzero (by rw [← h0, zero_mul]),
      Finset.sum_subtype (p := fun α => 0 < t α) _ (fun α => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [← block k]
  exact lam ▸ W.distance_upper_bound_fiber_weighted_sums_and_approximation hn d x

theorem distance_of_kernel_formula (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, lift_sum_formula R.n W.κ (fun j => w (α, j)) * R.weight_function_sieve_bilinear_intersection_axioms (z α) := by
  refine le_antisymm (W.tocone_framework.diameter_kernel_bound h.sum_satisfies (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h).2 w) ?_
  have low := W.weighted_sum_bound_by_distance hn h.sum_satisfies (fun α => ⟨(h.2.1 α).limit_bounded_by_two.1, le_rfl⟩) h.pair_well_formed (W.K Z w)
  calc ∑ α, lift_sum_formula R.n W.κ (fun j => w (α, j)) * R.weight_function_sieve_bilinear_intersection_axioms (z α)
      = ∑ α, R.weight_function_sieve_bilinear_intersection_axioms (z α) * fin_sum_inclusion (W.K Z w) (W.tocone_framework.ζ 1 (Z α)) := Finset.sum_congr rfl fun α _ => by
        rw [W.tocone_framework.kernel_zeta_inner_product (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h), mul_comm]
    _ ≤ _ := low

theorem prime_depth_property_univ (hn : 0 < R.n) {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) : W.tocone_framework.range_isometry_property 𝔭 Set.univ := by
  intro σ _ Z z hc _
  have hF := cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hc
  refine W.tocone_framework.additive_d_implies_isometric_set h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s
  rw [← W.tocone_framework.kernel_smul hF, ← W.tocone_framework.kernel_additive hF, W.distance_of_kernel_formula hn hc, W.distance_of_kernel_formula hn hc,
    W.distance_of_kernel_formula hn hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [lift_sum_formula, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib]
end main_structure_measure_minkowski_constructions

end entropy_decomposition_determinant.measure_minkowski_constructions
