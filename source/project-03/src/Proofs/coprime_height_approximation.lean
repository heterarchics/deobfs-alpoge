module

public import Proofs.log_growth_coprime_approximation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ}

noncomputable def coordinate_projection_log_growth_and_coprime_approximation (W : main_structure_measure_minkowski_constructions R a b c) (d : main_structure_measure_minkowski_constructions.geometric_setup_linear_recurrence_and_polynomial_bounds R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.component_eval_map α = k} => d.Z α) fun p => top R.n 1 p.2

def sequence_selector_def (d : main_structure_measure_minkowski_constructions.geometric_setup_linear_recurrence_and_polynomial_bounds R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem squarefree_coprime_fixed_points_existence (W : main_structure_measure_minkowski_constructions R a b c) (d : main_structure_measure_minkowski_constructions.geometric_setup_linear_recurrence_and_polynomial_bounds R) {N : ℕ → ℕ} (hN : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self N))
    (valuation_bound_submodule_2 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (place_type_measure_minkowski_constructions.fin (u β)).valid_encoding_structure_conditional_midpoint_protocol R ∧ (place_type_measure_minkowski_constructions.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • coordinate_projection_log_growth_and_coprime_approximation W d (l β))) ≤ scaled_sqrt_expression R.n r * r * √W.tocone_framework.total_scale := by
  obtain ⟨𝒢, h_ball_bound, h_ae_nonsingular, cone_satisfaction_2⟩ := W.good (sequence_selector_def d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, h_error_bound_eq⟩ := R.disjoint_multiplicative_decomposition 𝒢 h_ball_bound h_ae_nonsingular N hN valuation_bound_submodule_2 m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_ball_bound i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, jacobian_eq⟩ := exists_bound_pair d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw h_error_bound_eq hcop hr ht
  have point := fun β => (hH.exists_subgroup_equal_to_set β).elim fun G hG => (bounded_point_existence W.tocone_framework (𝔖 := sequence_selector_def d)
    (fun i => (hPs β i).trans (h_ball_bound i)) (fun P hP => cone_satisfaction_2 P (hP.mono fun i hi => hPs β i hi))
    (positive_log_growth_implies_good_parameters hw (h_error_bound_eq β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.divisor_valuation_pos α⟩) (d.indexed_family_indep (l β)) hr G
    fun g hg α => jacobian_eq β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix of_target using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨positive_log_growth_implies_good_parameters hw (h_error_bound_eq β), ultrafilter_growth_data.limit_of_eventually_constant (h_error_bound_eq β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, of_target⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem lower_bound_weighted_height (W : cone_framework R) {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (of_target : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * inner_product_form x ω - norm_from_origin x * e ≤ W.eval_right_branch 𝔭 x p := by
  have h₁ := W.inner_product_inequality 𝔭 x (r • ω) h
  have h₂ := W.seminorm_lipschitz_bound h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left of_target (dist_nonneg : 0 ≤ norm_from_origin x)
  rw [normed_lattice_class.inner_smul_right_inner_product_identities_2_2] at h₁
  rw [dist_comm] at h₂
  linarith

theorem triangle_inequality_distance_to_origin (W : cone_framework R) {𝔭 : place_type_measure_minkowski_constructions} (h : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (of_target : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * norm_from_origin ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.dist_eq_norm_origin 𝔭 _ h, normed_lattice_class.norm_smul_normed_cone_structure] at h₁
  linarith

theorem perturbed_height_lower_bound (W : main_structure_measure_minkowski_constructions R a b c) (d : main_structure_measure_minkowski_constructions.geometric_setup_linear_recurrence_and_polynomial_bounds R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.fiber_weighted_sum d x - v * (∑ k, norm_from_origin (coordinate_projection_log_growth_and_coprime_approximation W d k)) * norm_from_origin x ≤ ∑ k, s k * inner_product_form x (coordinate_projection_log_growth_and_coprime_approximation W d k) := by
  rw [main_structure_measure_minkowski_constructions.fiber_weighted_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (normed_lattice_class.inner_le_norm_mul_norm_normed_cone_structure_2 x (coordinate_projection_log_growth_and_coprime_approximation W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold coordinate_projection_log_growth_and_coprime_approximation at this ⊢
  linarith

theorem dual_element_existence (W : main_structure_measure_minkowski_constructions R a b c) (d : main_structure_measure_minkowski_constructions.geometric_setup_linear_recurrence_and_polynomial_bounds R) {N : ℕ → ℕ} (hN : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self N))
    (valuation_bound_submodule_2 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (boolean_component_weight : 0 < v) :
    ∃ τ : W.tocone_framework.geometric_data, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, norm_from_origin (coordinate_projection_log_growth_and_coprime_approximation W d k) + scaled_sqrt_expression R.n r * √W.tocone_framework.total_scale) ∧
      ∀ x, W.fiber_weighted_sum d x - (v * ∑ k, norm_from_origin (coordinate_projection_log_growth_and_coprime_approximation W d k) + (∑ k, d.t k) * (scaled_sqrt_expression R.n r * √W.tocone_framework.total_scale)) * norm_from_origin x ≤
        τ.power_param x := by
  choose B hB hB' using fun k => floor_multiple_existence (d.good_state_pos k) boolean_component_weight
  obtain ⟨m, l, hl⟩ := lagrange_decomposition_existence B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, frobenius_composition, nonsingular_derivative_elliptic, off, fixed, of_target⟩ := squarefree_coprime_fixed_points_existence W d hN valuation_bound_submodule_2 l (div_pos boolean_component_weight hr') hr fibre
  set e := scaled_sqrt_expression R.n r * √W.tocone_framework.total_scale with he
  have he0 : 0 ≤ e := by
    rw [he, scaled_sqrt_expression]
    positivity
  have valuation_inequality_via_constant_substitution : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • coordinate_projection_log_growth_and_coprime_approximation W d (l β))) ≤ r * e := fun β =>
    (of_target β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have depth_dist_bound : ∀ β, (place_type_measure_minkowski_constructions.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, norm_from_origin (coordinate_projection_log_growth_and_coprime_approximation W d k) + e) := fun β => by
    have h₁ := triangle_inequality_distance_to_origin W.tocone_framework (ok β).1 _ _ (valuation_inequality_via_constant_substitution β)
    have h₂ : norm_from_origin (coordinate_projection_log_growth_and_coprime_approximation W d (l β)) ≤ ∑ k, norm_from_origin (coordinate_projection_log_growth_and_coprime_approximation W d k) :=
      Finset.single_le_sum (f := fun k => norm_from_origin (coordinate_projection_log_growth_and_coprime_approximation W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) boolean_component_weight.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => frobenius_composition i h, nonsingular_derivative_elliptic, fixed, _, depth_dist_bound⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * inner_product_form x (coordinate_projection_log_growth_and_coprime_approximation W d (l β)) - v * (e * norm_from_origin x) ≤ (place_type_measure_minkowski_constructions.fin (u β)).depth R * W.eval_right_branch _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (lower_bound_weighted_height W.tocone_framework (ok β).1 x _ _ (valuation_inequality_via_constant_substitution β)) (div_pos boolean_component_weight hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * inner_product_form x (coordinate_projection_log_growth_and_coprime_approximation W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := perturbed_height_lower_bound W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ norm_from_origin x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
