module

public import Proofs.approximation_kernel_bound
import Proofs.sequence_limit_convergence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ] {𝔭 : transcendental_witness}

theorem Top.approximation_bound_with_error {W : cone_framework R} (h_intro_var_8 : 𝔭.base_change_data R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ fin_sum_inclusion w Θ) (x : W.X) : W.eval_right_branch 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + fin_sum_inclusion x Θ := by
  set p := W.ν 𝔭 (w ⊞ Θ)
  have hcol : ∀ y y', (W.eval_right_branch 𝔭 y p - W.D y) + (W.eval_right_branch 𝔭 y' p - W.D y') ≤
      W.eval_right_branch 𝔭 (y ⊞ y') p - W.D (y ⊞ y') := by
    intro y y'
    have := W.col (fun _ : Unit => 𝔭) (fun _ => p) y y' (fun _ => h_intro_var_8)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim)
    simp only [Finset.univ_unique, Finset.sum_singleton, hd, one_mul] at this
    linarith
  have corollary_Q : ∀ q, W.eval_right_branch 𝔭 0 q = 0 := fun q => by
    simpa [normed_lattice_class.zero_smul'] using W.b_scales_linearly 𝔭 0 x q h_intro_var_8
  have bound_monotone_exponent : ∀ y, W.eval_right_branch 𝔭 y p - W.D y ≤ p_adic_norm_formula y * p_adic_norm_formula Θ := by
    intro y
    have hl := W.bilinear_lipschitz_bound 𝔭 y 0 p (W.ν 𝔭 w) h_intro_var_8
    rw [corollary_Q, corollary_Q, sub_zero, sub_zero] at hl
    have h_submodule_pow_le : dist p (W.ν 𝔭 w) ≤ p_adic_norm_formula Θ :=
      (W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans (by rw [dist_comm]; exact normed_lattice_class.dist_self_op_le_bound w Θ)
    have := hw y
    nlinarith [mul_le_mul_of_nonneg_left h_submodule_pow_le (dist_nonneg : 0 ≤ dist y 0)]
  have hΘ : p_adic_norm_formula Θ ^ 2 ≤ W.eval_right_branch 𝔭 Θ p - W.D Θ := by
    rw [hD, sub_zero, normed_lattice_class.norm_sq_of_G_eq_j_times_v]
    refine le_trans ?_ (W.inner_product_inequality_bound 𝔭 Θ _ h_intro_var_8)
    have := normed_lattice_class.subadditivity Θ w Θ
    rw [normed_lattice_class.hermitian_trace_form_symmetric Θ w] at this
    linarith
  refine log_growth_and_coprime_approximation.le_of_eps_bound (p_adic_norm_formula x ^ 2 / 2) fun ς h_mono_3 _ => ?_
  have h1 := hcol Θ (ς • x)
  simp only [W.b_scales_linearly 𝔭 ς x p h_intro_var_8, W.D_smul_eq] at h1
  have h2 := bound_monotone_exponent (Θ ⊞ ς • x)
  have hn2 : p_adic_norm_formula (Θ ⊞ ς • x) ^ 2 = p_adic_norm_formula Θ ^ 2 + ς ^ 2 * p_adic_norm_formula x ^ 2 + 2 * ς * fin_sum_inclusion x Θ := by
    simp only [normed_lattice_class.norm_sq_of_G_eq_j_times_v, normed_lattice_class.box_inner_product, normed_lattice_class.bracket_group_invariant, normed_lattice_class.inner_smul_right_inner_product_identities_2_3,
      normed_lattice_class.hermitian_trace_form_symmetric Θ x]
    ring
  have h_d_bound_3 : p_adic_norm_formula (Θ ⊞ ς • x) * p_adic_norm_formula Θ ≤ (p_adic_norm_formula (Θ ⊞ ς • x) ^ 2 + p_adic_norm_formula Θ ^ 2) / 2 := by
    nlinarith [sq_nonneg (p_adic_norm_formula (Θ ⊞ ς • x) - p_adic_norm_formula Θ)]
  have hm : (ς : ℝ) * (W.eval_right_branch 𝔭 x p - W.D x) ≤ ς * (fin_sum_inclusion x Θ + ς * (p_adic_norm_formula x ^ 2 / 2)) := by nlinarith
  have := le_of_mul_le_mul_left hm (NNReal.coe_pos.2 h_mono_3)
  linarith

private theorem dist_along_ray_is_linear (h_intro_var_8 : 𝔭.base_change_data R) {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z)
    (hc : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * p_adic_norm_formula (W.K Z b) := by
  have ht : a + t • b = (a + s • b) + (t - s) • b := by
    rw [add_assoc, ← add_smul, add_tsub_cancel_of_le hst]
  have hx := W.kernel_additive h (a + s • b) ((t - s) • b)
  rw [W.kernel_smul h, ← ht] at hx
  have hm : ∀ c, W.K Z c ∈ Set.range (W.K Z) := fun c => ⟨c, rfl⟩
  refine le_antisymm ?_ ?_
  · refine (W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans ?_
    rw [hx, ← NNReal.coe_sub hst, ← normed_lattice_class.norm_smul_nnreal]
    exact normed_lattice_class.dist_self_op_le_bound _ _
  ·
    have corollary_Q : ∀ p, W.eval_right_branch 𝔭 0 p = 0 := fun p => by
      simpa [normed_lattice_class.zero_smul'] using W.b_scales_linearly 𝔭 0 (W.K Z b) p h_intro_var_8
    have hl := W.bilinear_lipschitz_bound 𝔭 (W.K Z b) 0 (W.ν 𝔭 (W.K Z (a + t • b))) (W.ν 𝔭 (W.K Z (a + s • b))) h_intro_var_8
    have c1 := hc _ (hm (a + t • b)) _ (hm b)
    have c2 := hc _ (hm (a + s • b)) _ (hm b)
    simp only [cone_framework.to_lex_ordering, sub_eq_zero] at c1 c2
    rw [corollary_Q, corollary_Q, c1, c2, sub_zero, sub_zero] at hl
    have hip : fin_sum_inclusion (W.K Z (a + t • b)) (W.K Z b) - fin_sum_inclusion (W.K Z (a + s • b)) (W.K Z b) =
        (t - s) * p_adic_norm_formula (W.K Z b) ^ 2 := by
      rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v, ht]
      simp only [W.kernel_inner_product_formula_indexed_family_kernel h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
        NNReal.coe_sub hst, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_
      ring
    have hd : dist (W.K Z b) 0 = p_adic_norm_formula (W.K Z b) := rfl
    rw [hip, hd, dist_comm (W.ν 𝔭 _)] at hl
    rcases (dist_nonneg : 0 ≤ dist (W.K Z b) 0).eq_or_lt with h0 | h0
    · rw [hd] at h0; rw [← h0, mul_zero]; exact dist_nonneg
    · rw [sq, ← mul_assoc] at hl
      exact le_of_mul_le_mul_right (by linarith) h0

theorem collinearity_of_K_map (h_intro_var_8 : 𝔭.base_change_data R) {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z)
    (hc : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) (a b) :
    W.dense_subfield_structure_def 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  let γ : ℝ≥0 → W.B 𝔭 := fun u => W.ν 𝔭 (W.K Z (a + u • b))
  have h0 : γ 0 = W.ν 𝔭 (W.K Z a) := by simp [γ]
  have h1 : γ 1 = W.ν 𝔭 (W.K Z a ⊞ W.K Z b) := by simp [γ, W.kernel_additive h]
  have diag_conjugator_low_eigenvalue : ∀ T : ℝ≥0, fin_sum_inclusion x (W.K Z a) + T * fin_sum_inclusion x (W.K Z b) ≤ W.eval_right_branch 𝔭 x (γ T) := fun T => by
    refine le_trans ?_ (W.inner_product_inequality_bound 𝔭 x _ h_intro_var_8)
    rw [W.kernel_additive h, W.kernel_smul h, ← normed_lattice_class.inner_smul_right_inner_product_identities_2_3]
    exact normed_lattice_class.subadditivity _ _ _
  have key : W.eval_right_branch 𝔭 x (γ 0) + fin_sum_inclusion x (W.K Z b) ≤ W.eval_right_branch 𝔭 x (γ 1) := by
    refine log_growth_and_coprime_approximation.le_of_eps_bound (W.eval_right_branch 𝔭 x (γ 0) - fin_sum_inclusion x (W.K Z a)) fun ε hε epsilon_minus_one_mem => ?_
    have he : (ε : ℝ) * ((ε⁻¹ : ℝ≥0) : ℝ) = 1 := by
      rw [NNReal.coe_inv]; exact mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hε.ne')
    have analytic_approx_3 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε).2 epsilon_minus_one_mem
    have coeff_in_filter : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast epsilon_minus_one_mem⟩
    have hg : γ 1 = katet_metric_space.to_transfer_data (γ 0) (γ ε⁻¹) ε := by
      refine katet_metric_space.geodesic_uniqueness coeff_in_filter ?_ ?_
      · show dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) ≤
          ε * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.dist_along_ray_is_linear h_intro_var_8 h hc a b zero_le_one,
          W.dist_along_ray_is_linear h_intro_var_8 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, one_mul]
        rw [← mul_assoc, he, one_mul]
      · show dist (W.ν 𝔭 (W.K Z (a + (1 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ≤
          (1 - ε) * dist (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b)))
        rw [W.dist_along_ray_is_linear h_intro_var_8 h hc a b analytic_approx_3, W.dist_along_ray_is_linear h_intro_var_8 h hc a b (zero_le : (0 : ℝ≥0) ≤ ε⁻¹)]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero]
        exact le_of_eq (by linear_combination (p_adic_norm_formula (W.K Z b)) * he)
    have h_s_c_ne_zero := W.bilinear_form_is_continuous 𝔭 x h_intro_var_8 (γ 0) (γ ε⁻¹) ε coeff_in_filter
    rw [← hg] at h_s_c_ne_zero
    have hm := mul_le_mul_of_nonneg_left (diag_conjugator_low_eigenvalue ε⁻¹) (NNReal.coe_nonneg ε)
    rw [mul_add, ← mul_assoc, he, one_mul] at hm
    have ha := W.inner_product_inequality_bound 𝔭 x (W.K Z a) h_intro_var_8
    linarith
  rwa [h0, h1] at key

end cone_framework

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c) {σ : Type} [Fintype σ] {𝔭 : transcendental_witness}

theorem D_eq_of_weighted_construction (hn : 0 < R.n) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.weight_function_sieve_bilinear_intersection_axioms (z α)) {w : σ × Fin R.n → ℝ≥0}
    (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = fin_sum_inclusion (W.K Z w) (W.K Z (indicator_offset_lift o t)) := by
  rw [W.distance_of_kernel_formula hn h, W.tocone_framework.kernel_inner_product_formula_indexed_family_kernel (cone_framework.compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [lift_sum_formula, indicator_offset_lift, character_existence_on_fiber, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [hj']) (by simp), ← ht α]
  simp only [↓reduceIte]
  rcases le_or_gt (j : ℕ) (o α) with hj | hj
  · rw [min_eq_left hj]; ring
  · rcases hw α j (Fin.lt_def.2 hj) with h0 | h0 <;> simp [h0]

theorem top_property_of_construction (hn : 0 < R.n) (h_intro_var_8 : 𝔭.base_change_data R) (hd : 𝔭.depth R = 1) {Z : σ → indexed_integer_family_abbrev} {z}
    (h : R.indexed_family_independence Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.weight_function_sieve_bilinear_intersection_axioms (z α)) :
    W.tocone_framework.Top 𝔭 (W.K Z (indicator_offset_lift o t)) := by
  intro x
  set w := W.K Z (indicator_offset_lift o t)
  have h_denominator_bound : W.D w = fin_sum_inclusion w w := W.D_eq_of_weighted_construction hn h o (fun α => (ht α).2) (w := indicator_offset_lift o t)
    fun α j hj => Or.inl (by simp [indicator_offset_lift, character_existence_on_fiber, ne_of_gt hj])
  have h_ih_result_6 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - fin_sum_inclusion x w) := by
    intro ς
    have hl := W.kernel_distance_inequality h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have hb := normed_lattice_class.subadditivity w w (ς • x)
    rw [normed_lattice_class.inner_smul_right_inner_product_identities_2_3, normed_lattice_class.hermitian_trace_form_symmetric w x, normed_lattice_class.hermitian_trace_form_symmetric w (w ⊞ ς • x)] at hb
    rw [W.D_smul_eq, h_denominator_bound]
    linarith
  have hcd := W.tocone_framework.depth_sum_bound (fun _ : Unit => 𝔭) (fun _ => h_intro_var_8)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) w x _ (Filter.Eventually.of_forall h_ih_result_6)
    fun _ => 1
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, hd, one_mul, cone_framework.to_lex_ordering] at hcd
  rw [normed_lattice_class.hermitian_trace_form_symmetric w x] at hcd
  linarith

private theorem perturbation_distance_bound_fiber_weighted_sums_and_approximation_3 (hn : 0 < R.n) (h_intro_var_8 : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) (o : Fin R.n)
    {Z Y : indexed_integer_family_abbrev} {z}
    (one_point_weighted_sum_probabilistic_independence_bounds : R.equidistribution_bound_probabilistic_independence_bounds Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.weight_function_sieve_bilinear_intersection_axioms z) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i))))
    (hb : R.choice_admissibility Y) :
    dist (W.ν 𝔭 (W.tocone_framework.make_X_from_offset o ρ Z)) (W.ν 𝔭 (W.tocone_framework.make_X_from_offset o ρ (Z + (𝔭.summand_weight ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.tocone_framework.total_scale := by
  have hz : R.sequence_growth_bounds z := one_point_weighted_sum_probabilistic_independence_bounds.2.1 ()
  have hb' : R.morphism_structure Y fun i => Real.exp (log_growth_and_coprime_approximation.enumerate_inl_index R 𝔭 z ρ i) / R.J i :=
    log_growth_and_coprime_approximation.exp_sequence_property hb (log_growth_and_coprime_approximation.over_J_tends_zero h_intro_var_8 hz ρ) (by nlinarith)
  have hZ' : R.equidistribution_bound_probabilistic_independence_bounds Z (log_growth_and_coprime_approximation.enumerate_inl_index R 𝔭 z 0) := by rwa [log_growth_and_coprime_approximation.zeroth_order_is_identity]
  exact W.tocone_framework.dist_bound_local_perturbation (o := o) h_intro_var_8 (W.prime_depth_property_univ hn h_intro_var_8 hd)
    (log_growth_and_coprime_approximation.g_interpolation_def W hn h_intro_var_8 hd hz hρ) hZ' hY hi hb'

private theorem scaled_perturbation_distance_bound (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (transcendental_witness.inf u).base_change_data R) {r : ℝ≥0}
    (hd : r * (transcendental_witness.inf u).depth R = 1) (o : Fin R.n) {Z Y : indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.equidistribution_bound_probabilistic_independence_bounds Z z)
    (hZ' : R.equidistribution_bound_probabilistic_independence_bounds (Z + Y) z) {t : ℝ≥0} (h_height_pair_u_one : t ≤ R.weight_function_sieve_bilinear_intersection_axioms z) (monic_root_height_bound : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i))))
    (hb : R.choice_admissibility Y) :
    dist (W.ν (.inf u) (r • W.tocone_framework.make_X_from_offset o t (Z + Y))) (W.ν (.inf u) (r • W.tocone_framework.make_X_from_offset o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.tocone_framework.total_scale := by
  have moller_character_formula : 0 < (transcendental_witness.inf u).depth R := by
    by_contra hc
    nlinarith [NNReal.coe_nonneg r]
  have exponential_inverse_for_level_two : 2 ≤ ⌊r * t⌋₊ := Nat.le_floor (by exact_mod_cast monic_root_height_bound)
  set ρ := ⌊r * t⌋₊ - 2 with hρ
  have rho_le_bound : (ρ : ℝ) + 2 = ⌊r * t⌋₊ := by rw [hρ, Nat.cast_sub exponential_inverse_for_level_two]; push_cast; ring
  have hle : ((⌊r * t⌋₊ : ℝ≥0) : ℝ) ≤ r * t := by
    exact_mod_cast Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ r * t)
  have hlt : (r * t : ℝ) < ⌊r * t⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one (r * t)
  push_cast at hle
  have depth_bound_hypothesis : ∀ X, R.equidistribution_bound_probabilistic_independence_bounds X z → dist (W.ν (.inf u) (r • W.tocone_framework.make_X_from_offset o t X))
      (W.ν (.inf u) (W.tocone_framework.make_X_from_offset o ρ X)) ≤ 3 * √W.tocone_framework.total_scale := by
    intro X hX
    have e1 := W.tocone_framework.homogeneous_indexed_family_kernel (o := o) hX (r * t) 1
    have e2 := W.tocone_framework.homogeneous_indexed_family_kernel (o := o) hX ρ 1
    rw [mul_one] at e1 e2
    refine (W.lipschitz_2 _ _ _ hu).trans ?_
    rw [← W.tocone_framework.homogeneous_indexed_family_kernel hX r t, e1, e2, normed_lattice_class.dist_smul_same_inner_product_identities_2_3]
    have hn1 := W.tocone_framework.bound_indexed_family_kernel (o := o) hX 1
    rw [NNReal.coe_one, one_mul] at hn1
    have habs : |((r * t : ℝ≥0) : ℝ) - ((ρ : ℝ≥0) : ℝ)| ≤ 3 := by
      rw [abs_le]; push_cast; constructor <;> linarith
    exact mul_le_mul habs hn1 (dist_nonneg) (by norm_num)
  have hmid := W.perturbation_distance_bound_fiber_weighted_sums_and_approximation_3 hn hu moller_character_formula o one_point_weighted_sum_probabilistic_independence_bounds (ρ := ρ) ?_ hY hi hb
  · simp only [transcendental_witness.summand_weight, one_pow, one_smul] at hmid
    calc _ ≤ dist (W.ν (.inf u) (r • W.tocone_framework.make_X_from_offset o t (Z + Y)))
            (W.ν (.inf u) (W.tocone_framework.make_X_from_offset o ρ (Z + Y)))
          + dist (W.ν (.inf u) (W.tocone_framework.make_X_from_offset o ρ (Z + Y))) (W.ν (.inf u) (W.tocone_framework.make_X_from_offset o ρ Z))
          + dist (W.ν (.inf u) (W.tocone_framework.make_X_from_offset o ρ Z)) (W.ν (.inf u) (r • W.tocone_framework.make_X_from_offset o t Z)) :=
          dist_triangle4 _ _ _ _
      _ ≤ 3 * √W.tocone_framework.total_scale + 4 * (o : ℕ) * √W.tocone_framework.total_scale + 3 * √W.tocone_framework.total_scale := by
          refine add_le_add (add_le_add (depth_bound_hypothesis _ hZ') ?_) ?_
          · rw [dist_comm]; exact hmid
          · rw [dist_comm]; exact depth_bound_hypothesis _ one_point_weighted_sum_probabilistic_independence_bounds
      _ = _ := by ring
  · have e : (r : ℝ) * t * (transcendental_witness.inf u).depth R = t := by rw [mul_right_comm, hd, one_mul]
    have := mul_le_mul_of_nonneg_right (show (ρ : ℝ) + 1      ≤ r * t - 1 by linarith) moller_character_formula.le
    nlinarith

theorem nu_invariant_y_independence (hn : 0 < R.n) (hs : W.tocone_framework.sieve_parameter_context) {u : ℕ → ℕ} (hu : (transcendental_witness.inf u).base_change_data R)
    (hd : (transcendental_witness.inf u).depth R = 1) (o : Fin R.n) {Z Y : indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.equidistribution_bound_probabilistic_independence_bounds Z z)
    {t : ℝ≥0} (ht : 0 < t)
    (h_height_pair_u_one : t ≤ R.weight_function_sieve_bilinear_intersection_axioms z) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i))))
    (hb : R.choice_admissibility Y) :
    W.ν (.inf u) (W.tocone_framework.make_X_from_offset o t (Z + Y)) = W.ν (.inf u) (W.tocone_framework.make_X_from_offset o t Z) := by
  have hZ' : R.equidistribution_bound_probabilistic_independence_bounds (Z + Y) z :=
    log_growth_and_coprime_approximation.sum_preserves_convergence one_point_weighted_sum_probabilistic_independence_bounds (lt_of_lt_of_le (NNReal.coe_pos.2 ht) h_height_pair_u_one) hY hi hb
  set A := W.tocone_framework.make_X_from_offset o t (Z + Y)
  set B := W.tocone_framework.make_X_from_offset o t Z
  have hAB : p_adic_norm_formula A ^ 2 = p_adic_norm_formula B ^ 2 := by
    rw [W.tocone_framework.squared_indexed_family_kernel hZ' t, W.tocone_framework.squared_indexed_family_kernel one_point_weighted_sum_probabilistic_independence_bounds t]
  have corollary_Q : ∀ 𝔮 p, 𝔮.base_change_data R → W.eval_right_branch 𝔮 0 p = 0 := fun 𝔮 p h_q_prime_3 => by
    simpa [normed_lattice_class.zero_smul'] using W.b_scales_linearly 𝔮 0 B p h_q_prime_3
  have key : dist (W.ν (.inf u) A) (W.ν (.inf u) B) ^ 2 ≤ 0 := by
    refine log_growth_and_coprime_approximation.le_of_eps_bound (p_adic_norm_formula B * ((4 * (o : ℕ) + 6) * √W.tocone_framework.total_scale) * t)
      fun ε hε epsilon_minus_one_mem => ?_
    have h_mem_ioo : 0 < t * ε := mul_pos ht hε
    set r : ℝ≥0 := 2 / (t * ε) with hr
    have hr0 : 0 < r := div_pos two_pos h_mem_ioo
    have h_r_le_r_prime : (r : ℝ) * (t * ε) = 2 := by
      rw [hr, NNReal.coe_div]; push_cast; field_simp
    obtain ⟨v, boolean_component_weight, h_val_lt_one_6⟩ := log_growth_and_coprime_approximation.exists_inf_of_dense_pair (R := R) (s := 1 / (r : ℝ)) (by positivity)
    have hrd : (r : ℝ) * (transcendental_witness.inf v).depth R = 1 := by rw [h_val_lt_one_6]; field_simp
    have monic_root_height_bound : 2 ≤ r * t := by
      have : (2 : ℝ) ≤ r * t := by nlinarith [NNReal.coe_nonneg t, NNReal.coe_nonneg ε]
      exact_mod_cast this
    have eval2_homogeneous_scaling_compatible_embedding_lifting := W.scaled_perturbation_distance_bound hn boolean_component_weight hrd o one_point_weighted_sum_probabilistic_independence_bounds hZ' h_height_pair_u_one monic_root_height_bound hY hi hb
    have hS : ∀ x w, W.eval_right_branch (.inf u) x (W.ν (.inf u) w) =
        (1 / (r : ℝ)) * W.eval_right_branch (.inf v) x (W.ν (.inf v) (r • w)) := by
      intro x w
      have := hs u v 1 r x w hu boolean_component_weight (by rw [hd, h_val_lt_one_6, NNReal.coe_one]; field_simp)
      rwa [hd, one_mul, one_smul, h_val_lt_one_6] at this
    have hlip := W.bilinear_lipschitz_bound (.inf v) B 0 (W.ν (.inf v) (r • B)) (W.ν (.inf v) (r • A)) boolean_component_weight
    rw [corollary_Q _ _ boolean_component_weight, corollary_Q _ _ boolean_component_weight, sub_zero, sub_zero, dist_comm (W.ν _ (r • B))] at hlip
    have hq : (1 / (r : ℝ)) * (W.eval_right_branch (.inf v) B (W.ν (.inf v) (r • B)) -
        W.eval_right_branch (.inf v) B (W.ν (.inf v) (r • A))) ≤
        (1 / (r : ℝ)) * (p_adic_norm_formula B * ((4 * (o : ℕ) + 6) * √W.tocone_framework.total_scale)) :=
      mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left eval2_homogeneous_scaling_compatible_embedding_lifting dist_nonneg))
        (by positivity)
    have hsq := W.dist_sq_bound (.inf u) B (W.ν (.inf u) A) hu
    rw [W.dist_eq_norm_origin _ _ hu, hS B A] at hsq
    have h_lin_form_bound := W.inner_product_inequality_bound (.inf u) B B hu
    rw [hS B B, ← normed_lattice_class.norm_sq_of_G_eq_j_times_v] at h_lin_form_bound
    have h_inv_comp : 2 * (1 / (r : ℝ)) = t * ε := by
      field_simp; linarith [h_r_le_r_prime]
    nlinarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := W.ν (.inf u) A) (y := W.ν (.inf u) B)])

theorem nu_invariant_finite_depth {u : ℕ → ℕ} (hu : (transcendental_witness.fin u).base_change_data R) (hd : 0 < (transcendental_witness.fin u).depth R) {o : Fin R.n}
    (ho : (o : ℕ) = 0) {Z Y : indexed_integer_family_abbrev} {z} (one_point_weighted_sum_probabilistic_independence_bounds : R.equidistribution_bound_probabilistic_independence_bounds Z z) (hz : 2 * (transcendental_witness.fin u).depth R < R.weight_function_sieve_bilinear_intersection_axioms z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i))))
    (hb : R.choice_admissibility Y) :
    W.ν (.fin u) (W.tocone_framework.make_X_from_offset o 1 (Z + ring_hom_agreement_on_vanishing_elements u • Y)) = W.ν (.fin u) (W.tocone_framework.make_X_from_offset o 1 Z) := by
  have hdist := W.perturbation_distance_bound_fiber_weighted_sums_and_approximation_3 (Fin.pos o) hu hd o one_point_weighted_sum_probabilistic_independence_bounds (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, Nat.cast_zero, mul_zero, zero_mul] at hdist
  simp only [Nat.cast_one, pow_one, transcendental_witness.summand_weight] at hdist
  exact (dist_le_zero.1 hdist).symm

end main_structure_measure_minkowski_constructions
end entropy_decomposition_determinant.measure_minkowski_constructions
