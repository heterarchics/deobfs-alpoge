module

public import Proofs.approximation_height_bound
import Proofs.sequence_limit_properties

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R) {σ : Type} [Fintype σ] {𝔭 : place_type_measure_minkowski_constructions}

theorem Top.digit_value {W : cone_framework R} (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ inner_product_form w Θ) (x : W.X) : W.eval_right_branch 𝔭 x (W.ν 𝔭 (w ⊞ Θ)) ≤ W.D x + inner_product_form x Θ := by
  have upper : ∀ y, W.eval_right_branch 𝔭 y (W.ν 𝔭 (w ⊞ Θ)) - W.D y ≤ norm_from_origin y * norm_from_origin Θ := fun y => by
    have of_target : dist (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w) ≤ norm_from_origin Θ := by
      rw [dist_comm]
      exact (W.lipschitz_2 𝔭 _ _ h_intro_var_10).trans (normed_lattice_class.bilinear_form_dist_bound_inner_product_identities_2 w Θ)
    linarith [W.seminorm_lipschitz_bound h_intro_var_10 y (W.ν 𝔭 (w ⊞ Θ)) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left of_target (dist_nonneg : 0 ≤ norm_from_origin y)]
  have lower : norm_from_origin Θ ^ 2 ≤ W.eval_right_branch 𝔭 Θ (W.ν 𝔭 (w ⊞ Θ)) := by
    linarith [normed_lattice_class.rep_norm_squared Θ, normed_lattice_class.subadditivity Θ w Θ, W.inner_product_inequality 𝔭 Θ (w ⊞ Θ) h_intro_var_10, normed_lattice_class.dist_symm_normed_cone_structure w Θ]
  refine log_growth_and_coprime_approximation.epsilon_le_one_implies_le (norm_from_origin x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 (w ⊞ Θ)) Θ (ς • x) (fun _ => h_intro_var_10) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.D_smul_scaling, W.b_scalar_linearity 𝔭 ς x _ h_intro_var_10] at col
  have box : norm_from_origin (Θ ⊞ ς • x) ^ 2 = norm_from_origin Θ ^ 2 + ς ^ 2 * norm_from_origin x ^ 2 + 2 * (ς * inner_product_form x Θ) := by
    rw [normed_lattice_class.rep_norm_squared, normed_lattice_class.box_inner_product, ← normed_lattice_class.rep_norm_squared, ← normed_lattice_class.rep_norm_squared, normed_lattice_class.norm_smul_normed_cone_structure, normed_lattice_class.inner_smul_right_inner_product_identities_2_2,
      mul_pow, normed_lattice_class.dist_symm_normed_cone_structure]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper (Θ ⊞ ς • x), sq_nonneg (norm_from_origin (Θ ⊞ ς • x) - norm_from_origin Θ)]

private theorem geodesic_distance_formula_indexed_family_kernel (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (hc : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * norm_from_origin (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * norm_from_origin (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.nu_isometry_on_set h_intro_var_10 hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, normed_lattice_class.rep_norm_squared, W.K_distance_formula h, W.K_inner_product_formula h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem geodesic_direction_property (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (hc : W.sieve_construction_estimates 𝔭 (Set.range (W.K Z))) (a b) :
    W.dense_subspace_structure 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine log_growth_and_coprime_approximation.epsilon_le_one_implies_le (W.eval_right_branch 𝔭 x (W.ν 𝔭 (W.K Z a)) - inner_product_form x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have rational_linear_map_integrality := W.geodesic_distance_formula_indexed_family_kernel h_intro_var_10 h hc a b (zero_le (a := ε⁻¹))
  have first := W.geodesic_distance_formula_indexed_family_kernel h_intro_var_10 h hc a b zero_le_one
  have second := W.geodesic_distance_formula_indexed_family_kernel h_intro_var_10 h hc a b ((one_le_inv₀ pos).2 le)
  have linear_combination_nonnegativity := katet_metric_space.geodesic_uniqueness mem (first.trans (by rw [rational_linear_map_integrality]; push_cast; field_simp; ring)).le
    (second.trans (by rw [rational_linear_map_integrality]; push_cast; field_simp; ring)).le
  have slope_bound_cond := W.b_is_additive 𝔭 x h_intro_var_10 (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← linear_combination_nonnegativity, zero_smul, add_zero, one_smul, W.K_additive h a b] at slope_bound_cond
  have tail_span : inner_product_form x (W.K Z a) + (ε : ℝ)⁻¹ * inner_product_form x (W.K Z b) ≤ W.eval_right_branch 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.inner_product_inequality 𝔭 x _ h_intro_var_10)
    rw [W.K_additive h, W.K_smul h, ← NNReal.coe_inv, ← normed_lattice_class.inner_smul_right_inner_product_identities_2_2]
    exact normed_lattice_class.subadditivity _ _ _
  have in_submodule := mul_le_mul_of_nonneg_left tail_span ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at in_submodule
  linarith

end cone_framework

namespace main_structure_measure_minkowski_constructions
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c) {σ : Type} [Fintype σ] {𝔭 : place_type_measure_minkowski_constructions}

theorem depth_equals_distance (hn : 0 < R.n) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.weight_function_sieve_bilinear_intersection_axioms (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = inner_product_form (W.K Z w) (W.K Z (lifted_indicator o t)) := by
  rw [W.discrepancy_of_K_construction hn h, W.tocone_framework.K_inner_product_formula (.is_good_family_intro h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [top_val, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [lifted_indicator, indicator_at_index_measure_minkowski_constructions, hj']) (by simp)]
  simp only [lifted_indicator, indicator_at_index_measure_minkowski_constructions, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]

theorem constructed_element_is_top (hn : 0 < R.n) (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 𝔭.depth R = 1) {Z : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.weight_function_sieve_bilinear_intersection_axioms (z α)) :
    W.tocone_framework.Top 𝔭 (W.K Z (lifted_indicator o t)) := by
  intro x
  have height := W.depth_equals_distance hn h o (fun α => (ht α).2) (w := lifted_indicator o t) fun α j hj => by simp [lifted_indicator, indicator_at_index_measure_minkowski_constructions, hj.ne']
  set w := W.K Z (lifted_indicator o t) with hw
  have negative_inner_sum : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D (w ⊞ ς • x) ≤ ς * (W.D x - inner_product_form x w) := fun ς => by
    have low := W.height_le_distance_bound h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) (w ⊞ ς • x)
    have add := normed_lattice_class.subadditivity w w (ς • x)
    rw [normed_lattice_class.inner_smul_right_inner_product_identities_2_2, normed_lattice_class.dist_symm_normed_cone_structure w x, normed_lattice_class.dist_symm_normed_cone_structure w (w ⊞ ς • x)] at add
    rw [W.D_smul_scaling, height]
    linarith
  have bound := W.tocone_framework.pairwise_depth_sum_bound (fun _ : Unit => 𝔭) (fun _ => h_intro_var_10) Subsingleton.pairwise w x _
    (Eventually.of_forall negative_inner_sum) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, cone_framework.to_lex_ordering, normed_lattice_class.dist_symm_normed_cone_structure w x] at bound
  linarith

private theorem perturbation_distance_bound_fiber_weighted_sums_and_approximation_2 (hn : 0 < R.n) (h_intro_var_10 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : indexed_integer_family_abbrev} {z}
    (morphism_evaluation_at_points : R.distribution_approximation Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.weight_function_sieve_bilinear_intersection_axioms z) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => total_variation_distance (pair_type_of_A_F.map fun ω => (Z i ω, Y i ω)) ((pair_type_of_A_F.map (Z i)).prod (pair_type_of_A_F.map (Y i))))
    (hb : R.MainHypothesis Y) :
    dist (W.ν 𝔭 (W.tocone_framework.single_index_element o ρ Z)) (W.ν 𝔭 (W.tocone_framework.single_index_element o ρ (Z + (𝔭.summand_weight ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.tocone_framework.total_scale :=
  W.tocone_framework.perturbation_distance_bound_refined h_intro_var_10 (W.p_adic_property_univ hn h_intro_var_10 hd) (log_growth_and_coprime_approximation.g_interpolation_def W hn h_intro_var_10 hd (morphism_evaluation_at_points.2.1 ()) hρ) (log_growth_and_coprime_approximation.adjusted_sequence_at_zero_is_identity.symm ▸ morphism_evaluation_at_points) hY hi
    (log_growth_and_coprime_approximation.exp_ratio_tendsto_preservation hb (log_growth_and_coprime_approximation.log_J_ratio_tends_zero h_intro_var_10 (morphism_evaluation_at_points.2.1 ()) ρ) (by linarith))

private theorem perturbation_distance_bound_scaled (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) {r : ℝ≥0}
    (hd : r * (place_type_measure_minkowski_constructions.inf u).depth R = 1) (o : Fin R.n) {Z Y : indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.distribution_approximation Z z)
    (hZ' : R.distribution_approximation (Z + Y) z) {t : ℝ≥0} (h_height_pair_u_one : t ≤ R.weight_function_sieve_bilinear_intersection_axioms z) (monic_root_height_bound : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => total_variation_distance (pair_type_of_A_F.map fun ω => (Z i ω, Y i ω)) ((pair_type_of_A_F.map (Z i)).prod (pair_type_of_A_F.map (Y i))))
    (hb : R.MainHypothesis Y) :
    dist (W.ν (.inf u) (r • W.tocone_framework.single_index_element o t (Z + Y))) (W.ν (.inf u) (r • W.tocone_framework.single_index_element o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.tocone_framework.total_scale := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast monic_root_height_bound))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (place_type_measure_minkowski_constructions.inf u).depth R < R.weight_function_sieve_bilinear_intersection_axioms z := by
    calc (ρ + 1) * (place_type_measure_minkowski_constructions.inf u).depth R < r * t * (place_type_measure_minkowski_constructions.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.weight_function_sieve_bilinear_intersection_axioms z := h_height_pair_u_one
  have step := W.perturbation_distance_bound_fiber_weighted_sums_and_approximation_2 hn hu pos o morphism_evaluation_at_points depth hY hi hb
  rw [place_type_measure_minkowski_constructions.summand_weight, one_pow, one_smul] at step
  have of_target : ∀ {X}, R.distribution_approximation X z → dist (W.ν (.inf u) (r • W.tocone_framework.single_index_element o t X))
      (W.ν (.inf u) (W.tocone_framework.single_index_element o ρ X)) ≤ 3 * √W.tocone_framework.total_scale := fun {X} hX => by
    refine (W.lipschitz_2 _ _ _ hu).trans ?_
    rw [← W.tocone_framework.scalar_mul_homogeneity_indexed_family_kernel hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.tocone_framework.scalar_mul_homogeneity_indexed_family_kernel hX,
      W.tocone_framework.scalar_mul_homogeneity_indexed_family_kernel hX ρ, normed_lattice_class.dist_smul_same_inner_product_identities_2_2]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.tocone_framework.norm_upper_bound_indexed_family_kernel hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.tocone_framework.single_index_element o t (Z + Y)))
    (W.ν (.inf u) (r • W.tocone_framework.single_index_element o t Z)) (W.ν (.inf u) (W.tocone_framework.single_index_element o ρ (Z + Y)))
    (W.ν (.inf u) (W.tocone_framework.single_index_element o ρ Z))
  rw [dist_comm] at step
  linarith [of_target morphism_evaluation_at_points, of_target hZ']

theorem nu_invariant_y_independence (hn : 0 < R.n) (hs : W.tocone_framework.scale_params) {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R)
    (hd : (place_type_measure_minkowski_constructions.inf u).depth R = 1) (o : Fin R.n) {Z Y : indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.distribution_approximation Z z) {t : ℝ≥0} (ht : 0 < t)
    (h_height_pair_u_one : t ≤ R.weight_function_sieve_bilinear_intersection_axioms z) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => total_variation_distance (pair_type_of_A_F.map fun ω => (Z i ω, Y i ω)) ((pair_type_of_A_F.map (Z i)).prod (pair_type_of_A_F.map (Y i))))
    (hb : R.MainHypothesis Y) :
    W.ν (.inf u) (W.tocone_framework.single_index_element o t (Z + Y)) = W.ν (.inf u) (W.tocone_framework.single_index_element o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := log_growth_and_coprime_approximation.sum_preserves_convergence_property morphism_evaluation_at_points (ht'.trans_le h_height_pair_u_one) hY hi hb
  have norm : norm_from_origin (W.tocone_framework.single_index_element o t (Z + Y)) = norm_from_origin (W.tocone_framework.single_index_element o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.tocone_framework.squared_norm_identity_indexed_family_kernel hZ', W.tocone_framework.squared_norm_identity_indexed_family_kernel morphism_evaluation_at_points]
  refine W.tocone_framework.nu_eq_of_equal_norm hu norm ?_
  rw [← norm]
  set x := W.tocone_framework.single_index_element o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.tocone_framework.total_scale with hC
  refine log_growth_and_coprime_approximation.epsilon_le_one_implies_le (t / 2 * (norm_from_origin x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, frame_derivative_formula, monomial_weight⟩ := log_growth_and_coprime_approximation.exists_upper_inf (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (place_type_measure_minkowski_constructions.inf v).depth R = 1 := by
    rw [monomial_weight, hr]
    push_cast
    field_simp
  have cubic_growth_dominance : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have of_target := W.perturbation_distance_bound_scaled hn frame_derivative_formula inv o morphism_evaluation_at_points hZ' h_height_pair_u_one cubic_growth_dominance hY hi hb
  have realized_L_lipschitz := W.tocone_framework.seminorm_lipschitz_bound frame_derivative_formula x (W.ν _ (r • x)) (W.ν _ (r • W.tocone_framework.single_index_element o t Z))
  rw [W.tocone_framework.nu_smul frame_derivative_formula] at realized_L_lipschitz
  have low : r * norm_from_origin x ^ 2 - norm_from_origin x * C ≤ W.eval_right_branch _ x (W.ν (.inf v) (r • W.tocone_framework.single_index_element o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left of_target (dist_nonneg : 0 ≤ norm_from_origin x)]
  have scale := hs v u r 1 x (W.tocone_framework.single_index_element o t Z) frame_derivative_formula hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have ring_hom_vanishing_coefficient := mul_le_mul_of_nonneg_left low (frame_derivative_formula.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, monomial_weight] at ring_hom_vanishing_coefficient
  linarith

theorem measure_invariant_under_addition {u : ℕ → ℕ} (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) (hd : 0 < (place_type_measure_minkowski_constructions.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.distribution_approximation Z z) (hz : 2 * (place_type_measure_minkowski_constructions.fin u).depth R < R.weight_function_sieve_bilinear_intersection_axioms z) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => total_variation_distance (pair_type_of_A_F.map fun ω => (Z i ω, Y i ω)) ((pair_type_of_A_F.map (Z i)).prod (pair_type_of_A_F.map (Y i))))
    (hb : R.MainHypothesis Y) :
    W.ν (.fin u) (W.tocone_framework.single_index_element o 1 (Z + card_le_pow_self u • Y)) = W.ν (.fin u) (W.tocone_framework.single_index_element o 1 Z) := by
  have step := W.perturbation_distance_bound_fiber_weighted_sums_and_approximation_2 o.pos hu hd o morphism_evaluation_at_points (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, place_type_measure_minkowski_constructions.summand_weight, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm

end main_structure_measure_minkowski_constructions
end entropy_decomposition_determinant.measure_minkowski_constructions
