module
public import Proofs.lattice_pullback_invariant
import Proofs.modular_lattice_metric_2
import Proofs.sign_function_integral

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace lipschitz_evaluation_approximation_bounds
open valued_lattice transfer_structure_embedding_tower_proportionality normed_smul_metric_space
variable {K : Type} [Field K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

theorem mcknight_equation_extension {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (three_way_shifted_sum : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (boolean_component_weight : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x =>
    ⟨v i₀ - ρ (g i₀) x, Set.forall_mem_range.2 fun i => by linarith [boolean_component_weight i₀ i, three_way_shifted_sum (g i₀) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ ?_, fun x y => ?_⟩
  · simpa [self] using ciInf_le (bdd (g j)) j
  · exact le_ciInf fun i => by linarith [boolean_component_weight j i]
  · exact sub_le_comm.1 (le_ciInf fun i => by linarith [ciInf_le (bdd x) i, three_way_shifted_sum x y (g i)])

theorem sqrt_distance_triangle {L : Type*} [Lattice L] [valued_lattice L] (x y w : L) : √(D1_lt_d x w) ≤ √(D1_lt_d x y) + √(D1_lt_d y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [edist_triangle_inequality x y w, Real.sq_sqrt (dist_nonneg_modular_lattice_metric x y), Real.sq_sqrt (dist_nonneg_modular_lattice_metric y w),
    Real.sqrt_nonneg (D1_lt_d x y), Real.sqrt_nonneg (D1_lt_d y w)]

variable [Infinite K]

theorem evaluation_difference_bound_lipschitz_evaluation_approximation_bounds_3 {f g : ℕ} {𝔞 𝔟 : integral_element_structure M} (ha : 𝔞.bdd_above_condition) (hb : 𝔟.bdd_above_condition) (s : OnePoint K) (z : M.F) :
    𝔞.normalized_birkhoff_sum Λ f s z - 𝔟.normalized_birkhoff_sum Λ g s z ≤ p_adic_norm_formula z * √(D1_lt_d (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨h_approx_extension, ha', e₁, -, c₁⟩ := zmod_lift_decomposition (Λ := Λ) ha (le_max_left f g)
  obtain ⟨approx_extension, hb', e₂, -, c₂⟩ := zmod_lift_decomposition (Λ := Λ) hb (le_max_right f g)
  have key := integral_element_structure.quotient_distance_bound (one_point_det_ne_zero (Λ.factorization_exponent_stability_result (max f g) s)) h_approx_extension approx_extension ha' hb' (Λ.Q (max f g) • z)
  rw [norm_smul_nnreal] at key
  rw [← c₁, ← c₂, ← e₁, ← e₂, formula_modular_lattice_metric, gen_val_equals_val, gen_val_equals_val, ← gen_preserves_meet, gen_val_equals_val, integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum,
    ← sub_div, div_le_iff₀ (qf_pos Λ _)]
  linarith

def lipschitz_evaluation_property (s : OnePoint K) (z : M.F) (c : transfer_structure_embedding_tower_proportionality Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalized_birkhoff_sum Λ f s z) ∧ ∀ x y, c x - c y ≤ p_adic_norm_formula z * √(D1_lt_d x y)

theorem exists_lipschitz_function (s : OnePoint K) (z : M.F) : ∃ c : transfer_structure_embedding_tower_proportionality Λ M → ℝ, lipschitz_evaluation_property s z c := by
  obtain ⟨c, hc, minimizer_stability⟩ := @mcknight_equation_extension _ (Σ _ : ℕ, {𝔟 : integral_element_structure M // 𝔟.bdd_above_condition}) ⟨⟨0, _, (integral_element_structure.const_satisfies_with_zero_limit ⊤).1⟩⟩
    (fun x y : transfer_structure_embedding_tower_proportionality Λ M => p_adic_norm_formula z * √(D1_lt_d x y)) (fun x => by simp [dist_self_eq_zero_modular_lattice_metric])
    (fun x y w => by simpa only [← mul_add] using mul_le_mul_of_nonneg_left (sqrt_distance_triangle x y w) (norm_nonneg_normed_cone_structure_3 z))
    (fun i => gen Λ i.1 i.2.1 i.2.2) (fun i => i.2.1.normalized_birkhoff_sum Λ i.1 s z) fun i j => evaluation_difference_bound_lipschitz_evaluation_approximation_bounds_3 i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => hc ⟨f, 𝔟, h⟩, minimizer_stability⟩

theorem lipschitz_implies_continuous_lipschitz_evaluation_approximation_bounds {L : Type*} [Lattice L] [valued_lattice L] {c : L → ℝ} {C : ℝ}
    (minimizer_stability : ∀ x y, c x - c y ≤ C * √(D1_lt_d x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => D1_lt_d x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  have h0 : Tendsto (fun n => |C| * √(D1_lt_d x (u n))) atTop (𝓝 0) := by simpa using h.sqrt.const_mul |C|
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0)
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (D1_lt_d x (u n)))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(minimizer_stability _ _).trans (by rwa [dist_comm_modular_lattice_metric_3]), (minimizer_stability _ _).trans hC⟩

theorem tendsto_val_of_rep {L : Type*} [Lattice L] [valued_lattice L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => D1_lt_d x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h)
  rw [Real.dist_eq, dist_comm_modular_lattice_metric_3]
  exact abs_val_diff_le_dist_modular_lattice_metric_3 _ _

theorem approximate_pair_convergence {x y : transfer_structure_embedding_tower_proportionality Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → integral_element_structure M) (ha : ∀ n, (𝔞 n).bdd_above_condition)
    (hb : ∀ n, (𝔟 n).bdd_above_condition), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => D1_lt_d x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => D1_lt_d y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb hx hy using fun n : ℕ => common_generator_approximation (Λ := Λ) x y (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨f, fun n => (𝔞 n).min_add_x (𝔟 n), fun n => (𝔟 n).good_map_inter (𝔞 n), fun n => (ha n).min_add_x (hb n),
    fun n => (hb n).good_map_inter (ha n), fun n => (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_right).trans integral_element_structure.first_le_join,
    squeeze_zero (fun n => dist_nonneg_modular_lattice_metric _ _) (fun n => ?_) lim, squeeze_zero (fun n => dist_nonneg_modular_lattice_metric _ _) (fun n => ?_) lim⟩
  · rw [gen_preserves_join _ (ha n) (hb n), ← sup_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_left (four_element_inequality ..) (dist_nonneg_modular_lattice_metric ..)).trans (by linarith [hx n, hy n])
  · rw [gen_preserves_meet _ (hb n) (ha n), ← inf_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_right (four_element_inequality ..) (dist_nonneg_modular_lattice_metric ..)).trans (by linarith [hx n, hy n])

theorem germ_polynomial_expansion (x : transfer_structure_embedding_tower_proportionality Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → integral_element_structure M) (ha : ∀ n, (𝔞 n).bdd_above_condition),
    Tendsto (fun n => D1_lt_d x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := approximate_pair_convergence (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : integral_element_structure M) (f : ℕ) (s : OnePoint K)

theorem eval_zero_function_simplification (z : M.F) : 𝔟.normalized_birkhoff_sum Λ 0 s z = 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations s) z := by simp [integral_element_structure.normalized_birkhoff_sum, chain_threshold_structure.Q]

theorem eval_constant_function_simplification (z : M.F) : 𝔟.normalized_birkhoff_sum (chain_threshold_structure.one_2 K) f s z = 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations s) z := by simp [integral_element_structure.normalized_birkhoff_sum]

theorem evaluation_at_zero_is_zero_lipschitz_evaluation_approximation_bounds : 𝔟.normalized_birkhoff_sum Λ f s 0 = 0 := by
  rw [integral_element_structure.normalized_birkhoff_sum, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, integral_element_structure.ergodic_avg_zero (one_point_det_ne_zero _), zero_div]

theorem rank_shift_additive (z : M.F) (a : ℝ) : 𝔟.normalized_birkhoff_sum Λ f s (z.translate_step a) = 𝔟.normalized_birkhoff_sum Λ f s z + a * 𝔟.rank_in_subset := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := (qf_pos Λ f).ne'
  have e : Λ.Q f • z.translate_step a = (Λ.Q f • z).translate_step ((Λ.Q f : ℝ) * a) := by
    ext b
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (Λ.q_positive f).ne', step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (Λ.q_positive f).ne']
    field_simp
  rw [integral_element_structure.normalized_birkhoff_sum, integral_element_structure.normalized_birkhoff_sum, e, integral_element_structure.beta_shift_additive (one_point_det_ne_zero _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem rank_difference_monotone {approx_extension : integral_element_structure M} (h : approx_extension ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.normalized_birkhoff_sum Λ f s z - approx_extension.normalized_birkhoff_sum Λ f s z ≤ 𝔟.normalized_birkhoff_sum Λ f s z' - approx_extension.normalized_birkhoff_sum Λ f s z' := by
  simp only [integral_element_structure.normalized_birkhoff_sum, div_sub_div_same]
  refine div_le_div_of_nonneg_right (integral_element_structure.beta_difference_monotone (one_point_det_ne_zero _) 𝔟 approx_extension h fun a => ?_) (qf_pos Λ f).le
  simpa only [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (Λ.q_positive f).ne'] using hz _

theorem composition_eq : 𝔟.box_sum_over_finite_set (matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations s)) = 𝔟.box_sum_over_finite_set (scaled_y0 s) := by
  induction s using OnePoint.rec with
  | infty => simpa [matrix_to_pair, one_point_matrix_matrix_step_filtration_foundations, scaled_y0] using integral_element_structure.smul_eq_filtration_winding_number_lattice (𝔟 := 𝔟) (c := -1) (scaled_y0 OnePoint.infty) (by simp)
  | coe a => simp [matrix_to_pair, one_point_matrix_matrix_step_filtration_foundations, scaled_y0]

theorem rank_of_step_function_eq_eval {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.normalized_birkhoff_sum (chain_threshold_structure.one_2 K) f s z = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.at (chain_threshold_structure.one_2 K) f s)) z := by
  rw [eval_constant_function_simplification, integral_element_structure.beta_step_support_formula (one_point_det_ne_zero s) 𝔟 h₀ h₁, composition_eq, integral_element_structure.at, chain_threshold_structure.down_trivial_group_is_id]
end Level

namespace lipschitz_evaluation_property
variable {s : OnePoint K} {z z' : M.F} {c c' : transfer_structure_embedding_tower_proportionality Λ M → ℝ}

theorem limit_converges_to_c (h : lipschitz_evaluation_property s z c) {x : transfer_structure_embedding_tower_proportionality Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → integral_element_structure M} {ha : ∀ n, (𝔞 n).bdd_above_condition}
    (lim : Tendsto (fun n => D1_lt_d x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).normalized_birkhoff_sum Λ (f n) s z) atTop (𝓝 (c x)) :=
  (lipschitz_implies_continuous_lipschitz_evaluation_approximation_bounds h.2 lim).congr fun _ => h.1 _ _ _

theorem ring_hom_agreement_on_vanishing_elements (h : lipschitz_evaluation_property s z c) (S : M.Sub Unit) : c (ring_hom_agreement_on_vanishing_elements Λ S) = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) z := by
  rw [eq_gen_const, h.1, eval_zero_function_simplification, integral_element_structure.beta_const_eq_eval (one_point_det_ne_zero s)]

theorem integrable_zero_2 (h : lipschitz_evaluation_property s 0 c) (x : transfer_structure_embedding_tower_proportionality Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := germ_polynomial_expansion x
  exact tendsto_nhds_unique (by simpa only [evaluation_at_zero_is_zero_lipschitz_evaluation_approximation_bounds] using h.limit_converges_to_c lim) tendsto_const_nhds

theorem translate_step {a : ℝ} (h : lipschitz_evaluation_property s z c) (h' : lipschitz_evaluation_property s (z.translate_step a) c') (x : transfer_structure_embedding_tower_proportionality Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := germ_polynomial_expansion x
  exact tendsto_nhds_unique (by simpa only [rank_shift_additive] using h'.limit_converges_to_c lim)
    (by simpa only [gen_val_equals_val] using (h.limit_converges_to_c lim).add ((tendsto_val_of_rep lim).const_mul a))

theorem c_difference_monotone (h : lipschitz_evaluation_property s z c) (h' : lipschitz_evaluation_property s z' c') {x y : transfer_structure_embedding_tower_proportionality Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, hle, la, lb⟩ := approximate_pair_convergence hxy
  exact le_of_tendsto_of_tendsto' ((h.limit_converges_to_c la).sub (h.limit_converges_to_c lb)) ((h'.limit_converges_to_c la).sub (h'.limit_converges_to_c lb))
    fun n => rank_difference_monotone (𝔞 n) (f n) s (hle n) hz

theorem c_of_step_function_eq_eval {c : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M → ℝ} (h : lipschitz_evaluation_property s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M) : c x = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := germ_polynomial_expansion x
  have minimizer_stability : ∀ u v : transfer_structure_embedding_tower_proportionality (chain_threshold_structure.one_2 K) M,
      fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (u.1 s)) z - fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (v.1 s)) z ≤ p_adic_norm_formula z * √(D1_lt_d u v) := fun u v => by
    rw [hermitian_trace_form_symmetric _ z, hermitian_trace_form_symmetric _ z]
    refine (le_abs_self _).trans ((cross_inner_product_approx _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg_normed_cone_structure_3 z)))
    rw [← Real.sqrt_sq dist_nonneg, step_function_structure_entropy_decomposition_determinant.dist_sq_eq_inner]
    exact Real.sqrt_le_sqrt ((transfer_structure_embedding_tower_proportionality.sup_dist_char_pointwise u v _).1 le_rfl s)
  have t : Tendsto (fun n => fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv ((gen (chain_threshold_structure.one_2 K) (f n) (𝔞 n) (ha n)).1 s)) z) atTop (𝓝 (c x)) :=
    (h.limit_converges_to_c lim).congr fun n => rank_of_step_function_eq_eval (𝔞 n) (f n) s h₀ h₁
  exact tendsto_nhds_unique t (lipschitz_implies_continuous_lipschitz_evaluation_approximation_bounds minimizer_stability lim)
end lipschitz_evaluation_property

end lipschitz_evaluation_approximation_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
