module
public import Proofs.cone_eval_mod_p
public import Proofs.cone_measure_integral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem dist_sq_expansion_fold_sum_and_gauge_properties (x y : W.M.F) : dist x y ^ 2 = inner_product_form x x + inner_product_form y y - 2 * inner_product_form x y := by
  simp only [inner_product_form, dist_self]
  ring

theorem triangle_inequality_measurable {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h)
    (h_bounded_poly : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) : inner_product_module_map_teichmuller p f h ≤ inner_product_module_map_teichmuller p g h + √(l2_distance_squared p g f) * √(inner_product_module_map_teichmuller p h h) := by
  obtain ⟨A, hA⟩ := hfb
  obtain ⟨B, hB⟩ := hgb
  have hd : Measurable fun μ => nndist (g μ) (f μ) := hg.nndist hf
  have hdb : ∃ C : ℝ≥0, ∀ μ, nndist (g μ) (f μ) ≤ C := ⟨B + A, fun μ => by
    rw [← NNReal.coe_le_coe, coe_nndist, NNReal.dist_eq]
    push_cast
    have h1 := NNReal.coe_le_coe.2 (hA μ)
    have h2 := NNReal.coe_le_coe.2 (hB μ)
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    rw [abs_le]; constructor <;> linarith⟩
  have key := additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.span_relation_cone_pairing_decomposition.cone_integral_cauchy_schwarz (p := p) hd hdb hh h_bounded_poly
  have iterated_deriv_eq : inner_product_module_map_teichmuller p (fun μ => nndist (g μ) (f μ)) (fun μ => nndist (g μ) (f μ)) = l2_distance_squared p g f := by
    unfold inner_product_module_map_teichmuller l2_distance_squared
    congr 1
    funext μ
    rw [coe_nndist, NNReal.dist_eq, ← _root_.sq, sq_abs]
  rw [iterated_deriv_eq] at key
  have i_two_ge_one := additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.span_relation_cone_pairing_decomposition.product_bounded_integrable_cone (p := p) hf ⟨A, hA⟩ hh h_bounded_poly
  have alpha_plus_three_le_two_pow_i_two := additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.span_relation_cone_pairing_decomposition.product_bounded_integrable_cone (p := p) hg ⟨B, hB⟩ hh h_bounded_poly
  have index_type_d_lower_bound_one := additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.span_relation_cone_pairing_decomposition.product_bounded_integrable_cone (p := p) hd hdb hh h_bounded_poly
  have hsub : inner_product_module_map_teichmuller p f h - inner_product_module_map_teichmuller p g h ≤ inner_product_module_map_teichmuller p (fun μ => nndist (g μ) (f μ)) h := by
    unfold inner_product_module_map_teichmuller
    rw [← integral_sub i_two_ge_one alpha_plus_three_le_two_pow_i_two]
    refine integral_mono (i_two_ge_one.sub alpha_plus_three_le_two_pow_i_two) index_type_d_lower_bound_one fun μ => ?_
    show (f μ : ℝ) * h μ - g μ * h μ ≤ (nndist (g μ) (f μ) : ℝ) * h μ
    have h1 : (f μ : ℝ) - g μ ≤ (nndist (g μ) (f μ) : ℝ) := by
      rw [coe_nndist, NNReal.dist_eq, abs_sub_comm]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg (h μ))
    have h3 : ((f μ : ℝ) - g μ) * h μ = (f μ : ℝ) * h μ - g μ * h μ := by ring
    linarith
  linarith

theorem weighted_sum_bound_fold_sum_and_gauge_properties {r : ℕ} (n : ℕ) {a b : mono_data r} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) {h : ℝ → ℝ≥0}
    (hh : Measurable h) (h_bounded_poly : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) (wt : Fin (r + 1) → ℝ) {W : ℝ}
    (hW : ∀ i, |wt i| ≤ W) :
    ∑ i, wt i * ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) h ≤
      ∑ i, wt i * ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) h +
        (r + 1) * n * W * √(inner_product_module_map_teichmuller p h h) * √(∑ i, additive_combinatorics_sieve.Cone.defect_log p n (b i) (a i)) := by
  have complex_structure_sq : MeasurableSet (entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) := by unfold entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p; exact measurableSet_Ioo
  have preservation : ∀ c : mono_data r, all_satisfy_predicate n c → ∀ i j, Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i j)) := fun c hc i j =>
    ((hc i).1 j).indicator complex_structure_sq
  have hcb : ∀ c : mono_data r, all_satisfy_predicate n c → ∀ i j, ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i j) μ ≤ B := fun c hc i j => by
    obtain ⟨B, hB⟩ := (hc i).2.1
    refine ⟨B, fun μ => ?_⟩
    classical
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
    rw [Set.indicator_apply]
    split_ifs
    exacts [hB j μ, by positivity]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, additive_combinatorics_sieve.Cone.defect_log p n (b i) (a i) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨C, hC⟩ : ∃ C, C = √(inner_product_module_map_teichmuller p h h) := ⟨_, rfl⟩
  rw [← hC]
  have valuation_compat_3 : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have h_l2_dist_nonneg : ∀ i j, 0 ≤ l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) := fun i j =>
    integral_nonneg fun μ => sq_nonneg _
  have hle : ∀ i, ∀ j ∈ Finset.range n, l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) ≤ X := by
    intro i j hj
    rw [hX]
    calc l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) ≤ additive_combinatorics_sieve.Cone.defect_log p n (b i) (a i) :=
          Finset.single_le_sum (f := fun j => l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)))
            (fun j _ => h_l2_dist_nonneg i j) hj
      _ ≤ ∑ i, additive_combinatorics_sieve.Cone.defect_log p n (b i) (a i) :=
          Finset.single_le_sum (f := fun i => additive_combinatorics_sieve.Cone.defect_log p n (b i) (a i))
            (fun i _ => Finset.sum_nonneg fun j _ => h_l2_dist_nonneg i j) (Finset.mem_univ i)
  have hΔ : ∀ i, ∀ j ∈ Finset.range n,
      |inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) h - inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) h| ≤ C * √X := by
    intro i j hj
    have h1 := triangle_inequality_measurable (p := p) (preservation a ha i j) (hcb a ha i j) (preservation b hb i j) (hcb b hb i j) hh h_bounded_poly
    have h2 := triangle_inequality_measurable (p := p) (preservation b hb i j) (hcb b hb i j) (preservation a ha i j) (hcb a ha i j) hh h_bounded_poly
    have hs : l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) = l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) := by
      unfold l2_distance_squared; congr 1; funext μ; ring
    rw [hs, ← hC] at h2
    rw [← hC] at h1
    have h3 : √(l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j))) ≤ √X := Real.sqrt_le_sqrt (hle i j hj)
    have h4 := mul_le_mul_of_nonneg_right h3 valuation_compat_3
    rw [abs_le]; constructor <;> linarith
  have height_bound_bilinear : ∀ i, wt i * ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i j)) h -
      wt i * ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (b i j)) h ≤ W * (n * (C * √X)) := by
    intro i
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul (hW i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hW i))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (hΔ i)).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => height_bound_bilinear i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem dist_sq_cone_sum (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a b : mono_data r} (ha : all_satisfy_predicate n a) (hb : all_satisfy_predicate n b) (v : option_int_type) :
    dist (cone_family_by_option_int S n a Z v) (cone_family_by_option_int S n b Z v) ^ 2 = ∑ i, additive_combinatorics_sieve.Cone.defect_log p n (a i) (b i) := by
  have hE : uniform_random_variable fun o => Z o 0 := ((indep_pi_iff (E := fun i o => Z o i)).1 one_point_weighted_sum_probabilistic_independence_bounds).1 0
  rw [dist_sq_expansion_fold_sum_and_gauge_properties, cross_eval_same_residue S ha ha one_point_weighted_sum_probabilistic_independence_bounds v, cross_eval_same_residue S hb hb one_point_weighted_sum_probabilistic_independence_bounds v, cross_eval_same_residue S ha hb one_point_weighted_sum_probabilistic_independence_bounds v]
  unfold cone_pairing_sum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← additive_combinatorics_sieve.Cone.cone_distance_squared_formula S (ha i) (hb i) hE, dist_sq_expansion_fold_sum_and_gauge_properties, additive_combinatorics_sieve.Cone.cone_inner_product_formula S (ha i) (ha i) hE,
    additive_combinatorics_sieve.Cone.cone_inner_product_formula S (hb i) (hb i) hE, additive_combinatorics_sieve.Cone.cone_inner_product_formula S (ha i) (hb i) hE]

theorem lipschitz_bound_fold_sum_and_gauge_properties_2 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : mono_data r, all_satisfy_predicate n a → all_satisfy_predicate n b →
    cone_self_pairing_sum p n a ≤ cone_self_pairing_sum p n b + K * √(∑ i, additive_combinatorics_sieve.Cone.defect_log p n (b i) (a i)) := by
  refine ⟨(r + 1) * n * 1 * √(inner_product_module_map_teichmuller p (fun _ => 1) (fun _ => 1)), by positivity, fun a b ha hb => ?_⟩
  have hm : ∀ c : mono_data r, cone_self_pairing_sum p n c =
      ∑ i, (1 : ℝ) * ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i j)) (fun _ => 1) := by
    intro c
    unfold cone_self_pairing_sum additive_combinatorics_sieve.Cone.top_val
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold integral_single inner_product_module_map_teichmuller
    simp
  rw [hm a, hm b]
  exact weighted_sum_bound_fold_sum_and_gauge_properties n ha hb measurable_const ⟨1, fun _ => le_rfl⟩ (fun _ => 1) fun _ => by simp

theorem lipschitz_bound_fold_sum_and_gauge_properties_3 (p n r : ℕ) [Fact p.Prime] : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : mono_data r, all_satisfy_predicate n a → all_satisfy_predicate n b →
    weighted_cone_sum_cone_evaluation_bounds_3 p n a ≤ weighted_cone_sum_cone_evaluation_bounds_3 p n b + K * √(∑ i, additive_combinatorics_sieve.Cone.defect_log p n (b i) (a i)) := by
  have complex_structure_sq : MeasurableSet (entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p) := by unfold entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p; exact measurableSet_Ioo
  have hh : Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ : ℝ => μ.toNNReal) := measurable_real_toNNReal.indicator complex_structure_sq
  have h_bounded_poly : ∃ B : ℝ≥0, ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ ≤ B := ⟨(p : ℝ≥0), fun μ => by
    classical
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
    rw [Set.indicator_apply]
    split_ifs with hμ
    · rw [Real.toNNReal_le_iff_le_coe]
      have h2 : μ < p := by simp only [entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p, Set.mem_Ioo] at hμ; exact hμ.2
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      push_cast
      linarith
    · exact by positivity⟩
  refine ⟨(r + 1) * n * r * √(inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ : ℝ => μ.toNNReal) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ : ℝ => μ.toNNReal)),
    by positivity, fun a b ha hb => ?_⟩
  have hd : ∀ c : mono_data r, weighted_cone_sum_cone_evaluation_bounds_3 p n c = ∑ i, (2 * density_x r i) *
      ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ : ℝ => μ.toNNReal) := by
    intro c
    unfold weighted_cone_sum_cone_evaluation_bounds_3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd a, hd b]
  refine weighted_sum_bound_fold_sum_and_gauge_properties n ha hb hh h_bounded_poly _ fun i => ?_
  unfold density_x
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
