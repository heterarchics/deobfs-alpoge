module
public import Proofs.cone_mollifier_construction
public import Proofs.cone_character_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

theorem cone_monotonicity_cone_evaluation_decomposition (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (h : ∀ i, ∀ μ ∈ support_interval p, a i μ ≤ b i μ) :
    Le (mollifier_function_construction S n a) (mollifier_function_construction S n b) := by
  have hs := Order.cone_order_shift_inequality S ha hb 0 (fun m μ hμ => by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact cone_pairing_decomposition.shifted_le_one_iff_le.1 hs

theorem cone_bounded_by_scalar_cone_evaluation_decomposition_3 (ha : decreasing_truncated_sequence_prop n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ support_interval p, a 0 μ ≤ ϱ) :
    Le (mollifier_function_construction S n a) fun E => ϱ • gamma_condition W E := by
  have h_reindex := Order.bounded_measurable_gives_cone_condition ha
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∃ B : ℝ≥0, ∀ μ, a 0 μ ≤ B := by obtain ⟨B, hB⟩ := ha.2.1; exact ⟨B, hB 0⟩
  have h_k_g_snd : polynomial_function_family p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a 0)) := Order.bounded_lift_in_cone (ha.1 0) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have h1 : Le (mollifier_function_construction S n a) (mollifier_function_construction S n (truncate_at_j n (a 0))) := by
    refine cone_monotonicity_cone_evaluation_decomposition S ha h_reindex fun i μ _ => ?_
    unfold truncate_at_j
    split_ifs with hi
    · exact Order.sequence_antitone_in_index ha μ (Nat.zero_le i)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  have h2 : Le (mollifier_function_construction S n (truncate_at_j n (a 0))) fun E => ϱ • gamma_condition W E := by
    intro E E' hE
    have hsum : proper_analytic_action_data (fun ω => E ω + E' ω) := (proper_analytic_action_data.add_shift hE id).prod_fst_x
    rw [cone_measurable_function_identity S (ha.1 0) homogeneous_poly_eval_bound_galois_valuation_analytic_structure le_rfl hsum, cone_measurable_function_identity S (ha.1 0) homogeneous_poly_eval_bound_galois_valuation_analytic_structure le_rfl hE.prod_fst_x]
    refine S.g_bounded_by_scaled_W h_k_g_snd (fun μ => ?_) le_rfl E E' hE
    rw [Order.cone_eval_on_support]
    split_ifs with hμ
    · exact h μ hμ
    · exact zero_le
  exact Le.trans (cone_construction_is_cone S ha).eqv (cone_construction_is_cone S h_reindex) ((constant_map_is_equimeasurable (W := W)).eqv.smul ϱ) h1 h2

theorem cone_shift_invariance_cone_evaluation_decomposition (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ support_interval p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) {E E' : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E E')) :
    mollifier_function_construction S n a (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ mollifier_function_construction S n c E' =
      mollifier_function_construction S n a E ⊞₂ mollifier_function_construction S n c E' := by
  have hβ : (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω => (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu : (β : ZMod (p ^ n)) * (↑β⁻¹ : ZMod (p ^ n)) = 1 := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, cone_unit_scalar_invariance S ha β (cone_pairing_decomposition.independence_add_scalar_multiple hE _).prod_fst_x]
  exact Order.cone_order_shift_inequality S ha hc i h _ E E' hE

theorem cone_independent_shift_invariance {Δ : Type} {Z : saturation_set → Δ} (κ : Δ → ZMod (p ^ n)) (ha : decreasing_truncated_sequence_prop n a) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ support_interval p, a 0 μ ≤ ϱ) (hE : proper_analytic_action_data E) (hi : Indep E Z) :
    mollifier_function_construction S n a (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • gamma_condition W Z = mollifier_function_construction S n a E ⊞₂ ϱ • gamma_condition W Z :=
  le_implies_shift_invariance (cone_construction_is_cone S ha).eqv (cone_bounded_by_scalar_cone_evaluation_decomposition_3 S ha h) hE hi κ

theorem cone_lipschitz_bound (ha : decreasing_truncated_sequence_prop n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ support_interval p, a 0 μ ≤ ϱ) {E₁ E₂ : saturation_set → ZMod (p ^ n)}
    (h₁ : proper_analytic_action_data E₁) (h₂ : proper_analytic_action_data E₂) :
    dist (mollifier_function_construction S n a E₁) (mollifier_function_construction S n a E₂) ≤ 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have hm := cell_lifting_data (cone_construction_is_cone S ha).eqv (iff_not_succ.1 (cone_bounded_by_scalar_cone_evaluation_decomposition_3 S ha h)) h₁ h₂
  simpa using hm

theorem cross_entropy_additivity_same_point (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hc : decreasing_truncated_sequence_prop n c) (he : decreasing_truncated_sequence_prop n e)
    (hca : ∀ i, ∀ μ ∈ support_interval p, c i μ ≤ a i μ) (h_remainder_18 : ∀ i, ∀ μ ∈ support_interval p, e i μ ≤ b i μ)
    {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    fin_sum_inclusion (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v) = inner_product_of_Z_up p n a b + inner_product_of_Z_up p n c e := by
  obtain ⟨hL, -, -⟩ := single_update_comb_eq (p := p) hE v
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : saturation_set → ZMod (p ^ n)}, decreasing_truncated_sequence_prop n d → proper_analytic_action_data X →
      is_nonpositive_on_special_set (mollifier_function_construction S n d X) ∧ stabilizer_of_coloring X (mollifier_function_construction S n d X) := fun hd hX => (S.cone_nonempty_and_members_in_E hX).2 _ (cone_construction_forms_cone S hd)
  have hab : is_nonpositive_on_special_set (mollifier_function_construction S n a (one_point_linear_combo E₁ E₂ v) ⊞₂ mollifier_function_construction S n b (one_point_linear_combo E₁ E₂ v)) :=
    ((S.cone_nonempty_and_members_in_E hL.prod_fst_x).2 _ (Cone.box (cone_construction_forms_cone S ha) (cone_construction_forms_cone S hb))).1
  unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
  rw [(pythagorean_indep_families hL.indep_2 (fix ha hL.prod_fst_x).1 (fix hb hL.prod_fst_x).1 hab (fix ha hL.prod_fst_x).2 (fix hb hL.prod_fst_x).2
    (fix hc hL.snd).2 (fix he hL.snd).2).2.1, cone_inner_product_formula S ha hb hL.prod_fst_x, cone_inner_product_formula S hc he hL.snd]

private theorem cone_image_decomposition_distinct_points (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hca : ∀ i, ∀ μ ∈ support_interval p, c i μ ≤ a i μ)
    {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v = mollifier_function_construction S n a (one_point_linear_combo E₁ E₂ v) ⊞₂ mollifier_function_construction S n c (one_point_linear_combo E₁ E₂ w) ∧
      proper_analytic_action_data (pair_height_add (one_point_linear_combo E₁ E₂ v) (one_point_linear_combo E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := single_update_comb_eq (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.character_decomposition_unit (E₁ := E₁) (E₂ := E₂) hvw
  have hs := cone_shift_invariance_cone_evaluation_decomposition S hc ha 0 (fun m μ hμ => by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
    rw [op_commutativity, ← hs, ← hw, op_commutativity]
  · rw [hw]
    exact (cone_pairing_decomposition.independence_add_right hL.swap β χ).swap

theorem cross_entropy_additivity_distinct_points (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hc : decreasing_truncated_sequence_prop n c) (he : decreasing_truncated_sequence_prop n e)
    (hca : ∀ i, ∀ μ ∈ support_interval p, c i μ ≤ a i μ) (h_remainder_18 : ∀ i, ∀ μ ∈ support_interval p, e i μ ≤ b i μ)
    {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    fin_sum_inclusion (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w) = inner_product_of_Z_up p n a e + inner_product_of_Z_up p n c b := by
  obtain ⟨h₁, hU⟩ := cone_image_decomposition_distinct_points S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := cone_image_decomposition_distinct_points S hb he h_remainder_18 hE (Ne.symm hvw)
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : saturation_set → ZMod (p ^ n)}, decreasing_truncated_sequence_prop n d → proper_analytic_action_data X →
      is_nonpositive_on_special_set (mollifier_function_construction S n d X) ∧ stabilizer_of_coloring X (mollifier_function_construction S n d X) := fun hd hX => (S.cone_nonempty_and_members_in_E hX).2 _ (cone_construction_forms_cone S hd)
  have hae : is_nonpositive_on_special_set (mollifier_function_construction S n a (one_point_linear_combo E₁ E₂ v) ⊞₂ mollifier_function_construction S n e (one_point_linear_combo E₁ E₂ v)) :=
    ((S.cone_nonempty_and_members_in_E hU.prod_fst_x).2 _ (Cone.box (cone_construction_forms_cone S ha) (cone_construction_forms_cone S he))).1
  rw [h₁, h₂, op_commutativity (mollifier_function_construction S n b _),
    (pythagorean_indep_families hU.indep_2 (fix ha hU.prod_fst_x).1 (fix he hU.prod_fst_x).1 hae (fix ha hU.prod_fst_x).2 (fix he hU.prod_fst_x).2
      (fix hc hU.snd).2 (fix hb hU.snd).2).2.1, cone_inner_product_formula S ha he hU.prod_fst_x, cone_inner_product_formula S hc hb hU.snd]

theorem cone_image_additivity (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b) (hc : decreasing_truncated_sequence_prop n c) (he : decreasing_truncated_sequence_prop n e)
    {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n (a + b) (c + e) E₁ E₂ v = cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v ⊞₂ cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := single_update_comb_eq (p := p) hE v
  obtain ⟨ℒ, convex_set_exists, h₁, h₂⟩ := Order.pair_in_compact_set_at_special_points S hL
  unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
  rw [P_additive_on_kernel S ha hb hL.prod_fst_x, P_additive_on_kernel S hc he hL.snd]
  exact modular_pair_constructions.convex_hull_like_set.box_add_rearrangement convex_set_exists (h₁ _ (cone_construction_forms_cone S ha)) (h₁ _ (cone_construction_forms_cone S hb)) (h₂ _ (cone_construction_forms_cone S hc))
    (h₂ _ (cone_construction_forms_cone S he))

theorem cone_image_diagonal_constancy (ha : decreasing_truncated_sequence_prop n a) {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n a a E₁ E₂ v = cone_construction_cone_evaluation_decomposition_2 S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h0 : one_point_linear_combo (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω; simp [one_point_linear_combo]
  have k_nonneg : one_point_swap_combo (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₂ := rfl
  unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
  rw [h0, k_nonneg]
  rcases v with _ | v
  · exact op_commutativity _ _
  · have hs := cone_shift_invariance_cone_evaluation_decomposition S ha ha 0 (fun m μ _ => by simp) 1 (v.val : ZMod (p ^ n)) hE
    simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hs
    simpa [one_point_linear_combo, one_point_swap_combo] using hs

theorem cone_image_modular_invariance (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (h : ∀ m, ∀ μ ∈ support_interval p, a (m + 1) μ ≤ c m μ)
    {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v v' : ℤ} (boolean_component_weight : (v : ZMod p) = v') :
    mollifier_function_construction S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ mollifier_function_construction S n c E₂ =
      mollifier_function_construction S n a (fun ω => E₁ ω + (v' : ZMod (p ^ n)) * E₂ ω) ⊞₂ mollifier_function_construction S n c E₂ := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 boolean_component_weight
  have hs := cone_shift_invariance_cone_evaluation_decomposition S ha hc 1 (by simpa using h) 1 (k : ZMod (p ^ n))
    (cone_pairing_decomposition.independence_add_scalar_multiple hE (v : ZMod (p ^ n)))
  rw [← hs]
  congr 2
  funext ω
  have hv' : v' = v + p * k := by linarith
  rw [hv']
  push_cast
  simp only [Fin.val_one, pow_one, Units.val_one, one_mul]
  ring

end additive_combinatorics_sieve.Cone
