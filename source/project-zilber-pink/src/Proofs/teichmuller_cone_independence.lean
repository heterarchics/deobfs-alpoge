module
public import Proofs.cone_relation_decomposition
public import Proofs.crt_reduction_mod_p
public import Proofs.cone_evaluation_decomposition
public import Proofs.cone_evaluation_decomp
public import Proofs.cone_cross_term_identities
public import Proofs.cone_character_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space additive_combinatorics_sieve.cone_cross_term_sum_identities additive_combinatorics_sieve.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

private theorem teichmuller_multiplicative_cone_evaluation_decomposition (hn : 0 < n) (x y : ZMod (p ^ n)) : distribution_concentration_property p 0 (x * y) = distribution_concentration_property p 0 x * distribution_concentration_property p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [teichmuller_char_zero, ZMod.natCast_val]
  exact ZMod.cast_mul hd x y

private theorem teichmuller_map_add (hn : 0 < n) (x y : ZMod (p ^ n)) : distribution_concentration_property p 0 (x + y) = distribution_concentration_property p 0 x + distribution_concentration_property p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [teichmuller_char_zero, ZMod.natCast_val]
  exact ZMod.cast_add hd x y

private theorem teichmuller_map_sub (hn : 0 < n) (x y : ZMod (p ^ n)) : distribution_concentration_property p 0 (x - y) = distribution_concentration_property p 0 x - distribution_concentration_property p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [teichmuller_char_zero, ZMod.natCast_val]
  exact ZMod.cast_sub hd x y

private theorem teichmuller_map_unit_nonzero (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) : distribution_concentration_property p 0 x ≠ 0 := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  obtain ⟨u, rfl⟩ := hx
  intro h
  have h1 := teichmuller_multiplicative_cone_evaluation_decomposition hn (u : ZMod (p ^ n)) (↑u⁻¹)
  rw [Units.mul_inv, h, zero_mul, teichmuller_char_zero, ZMod.natCast_val, ZMod.cast_one hd] at h1
  exact one_ne_zero h1

private theorem linear_combination_zeta_preservation {X Y : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add X Y)) {α β γ δ : ZMod (p ^ n)}
    (hd : IsUnit (α * δ - β * γ)) :
    proper_analytic_action_data (pair_height_add (fun ω => α * X ω + β * Y ω) (fun ω => γ * X ω + δ * Y ω)) := by
  obtain ⟨u, hu⟩ := hd
  refine proper_analytic_action_data.indep_respects_indistinguishability h fun ω ω' => ?_
  simp only [pair_height_add, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (α * δ - β * γ) * X ω = (α * δ - β * γ) * X ω' := by linear_combination δ * h1 - β * h2
    have e2 : (α * δ - β * γ) * Y ω = (α * δ - β * γ) * Y ω' := by linear_combination α * h2 - γ * h1
    rw [← hu] at e1 e2
    exact ⟨(Units.mul_right_inj u).1 e1, (Units.mul_right_inj u).1 e2⟩

private theorem coordinate_expansion_is_polynomial {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) :
    proper_analytic_action_data (pair_height_add (linear_combination_of_evaluations (g 0) ![E₁, E₂]) (linear_combination_of_evaluations (g 1) ![E₁, E₂])) := by
  obtain ⟨α, β, γ, δ, hL, hL', differentiability_of_matrix_determinant⟩ := matrix_action_decomposition_cone_evaluation_decomposition g hg E₁ E₂ (0 : ZMod p)
  have h := linear_combination_zeta_preservation (single_update_comb_eq (p := p) hE (0 : ZMod p)).1 differentiability_of_matrix_determinant
  rw [show linear_combination_of_evaluations (g 0) ![E₁, E₂] = _ from funext hL, show linear_combination_of_evaluations (g 1) ![E₁, E₂] = _ from funext hL']
  exact h

private theorem graded_piece_eq_inf_map (hn : 0 < n) {x y : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) (hy : decreasing_truncated_sequence_prop n y)
    (hyx : ∀ i, ∀ μ ∈ support_interval p, y i μ ≤ x i μ) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (h_remainder_18 : ∀ i, ∀ μ ∈ support_interval p, e i μ ≤ b i μ) {E₁ E₂ : saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    {w : OnePoint (ZMod p)} (hw : ¬ cone_relation E₁ E₂ w (linear_combination_of_evaluations (g 0) ![E₁, E₂]) (linear_combination_of_evaluations (g 1) ![E₁, E₂])) :
    fin_sum_inclusion (mollifier_function_construction S n x (linear_combination_of_evaluations (g 0) ![E₁, E₂]) ⊞₂ mollifier_function_construction S n y (linear_combination_of_evaluations (g 1) ![E₁, E₂])) (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w) =
      inner_product_of_Z_up p n x e + inner_product_of_Z_up p n y b := by
  obtain ⟨α, β, γ, δ, hL, hL', differentiability_of_matrix_determinant⟩ := matrix_action_decomposition_cone_evaluation_decomposition g hg E₁ E₂ w
  have hβ : IsUnit β := by
    apply nonzero_mod_p_implies_unit
    intro h0
    apply hw
    have hα : distribution_concentration_property p 0 α ≠ 0 := by
      intro hα0
      apply teichmuller_map_unit_nonzero hn differentiability_of_matrix_determinant
      rw [teichmuller_map_sub hn, teichmuller_multiplicative_cone_evaluation_decomposition hn, teichmuller_multiplicative_cone_evaluation_decomposition hn, hα0, h0]
      simp
    refine ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω => ?_⟩
    rw [hL ω, teichmuller_map_add hn, teichmuller_multiplicative_cone_evaluation_decomposition hn, teichmuller_multiplicative_cone_evaluation_decomposition hn, h0, zero_mul, add_zero, Units.val_mk0]
  set X := one_point_linear_combo E₁ E₂ w with hX
  set Y := one_point_swap_combo E₁ E₂ w with hY
  have hXY : proper_analytic_action_data (pair_height_add X Y) := (single_update_comb_eq hE w).1
  obtain ⟨Δ, hΔ⟩ := differentiability_of_matrix_determinant
  rw [show linear_combination_of_evaluations (g 0) ![E₁, E₂] = _ from funext hL, show linear_combination_of_evaluations (g 1) ![E₁, E₂] = _ from funext hL']
  set Λ : saturation_set → ZMod (p ^ n) := fun ω => α * X ω + β * Y ω with hΛ
  set Λ' : saturation_set → ZMod (p ^ n) := fun ω => γ * X ω + δ * Y ω with h_lambda_nonneg_3
  have card_prod_le_nb : proper_analytic_action_data (pair_height_add X Λ) := by
    have h := linear_combination_zeta_preservation hXY (α := 1) (β := 0) (γ := α) (δ := β) (by rw [one_mul, zero_mul, sub_zero]; exact hβ)
    have hXe : (fun ω => (1 : ZMod (p ^ n)) * X ω + 0 * Y ω) = X := by funext ω; ring
    rw [hXe] at h
    exact h
  have h_shifted_proper : proper_analytic_action_data (pair_height_add Λ' Λ) := by
    refine linear_combination_zeta_preservation hXY ?_
    have h : γ * β - δ * α = -(α * δ - β * γ) := by ring
    rw [h, ← hΔ]
    exact (Units.isUnit Δ).neg
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Units.isUnit _)).neg
  have h_measurable_coords : (fun ω => (hβ'.unit : ZMod (p ^ n)) * Λ' ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (δ * ↑Δ⁻¹) * Λ ω) = X := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ, Λ']
    have h_delta_inverse : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ]; exact Δ.inv_mul
    linear_combination (X ω) * h_delta_inverse
  have s1 := cone_shift_invariance_cone_evaluation_decomposition S hy hx 0 (fun m μ hμ => by simpa using hyx m μ hμ) hβ'.unit (δ * ↑Δ⁻¹) h_shifted_proper
  rw [h_measurable_coords] at s1
  have h_lambda_eq : (fun ω => (hβ.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * α * X ω) = Λ := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ]
    ring
  have s2 := cone_shift_invariance_cone_evaluation_decomposition S he hb 0 (fun m μ hμ => by simpa using h_remainder_18 m μ hμ) hβ.unit α hXY.swap
  rw [h_lambda_eq] at s2
  have h_linear_map : cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w = mollifier_function_construction S n e Λ ⊞₂ mollifier_function_construction S n b X := by
    show mollifier_function_construction S n b X ⊞₂ mollifier_function_construction S n e Y = _
    rw [op_commutativity, s2]
  rw [h_linear_map, op_commutativity (mollifier_function_construction S n x Λ) (mollifier_function_construction S n y Λ'), ← s1, op_commutativity (mollifier_function_construction S n y X)]
  have hU : proper_analytic_action_data (pair_height_add Λ X) := card_prod_le_nb.swap
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : saturation_set → ZMod (p ^ n)}, decreasing_truncated_sequence_prop n d → proper_analytic_action_data Z →
      is_nonpositive_on_special_set (mollifier_function_construction S n d Z) ∧ stabilizer_of_coloring Z (mollifier_function_construction S n d Z) := fun hd one_point_weighted_sum_probabilistic_independence_bounds => (S.cone_nonempty_and_members_in_E one_point_weighted_sum_probabilistic_independence_bounds).2 _ (cone_construction_forms_cone S hd)
  have hxe : is_nonpositive_on_special_set (mollifier_function_construction S n x Λ ⊞₂ mollifier_function_construction S n e Λ) :=
    ((S.cone_nonempty_and_members_in_E hU.prod_fst_x).2 _ (Cone.box (cone_construction_forms_cone S hx) (cone_construction_forms_cone S he))).1
  rw [(pythagorean_indep_families hU.indep_2 (fix hx hU.prod_fst_x).1 (fix he hU.prod_fst_x).1 hxe (fix hx hU.prod_fst_x).2 (fix he hU.prod_fst_x).2
    (fix hy hU.snd).2 (fix hb hU.snd).2).2.1, cone_inner_product_formula S hx he hU.prod_fst_x, cone_inner_product_formula S hy hb hU.snd]

omit [W.IsDense] in
private theorem cone_sum_zero_at_zero (d : ℕ → ℝ → ℝ≥0) (F : saturation_set → ZMod (p ^ 0)) : mollifier_function_construction S 0 d F = 0 := by
  simp [mollifier_function_construction, span_of_finset_pairwise]

private theorem cone_double_sum_identity (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (h_remainder_18 : ∀ i, ∀ μ ∈ support_interval p, e i μ ≤ b i μ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (inner_product_of_Z_up p n (truncate_at_j (max j j') (cone_cross_term p a c j j')) e + inner_product_of_Z_up p n (truncate_at_j (min j j') (cone_cross_term p a c j j')) b) =
      inner_product_of_Z_up p n (a + c) e + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (b m - e m)) := by
  exact double_sum_meet_decomposition ha hc hb he h_remainder_18 (fun i μ => single_sum_strict_j ha hc i μ) (fun i μ => single_sum_strict_jprime ha hc i μ)
    (fun i μ => double_sum_strict_min ha hc i μ)

private theorem cone_sup_lower_bound {x y : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) (hy : decreasing_truncated_sequence_prop n y)
    (hyx : ∀ i, ∀ μ ∈ support_interval p, y i μ ≤ x i μ) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hint : ∀ m, ∀ μ ∈ support_interval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (w : OnePoint (ZMod p)) :
    inner_product_of_Z_up p n x e + inner_product_of_Z_up p n y b ≤
      fin_sum_inclusion (mollifier_function_construction S n x (linear_combination_of_evaluations (g 0) ![E₁, E₂]) ⊞₂ mollifier_function_construction S n y (linear_combination_of_evaluations (g 1) ![E₁, E₂])) (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w) := by
  have h_remainder_18 : ∀ i, ∀ μ ∈ support_interval p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [inner_product_of_Z_up, Finset.range_zero, Finset.sum_empty, add_zero, cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection]
    rw [cone_sum_zero_at_zero S, cone_sum_zero_at_zero S, cone_sum_zero_at_zero S, cone_sum_zero_at_zero S, midpoint_zero_left]
    simp
  by_cases hF : cone_relation E₁ E₂ w (linear_combination_of_evaluations (g 0) ![E₁, E₂]) (linear_combination_of_evaluations (g 1) ![E₁, E₂])
  · rw [cone_decomposition_additive S hb he hint hE hF]
    have hU := coordinate_expansion_is_polynomial hE g hg
    have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : saturation_set → ZMod (p ^ n)}, decreasing_truncated_sequence_prop n d → proper_analytic_action_data Z →
        is_nonpositive_on_special_set (mollifier_function_construction S n d Z) ∧ stabilizer_of_coloring Z (mollifier_function_construction S n d Z) := fun hd one_point_weighted_sum_probabilistic_independence_bounds => (S.cone_nonempty_and_members_in_E one_point_weighted_sum_probabilistic_independence_bounds).2 _ (cone_construction_forms_cone S hd)
    have hxb : is_nonpositive_on_special_set (mollifier_function_construction S n x (linear_combination_of_evaluations (g 0) ![E₁, E₂]) ⊞₂ mollifier_function_construction S n b (linear_combination_of_evaluations (g 0) ![E₁, E₂])) :=
      ((S.cone_nonempty_and_members_in_E hU.prod_fst_x).2 _ (Cone.box (cone_construction_forms_cone S hx) (cone_construction_forms_cone S hb))).1
    rw [(pythagorean_indep_families hU.indep_2 (fix hx hU.prod_fst_x).1 (fix hb hU.prod_fst_x).1 hxb (fix hx hU.prod_fst_x).2 (fix hb hU.prod_fst_x).2
      (fix hy hU.snd).2 (fix he hU.snd).2).2.1, cone_inner_product_formula S hx hb hU.prod_fst_x, cone_inner_product_formula S hy he hU.snd]
    exact rearrangement_inequality hx hy hb he hyx h_remainder_18
  · exact (graded_piece_eq_inf_map S hn hx hy hyx hb he h_remainder_18 hE g hg hF).ge

private theorem cone_decompose_a (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    (span_of_finset_pairwise (Finset.range (n + 1)) fun j => span_of_finset_pairwise (Finset.range (n + 1)) fun j' => S.G (cone_cross_term p a c j j') n j E) =
      mollifier_function_construction S n a E := by
  have hγ : ∀ j j', polynomial_function_family p (cone_cross_term p a c j j') := cross_term_satisfies_property ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), polynomial_function_family p γ → l ≤ n → ∀ E : saturation_set → ZMod (p ^ n),
      Cone (S.def_dense_subspace_set n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.cone_nonempty_and_members_in_E hE).1
  rw [finsum_range_succ_zero hK (g := fun j => span_of_finset_pairwise (Finset.range (n + 1)) fun j' => S.G (cone_cross_term p a c j j') n j E) n
    fun j hj => cone_sum_in_cone hK fun j' _ => gen _ _ (hγ _ _) hj E]
  rw [modular_pair_constructions.finset_sum_zero (s := Finset.range (n + 1)) (u := fun j' => S.G (cone_cross_term p a c 0 j') n 0 E)
    fun j' _ => S.G_at_zero_vanishes (hγ _ _) hE, midpoint_zero_left]
  unfold mollifier_function_construction
  refine probabilistic_independence_bounds.finite_sum_congruence_scaled_grid_lattice_3 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [cone_decomposition_a ha hc m, S.g_finite_additivity (fun j' _ => hγ _ _) (by omega) hE]

private theorem cone_decompose_c (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    (span_of_finset_pairwise (Finset.range (n + 1)) fun j => span_of_finset_pairwise (Finset.range (n + 1)) fun j' => S.G (cone_cross_term p a c j j') n j' E) =
      mollifier_function_construction S n c E := by
  have hγ : ∀ j j', polynomial_function_family p (cone_cross_term p a c j j') := cross_term_satisfies_property ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), polynomial_function_family p γ → l ≤ n → ∀ E : saturation_set → ZMod (p ^ n),
      Cone (S.def_dense_subspace_set n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.cone_nonempty_and_members_in_E hE).1
  rw [cone_double_sum_swap hK (Finset.range (n + 1)) (Finset.range (n + 1))
    (f := fun j j' => S.G (cone_cross_term p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
  rw [finsum_range_succ_zero hK (g := fun j' => span_of_finset_pairwise (Finset.range (n + 1)) fun j => S.G (cone_cross_term p a c j j') n j' E) n
    fun j' hj' => cone_sum_in_cone hK fun j _ => gen _ _ (hγ _ _) hj' E]
  rw [modular_pair_constructions.finset_sum_zero (s := Finset.range (n + 1)) (u := fun j => S.G (cone_cross_term p a c j 0) n 0 E)
    fun j _ => S.G_at_zero_vanishes (hγ _ _) hE, midpoint_zero_left]
  unfold mollifier_function_construction
  refine probabilistic_independence_bounds.finite_sum_congruence_scaled_grid_lattice_3 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [cone_decomposition_c ha hc m, S.g_finite_additivity (fun j _ => hγ _ _) (by omega) hE]

private theorem cone_sup_decomposition (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {L L' : saturation_set → ZMod (p ^ n)}
    (hU : proper_analytic_action_data (pair_height_add L L')) :
    mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L' = span_of_finset_pairwise (Finset.range (n + 1)) fun j => span_of_finset_pairwise (Finset.range (n + 1))
      fun j' => S.G (cone_cross_term p a c j j') n j L ⊞₂ S.G (cone_cross_term p a c j j') n j' L' := by
  obtain ⟨ℒ, convex_set_exists, h₁, h₂⟩ := pair_in_compact_set_at_special_points S hU
  have hγ : ∀ j j', polynomial_function_family p (cone_cross_term p a c j j') := cross_term_satisfies_property ha hc
  have m₁ : ∀ j ∈ Finset.range (n + 1), ∀ j', S.G (cone_cross_term p a c j j') n j L ∈ ℒ := fun j hj j' =>
    h₁ _ (Cone.gen (Or.inl ⟨_, j, hγ j j', by simp at hj; omega, rfl⟩))
  have m₂ : ∀ j' ∈ Finset.range (n + 1), ∀ j, S.G (cone_cross_term p a c j j') n j' L' ∈ ℒ := fun j' hj' j =>
    h₂ _ (Cone.gen (Or.inl ⟨_, j', hγ j j', by simp at hj'; omega, rfl⟩))
  rw [← cone_decompose_a S ha hc hU.prod_fst_x, ← cone_decompose_c S ha hc hU.snd,
    ← convex_hull_like_set.finset_sum_distributes_over_binary_op convex_set_exists (fun j hj => cone_sum_in_cone convex_set_exists fun j' _ => m₁ j hj j')
      (fun j _ => cone_sum_in_cone convex_set_exists fun j' hj' => m₂ j' hj' j)]
  refine probabilistic_independence_bounds.finite_sum_congruence_scaled_grid_lattice_3 fun j hj => ?_
  exact (convex_hull_like_set.finset_sum_distributes_over_binary_op convex_set_exists (fun j' _ => m₁ j hj j') (fun j' hj' => m₂ j' hj' j)).symm

private theorem idempotent_cone_evaluation_decomposition_2 (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (j j' : ℕ) :
    additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_cross_term p a c j j') = cone_cross_term p a c j j' := by
  funext μ
  rw [cone_eval_on_support]
  split_ifs with hμ
  · rfl
  · exact ((cross_term_satisfies_property ha hc j j').2 μ hμ).symm

omit [Fact p.Prime] in
private theorem cone_ball {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : decreasing_truncated_sequence_prop n (truncate_at_j j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact hm
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact hB μ
    · simp
  · unfold truncate_at_j; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold truncate_at_j; simp [show ¬ m < j by omega]

omit [Fact p.Prime] in
private theorem finite_product_vn_bound {γ : ℝ → ℝ≥0} {j j' : ℕ} (h : j' ≤ j) (i : ℕ) (μ : ℝ) :
    truncate_at_j j' γ i μ ≤ truncate_at_j j γ i μ := by
  unfold truncate_at_j; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp

theorem cone_sup_lower_bound_general (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hint : ∀ m, ∀ μ ∈ support_interval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    inner_product_of_Z_up p n (a + c) e + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (b m - e m)) ≤
      fin_sum_inclusion (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L') (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := coordinate_expansion_is_polynomial hE g hg
  have h_remainder_18 : ∀ i, ∀ μ ∈ support_interval p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rw [cone_sup_decomposition S ha hc hU, hermitian_trace_form_symmetric, ← cone_double_sum_identity ha hc hb he h_remainder_18]
  refine le_trans ?_ (pairing_finset_sum _ _ _)
  refine Finset.sum_le_sum fun j hj => le_trans ?_ (pairing_finset_sum _ _ _)
  refine Finset.sum_le_sum fun j' hj' => ?_
  simp only [Finset.mem_range] at hj hj'
  have h_card_sum_2 : Measurable (cone_cross_term p a c j j') := (cross_term_satisfies_property (p := p) ha hc j j').1.1
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  set B := max A C
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ μ, cone_cross_term p a c j j' μ ≤ B := fun μ =>
    calc cone_cross_term p a c j j' μ ≤ cone_element_selector p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ cone_element_selector p a c 0 μ := evaluation_antitone_in_index ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [cone_element_selector, ↓reduceIte]
        exact max_le_max ((le_each_member _ μ).trans (hA 0 μ)) ((le_each_member _ μ).trans (hC 0 μ))
  have hbl : ∀ {k : ℕ} {F : saturation_set → ZMod (p ^ n)}, k ≤ n → proper_analytic_action_data F →
      S.G (cone_cross_term p a c j j') n k F = mollifier_function_construction S n (truncate_at_j k (cone_cross_term p a c j j')) F := fun hk hF => by
    rw [cone_measurable_function_identity S h_card_sum_2 ⟨B, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ hk hF, idempotent_cone_evaluation_decomposition_2 ha hc]
  rw [hermitian_trace_form_symmetric, hbl (by omega) hU.prod_fst_x, hbl (by omega) hU.snd]
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact cone_sup_lower_bound S (cone_ball h_card_sum_2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by omega)) (cone_ball h_card_sum_2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by omega))
      (fun i μ _ => finite_product_vn_bound h i μ) hb he hint hE g hg w
  · rw [max_eq_right h, min_eq_left h, op_commutativity]
    have hg' : IsUnit (Matrix.of ![g 1, g 0]).det := by
      rw [Matrix.det_fin_two] at hg ⊢
      have h' : Matrix.of ![g 1, g 0] 0 0 * Matrix.of ![g 1, g 0] 1 1 -
          Matrix.of ![g 1, g 0] 0 1 * Matrix.of ![g 1, g 0] 1 0 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h']
      exact hg.neg
    exact cone_sup_lower_bound S (cone_ball h_card_sum_2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by omega)) (cone_ball h_card_sum_2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by omega))
      (fun i μ _ => finite_product_vn_bound h i μ) hb he hint hE (Matrix.of ![g 1, g 0]) hg' w

theorem cone_addition_formula (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hca : ∀ m, ∀ μ ∈ support_interval p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ support_interval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)}
    (hF : cone_relation E₁ E₂ v L L') {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    fin_sum_inclusion (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L') (cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ w) =
      inner_product_of_Z_up p n (a + c) e + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have h_remainder_18 : ∀ i, ∀ μ ∈ support_interval p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [inner_product_of_Z_up, Finset.range_zero, Finset.sum_empty, add_zero, cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection]
    rw [cone_sum_zero_at_zero S, cone_sum_zero_at_zero S, cone_sum_zero_at_zero S, cone_sum_zero_at_zero S, midpoint_zero_left]
    simp
  have hnot : ¬ cone_relation E₁ E₂ w (linear_combination_of_evaluations (g 0) ![E₁, E₂]) (linear_combination_of_evaluations (g 1) ![E₁, E₂]) := by
    rintro ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, h_log_height_7⟩ := character_decomposition_unit (E₁ := E₁) (E₂ := E₂) (Ne.symm hw)
    obtain ⟨ω, h1, h2⟩ := surjective_pairing (single_update_comb_eq (p := p) hE v).1 0 1
    have matrix_right_inverse := hu ω
    have matrix_left_inverse := hu' ω
    have hz : distribution_concentration_property p 0 (0 : ZMod (p ^ n)) = 0 := by simp [teichmuller_char_zero]
    rw [h1, hz, mul_zero] at matrix_right_inverse
    rw [h_log_height_7] at matrix_left_inverse
    simp only [h1, h2, mul_one, mul_zero, add_zero] at matrix_left_inverse
    rw [matrix_right_inverse] at matrix_left_inverse
    exact (mul_ne_zero u'.ne_zero (teichmuller_map_unit_nonzero hn β.isUnit)) matrix_left_inverse.symm
  rw [graded_piece_eq_inf_map S hn ha hc hca hb he h_remainder_18 hE g hg hnot]
  exact pairwise_meet_sum_decomposition ha hc hb he hca h_remainder_18

end additive_combinatorics_sieve.Cone
