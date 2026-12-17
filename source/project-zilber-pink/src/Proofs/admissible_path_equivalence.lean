module
public import Proofs.lattice_weight_antitone
import Proofs.step_function_derivatives
import Proofs.size_index_type_instances

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

namespace path_x
open step_function_integral
variable {I I' : Finset N} {x x' y : path_x N}

private lemma F_eq_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (matrix_eq_entrywise I (submodule_family_from_aux I))) : (F (submodule_family_from_aux I)).threshold_time I r = 1 := by
  rw [indicator_derivative_is_step le_rfl hr]; simp [hr.2]

private lemma N_eq_zero {r : ℝ} (hr : r ∈ Set.Ioc 0 (matrix_eq_entrywise I (submodule_family_from_aux I))) : (integrable_zero_2 : path_x N).threshold_time I r = 0 := by
  rw [integrable_zero_2, indicator_derivative_is_step le_top hr, top_eq_zero_adapted_process_renaming]; simp [not_le.2 hr.1]

private lemma top_eq_neg_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (matrix_eq_entrywise I (submodule_family_from_aux I))) : (transcendence_degree ⊤ I).threshold_time I r = -1 := by
  have e := lift_adds_to_derivative (map_preserves_support_admissible_path_inner_product (I := I) le_top) 1 hr
  rw [lift_one_top, N_eq_zero hr] at e
  linarith

private lemma self_inner_nonneg (I : Finset N) (x : path_x N) : 0 ≤ pairing_formula_via_coefficients I x x :=
  intervalIntegral.integral_nonneg (weight_nonneg_entropy_decomposition_determinant _ _) fun _ _ => mul_self_nonneg _

theorem comparable_admissible_path_inner_product.symm (h : comparable_admissible_path_inner_product I x x') : comparable_admissible_path_inner_product I x' x := relation_symmetric_step_function_integral h

theorem is_valid_path.of_positive_scalars (h : x.is_valid_path I) {ξ index_map_2 : ℝ} (hξ : 0 < ξ) (neg_varpi_le_xi : 0 < index_map_2) :
    comparable_admissible_path_inner_product I (x.scaling ξ) (x.scaling index_map_2) :=
  ⟨h.scaling hξ, h.scaling neg_varpi_le_xi, fun s t =>
    (le_total (s / ξ) (t / index_map_2)).imp (fun e => eval_monotone_step_function_integral h e) fun e => eval_monotone_step_function_integral h e⟩

theorem is_valid_path.is_admissible_implies_is_equivalent (h : x.is_valid_path I) : comparable_admissible_path_inner_product I x integrable_zero_2 :=
  ⟨h, monotone_on_empty, fun s t => by rw [eval_piecewise]; exact conditional_comparable (adapted_2 x I s) _⟩

theorem comparable_admissible_path_inner_product.lift' (h : comparable_admissible_path_inner_product I x x') {ϱ bound_3 : ℝ} (h_kernel_cond : 0 ≤ ϱ) (le_2 : 0 ≤ bound_3) :
    comparable_admissible_path_inner_product I (x.lift ϱ I) (x'.lift bound_3 I) :=
  ⟨h.1.lift h_kernel_cond, h.2.1.lift le_2, fun s t => by rw [lift_eval_shift, lift_eval_shift]; exact h.2.2 _ _⟩

theorem is_valid_path.lift_properties (h : x.is_valid_path I) {ϱ bound_3 : ℝ} (h_kernel_cond : 0 ≤ ϱ) (le_2 : 0 ≤ bound_3) :
    comparable_admissible_path_inner_product I (x.lift ϱ I) (x.lift bound_3 I) ∧ comparable_admissible_path_inner_product I (x.lift ϱ I) (F (submodule_family_from_aux I)) ∧
      comparable_admissible_path_inner_product I x (transcendence_degree ⊤ I) :=
  ⟨implies_refl_public h |>.lift' h_kernel_cond le_2,
    ⟨h.lift h_kernel_cond, map_F_preserves_support le_rfl, fun s t => by rw [F_bot_eval_piecewise]; exact conditional_comparable (adapted_2 _ I s) _⟩,
    ⟨h, map_preserves_support_admissible_path_inner_product le_top, fun s t => by rw [top_lift_eval_piecewise]; exact conditional_comparable (adapted_2 x I s) _⟩⟩

theorem comparable_admissible_path_inner_product.lift (h : comparable_admissible_path_inner_product I x x') {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) :
    comparable_admissible_path_inner_product I (x.lift ϱ I) (x'.lift ϱ I) ∧ distance_x I (x.lift ϱ I) (x'.lift ϱ I) = distance_x I x x' := by
  refine ⟨h.lift' h_kernel_cond h_kernel_cond, ?_⟩
  unfold distance_x
  rw [integral_congruence_on_interval fun r hr => by rw [lift_adds_to_derivative h.1 ϱ hr, lift_adds_to_derivative h.2.1 ϱ hr, add_sub_add_left_eq_sub]]

theorem scaling_admissible_path_inner_product (x x' : path_x N) {ξ index_map_2 : ℝ} (hξ : 0 < ξ) (neg_varpi_le_xi : 0 < index_map_2) :
    pairing_formula_via_coefficients I (x.scaling ξ) (x'.scaling index_map_2) = ξ * index_map_2 * pairing_formula_via_coefficients I x x' := by
  simp only [pairing_formula_via_coefficients, scaled_derivative_linearity _ hξ, scaled_derivative_linearity _ neg_varpi_le_xi, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

theorem comparable_admissible_path_inner_product.scaling (h : comparable_admissible_path_inner_product I x x') {ξ index_map_2 : ℝ} (hξ : 0 < ξ) (neg_varpi_le_xi : 0 < index_map_2) :
    comparable_admissible_path_inner_product I (x.scaling ξ) (x'.scaling index_map_2) ∧ pairing_formula_via_coefficients I (x.scaling ξ) (x'.scaling index_map_2) = ξ * index_map_2 * pairing_formula_via_coefficients I x x' :=
  ⟨⟨h.1.scaling hξ, h.2.1.scaling neg_varpi_le_xi, fun s t => h.2.2 (s / ξ) (t / index_map_2)⟩, scaling_admissible_path_inner_product x x' hξ neg_varpi_le_xi⟩

theorem F_monotonicity {Y Y' : tree_node_tree_pullback_submodule N} (h : Y.is_pull_family I) (le : Y ≤ Y') :
    comparable_admissible_path_inner_product I (F Y) (F Y') ∧ pairing_formula_via_coefficients I (F Y) (F Y') = matrix_eq_entrywise I Y' := by
  have h' : Y'.is_pull_family I := le_trans h le
  refine ⟨⟨map_F_preserves_support h, map_F_preserves_support h', fun s t => ?_⟩, derivative_difference_on_interval h le⟩
  rw [F_eval_piecewise h, F_eval_piecewise h']
  split_ifs <;> first
    | exact Or.inl le_rfl | exact Or.inl le | exact Or.inl h | exact Or.inl h' | exact Or.inl le_top
    | exact Or.inr h | exact Or.inr h' | exact Or.inr le_top

theorem interval_independence (h : comparable_admissible_path_inner_product I x x') (h' : comparable_admissible_path_inner_product I' x x') : pairing_formula_via_coefficients I x x' = pairing_formula_via_coefficients I' x x' := by
  have hx := h.1.convex_inter h'.1
  have hx' := h.2.1.convex_inter h'.2.1
  rw [integral_invariant_under_domain_extension hx hx' Finset.inter_subset_left h, integral_invariant_under_domain_extension hx hx' Finset.inter_subset_right h']

theorem symmetry_admissible_path_inner_product (I : Finset N) (x x' : path_x N) : pairing_formula_via_coefficients I x x' = pairing_formula_via_coefficients I x' x := by
  simp only [pairing_formula_via_coefficients]; congr 1; ext r; ring

private lemma integral_formula_admissible_path_inner_product (I : Finset N) (x x' : path_x N) :
    pairing_formula_via_coefficients I x x' = ∫ r in (0 : ℝ)..matrix_eq_entrywise I (submodule_family_from_aux I), inverse_level_set_sup (is_orthogonal_to_span_generalized I x) r * inverse_level_set_sup (is_orthogonal_to_span_generalized I x') r := by
  simp only [pairing_formula_via_coefficients, eq_step_function]

theorem squared_expansion_admissible_path_inner_product (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    distance_x I x x' ^ 2 = pairing_formula_via_coefficients I x x + pairing_formula_via_coefficients I x' x' - 2 * pairing_formula_via_coefficients I x x' := by
  rw [distance_x, Real.sq_sqrt (intervalIntegral.integral_nonneg (weight_nonneg_entropy_decomposition_determinant _ _) fun _ _ => sq_nonneg _)]
  simp only [integral_formula_admissible_path_inner_product, eq_step_function]
  have := (antitone_on_interval h).sq_diff_integral_expansion_probabilistic_independence_bounds_3 (antitone_on_interval h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]

theorem cauchy_schwarz (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    pairing_formula_via_coefficients I x x' ^ 2 ≤ pairing_formula_via_coefficients I x x * pairing_formula_via_coefficients I x' x' := by
  simp only [integral_formula_admissible_path_inner_product]; exact (antitone_on_interval h).cauchy_schwarz_inequality_step_function_measure (antitone_on_interval h')

set_option linter.unusedVariables false in
theorem lift_linearity (h : x.is_valid_path I) (h' : x'.is_valid_path I) {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) :
    pairing_formula_via_coefficients I (x.lift ϱ I) x' = ϱ * pairing_formula_via_coefficients I (F (submodule_family_from_aux I)) x' + pairing_formula_via_coefficients I x x' := by
  have e : pairing_formula_via_coefficients I (x.lift ϱ I) x' = ∫ r in (0 : ℝ)..matrix_eq_entrywise I (submodule_family_from_aux I),
      (ϱ * ((F (submodule_family_from_aux I)).threshold_time I r * x'.threshold_time I r) + x.threshold_time I r * x'.threshold_time I r) := by
    unfold pairing_formula_via_coefficients
    exact integral_congruence_on_interval fun r hr => by rw [lift_adds_to_derivative h ϱ hr, F_eq_one hr]; ring
  have i₁ := (antitone_on_interval (map_F_preserves_support (I := I) le_rfl)).product_interval_integrable (antitone_on_interval h')
  have i₂ := (antitone_on_interval h).product_interval_integrable (antitone_on_interval h')
  simp only [← eq_step_function] at i₁ i₂
  rw [e, intervalIntegral.integral_add (i₁.const_mul ϱ) i₂, intervalIntegral.integral_const_mul]
  rfl

set_option linter.unusedVariables false in
theorem top_negation (h : x.is_valid_path I) : pairing_formula_via_coefficients I (transcendence_degree ⊤ I) x = -pairing_formula_via_coefficients I (F (submodule_family_from_aux I)) x := by
  unfold pairing_formula_via_coefficients
  rw [← intervalIntegral.integral_neg]
  exact integral_congruence_on_interval fun r hr => by rw [top_eq_neg_one hr, F_eq_one hr]; ring

open Classical in
def norm (x : path_x N) : ℝ := if h : x.exact_normal_structure then √(pairing_formula_via_coefficients h.choose x x) else 0

theorem norm_nonneg_admissible_path_inner_product_3 (x : path_x N) : 0 ≤ x.norm := by
  unfold norm
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem is_valid_path.norm_sq_eq_inner_self_admissible_path_inner_product (h : x.is_valid_path I) : x.norm ^ 2 = pairing_formula_via_coefficients I x x := by
  have hp : x.exact_normal_structure := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  rw [Real.sq_sqrt (self_inner_nonneg _ _)]
  exact interval_independence (implies_refl_public hp.choose_spec) (implies_refl_public h)

private lemma norm_eq_of_sq_eq {b : ℝ} (hb : 0 ≤ b) (e : x.norm ^ 2 = b ^ 2) : x.norm = b := by
  rw [← Real.sqrt_sq (norm_nonneg_admissible_path_inner_product_3 x), e, Real.sqrt_sq hb]

theorem norm_zero_admissible_path_inner_product_3 : (integrable_zero_2 : path_x N).norm = 0 :=
  norm_eq_of_sq_eq le_rfl <| by rw [(monotone_on_empty (I := (∅ : Finset N))).norm_sq_eq_inner_self_admissible_path_inner_product, derivative_of_zero_is_zero]; ring

theorem exact_normal_structure.norm_eq_zero_iff_eq_zero_x (h : x.exact_normal_structure) : x.norm = 0 ↔ x = integrable_zero_2 := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun h0 => zero_eval_implies_trivial hI ?_, fun e => e ▸ norm_zero_admissible_path_inner_product_3⟩
  rw [← hI.norm_sq_eq_inner_self_admissible_path_inner_product, h0]; ring

theorem exact_normal_structure.norm_smul_admissible_path_inner_product_3 (h : x.exact_normal_structure) {ξ : ℝ} (hξ : 0 < ξ) : (x.scaling ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  refine norm_eq_of_sq_eq (mul_nonneg hξ.le (norm_nonneg_admissible_path_inner_product_3 _)) ?_
  rw [(hI.scaling hξ).norm_sq_eq_inner_self_admissible_path_inner_product, scaling_admissible_path_inner_product _ _ hξ hξ, mul_pow, hI.norm_sq_eq_inner_self_admissible_path_inner_product]; ring

theorem exact_normal_structure.norm_perm_invariant_admissible_path_inner_product_3 (h : x.exact_normal_structure) {g : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hg
  have hK := left_kernel_of_one_minus_eps.mono (Finset.subset_union_right (s₁ := I))
  have hx := hI.support_mono_union (Finset.subset_union_left (s₂ := J))
  refine norm_eq_of_sq_eq (norm_nonneg_admissible_path_inner_product_3 _) ?_
  rw [(hx.move hK.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.1 hK.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.2).norm_sq_eq_inner_self_admissible_path_inner_product, hx.norm_sq_eq_inner_self_admissible_path_inner_product]
  simp only [pairing_formula_via_coefficients, move_preserves_step_function_integral hK]

theorem norm_sq_add_disjoint (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq_eq_inner_self_admissible_path_inner_product, integral_additive_on_disjoint_union h h' hd, h.norm_sq_eq_inner_self_admissible_path_inner_product, h'.norm_sq_eq_inner_self_admissible_path_inner_product]

theorem is_valid_path.inner_smul_smul_admissible_path_inner_product (h : x.is_valid_path I) {ξ index_map_2 : ℝ} (hξ : 0 < ξ) (neg_varpi_le_xi : 0 < index_map_2) :
    distance_x I (x.scaling ξ) (x.scaling index_map_2) = |ξ - index_map_2| * x.norm := by
  have e : distance_x I (x.scaling ξ) (x.scaling index_map_2) = √((ξ - index_map_2) ^ 2 * pairing_formula_via_coefficients I x x) := by
    simp only [distance_x, pairing_formula_via_coefficients, scaled_derivative_linearity _ hξ, scaled_derivative_linearity _ neg_varpi_le_xi, ← intervalIntegral.integral_const_mul]
    congr 2; ext r; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← h.norm_sq_eq_inner_self_admissible_path_inner_product, Real.sqrt_sq (norm_nonneg_admissible_path_inner_product_3 _)]

theorem is_valid_path.inner_self_zero (h : x.is_valid_path I) : distance_x I x integrable_zero_2 = x.norm := by
  rw [← Real.sqrt_sq (norm_nonneg_admissible_path_inner_product_3 x), h.norm_sq_eq_inner_self_admissible_path_inner_product, distance_x, pairing_formula_via_coefficients]
  congr 1
  exact integral_congruence_on_interval fun r hr => by rw [N_eq_zero hr]; ring

theorem finsum_support_norm_sq_pairwise_disjoint {J : Type} (s : Finset J) (x : J → path_x N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).is_valid_path (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (height_sum_le_bounded_arithmetic_instances_3 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [bind_empty_eq_zero, norm_zero_admissible_path_inner_product_3]; simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, (x i).is_valid_path (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hds : (s : Set J).PairwiseDisjoint A := hd.subset (by simp)
    have hdj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
    rw [bind_insert_eq_add, norm_sq_add_disjoint (h j (Finset.mem_insert_self _ _)) (bind_support_subset s x A hs hds) hdj, ih hs hds,
      Finset.sum_insert hj]
end path_x

open path_x in
theorem decomposition_data_entropy_decomposition_determinant.norm_pow_eq_list_norm {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant}
    (h : ∀ j, (x j).is_valid_path (c.I j)) :
    (c.pow x).norm = (path_x.list_sum_admissible_path_inner_product (List.ofFn x)).norm := by
  classical
  have hm : ∀ j k, ((x j).move (c.g j k).1).is_valid_path (c.I' j k) := fun j k => (h j).move (c.sieve_swap_invariance j k) (c.h_move_eq j k)
  have hB : ∀ j, (height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun k => (x j).move (c.g j k).1).is_valid_path (Finset.univ.biUnion (c.I' j)) := fun j =>
    bind_support_subset _ _ _ (fun k _ => hm j k) fun k _ k' _ hk => c.places_coprime fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hq : ∀ j, (0 : ℝ) < 1 / √(c.q j) := fun j => by have := c.pos j; positivity
  refine norm_eq_of_sq_eq (norm_nonneg_admissible_path_inner_product_3 _) ?_
  simp only [decomposition_data_entropy_decomposition_determinant.pow, list_ofFn_bind_eq_finset_bind]
  rw [finsum_support_norm_sq_pairwise_disjoint _ _ _ (fun j _ => (hB j).scaling (hq j)) fun j _ j' _ hj =>
      (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ =>
        c.places_coprime fun e => hj (Sigma.mk.inj_iff.1 e).1,
    finsum_support_norm_sq_pairwise_disjoint _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.disjoint_spans_preserved hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have zero_character_bounded_denominator : (c.q j : ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  rw [exact_normal_structure.norm_smul_admissible_path_inner_product_3 ⟨_, hB j⟩ (hq j), mul_pow, finsum_support_norm_sq_pairwise_disjoint _ _ _ (fun k _ => hm j k)
      fun k _ k' _ hk => c.places_coprime fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  simp only [exact_normal_structure.norm_perm_invariant_admissible_path_inner_product_3 ⟨_, h j⟩ (c.g _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

open path_x in
theorem weighted_finset_structure.norm_preserved_by_W (W : weighted_finset_structure) {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.exact_normal_structure) : (W.cauchy_approximation x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  have hcp : ∀ c, (x.support_image c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := exists_move_matching_shifted_image c I
    rw [hg x hI]; exact exact_normal_structure.norm_perm_invariant_admissible_path_inner_product_3 ⟨I, hI⟩ g.2
  refine norm_eq_of_sq_eq (norm_nonneg_admissible_path_inner_product_3 _) ?_
  rw [weighted_finset_structure.cauchy_approximation, finsum_support_norm_sq_pairwise_disjoint _ _ (fun c => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) (fun c hc => (hI.support_image c).scaling (W.pos c hc))
    fun c _ c' _ hcc => Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact hcc (pair_index_type_entropy_decomposition_determinant.bool_inj_injective e).1.symm]
  calc ∑ c ∈ W.s, ((x.support_image c).scaling (W.w c)).norm ^ 2 = ∑ c ∈ W.s, W.w c ^ 2 * x.norm ^ 2 :=
        Finset.sum_congr rfl fun c hc => by rw [exact_normal_structure.norm_smul_admissible_path_inner_product_3 ⟨_, hI.support_image c⟩ (W.pos c hc), mul_pow, hcp]
    _ = x.norm ^ 2 := by rw [← Finset.sum_mul, W.sq, one_mul]
end entropy_decomposition_determinant
