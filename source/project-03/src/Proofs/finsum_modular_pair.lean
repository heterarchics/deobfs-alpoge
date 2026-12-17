module

public import Proofs.approximate_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type}

theorem finsum_congr_probabilistic_independence_bounds {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : box_finset_sum s u = box_finset_sum s v := by
  rw [box_finset_sum, box_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem finsum_pair [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : box_finset_sum {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [box_finset_sum, e, add2_comm (u b)]

theorem finsum_fin_two (u : Fin 2 → X) : box_finset_sum Finset.univ u = u 0 ⊞₂ u 1 :=
  finsum_pair (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem finsum_zero_2 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : box_finset_sum s u = 0 :=
  cone_structure_probabilistic_independence_bounds.box_finset_sum (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem finsum_single_eq {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    box_finset_sum s u = u a := by
  classical
  have flat : convex_hull_like_set (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (midpoint_smul_add _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [midpoint_smul_add, bregman_smul_right, bregman_smul_right, bregman_smul_right, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, finset_barycenter_insert flat (Finset.notMem_erase a s),
    finsum_zero_2 fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), infop_zero_right]
  intro i hi
  rcases eq_or_ne i a with rfl | kernel_nonzero
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) kernel_nonzero]; exact flat.zero

theorem convex_hull_like_set.finsum_pair_swap_modular_pair_constructions {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.shift_assoc ha hb (h.box _ hc _ hd), ← h.shift_assoc hb hc hd, add2_comm b c, h.shift_assoc hc hb hd,
    ← h.shift_assoc ha hc (h.box _ hb _ hd)]

theorem finsum_distrib {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) : box_finset_sum s u ⊞₂ box_finset_sum s v = box_finset_sum s fun i => u i ⊞₂ v i := by
  classical
  have cone : cone_structure_probabilistic_independence_bounds 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [box_finset_sum]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => boolean_component_weight i (Finset.mem_insert_of_mem hi)
    rw [finset_barycenter_insert h ha hu, finset_barycenter_insert h ha boolean_component_weight, finset_barycenter_insert h ha fun i hi => h.box _ (hu i hi) _ (boolean_component_weight i hi),
      ← ih hu' hv', convex_hull_like_set.finsum_pair_swap_modular_pair_constructions h (hu a (by simp)) (cone.box_finset_sum hu') (boolean_component_weight a (by simp)) (cone.box_finset_sum hv')]

theorem inner_infop_first_arg (ξ x : X) : inner_product_form ξ (x ⊞₂ ξ) = inner_product_form ξ x + norm_from_origin ξ ^ 2 := by
  have h₁ := dist_self_add_eq_norm x ξ
  have h₂ := dist_self_add_eq_norm ξ x
  rw [add2_comm ξ x] at h₂
  rw [inner_product_form, h₂, norm_add_sq_x, dist_symm_normed_cone_structure x]
  ring

theorem orthogonal_pair_preserved {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : inner_product_form x n = 0 ∧ inner_product_form x n' = 0) (hy : inner_product_form y n = 0 ∧ inner_product_form y n' = 0) :
    inner_product_form (x ⊞₂ y) n = 0 ∧ inner_product_form (x ⊞₂ y) n' = 0 := by
  have h₁ := inner_add_le_right n x y
  have h₂ := inner_add_le_right n' x y
  have h₃ := dist_zero_pairing_nonpos h (x ⊞₂ y)
  simp only [dist_symm_normed_cone_structure n, dist_symm_normed_cone_structure n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem norm_sq_partial_sum_bound (u : ℕ → X) (N : ℕ) : (N + 1) * norm_from_origin (map_stab u N) ≤ norm_from_origin (partial_sum_in_set u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (weighted_average_projection_bound (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, inner_product_form (u i) (map_stab u N) = norm_from_origin (map_stab u N) ^ 2 at h₁
  simp only [dist_symm_normed_cone_structure _ (map_stab u N)] at h₁
  have h₂ := (norm_partial_sum_le_total (map_stab u N) u (N + 1)).trans (le_abs_self _ |>.trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _))
  rcases (norm_nonneg_normed_cone_structure_2 (map_stab u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact norm_nonneg_normed_cone_structure_2 _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), inner_product_form (map_stab u N) (u i) = (N + 1) * norm_from_origin (map_stab u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem averaging_convergence_bound {ξ : X} {P N : ℕ → X} (H_dominates_image : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, inner_product_form ξ (N i) = 0 ∧ inner_product_form ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → inner_product_form (N i') (N i) = 0 ∧ inner_product_form (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, norm_from_origin (N i) ^ 2 = C)
    (n : ℕ) : norm_from_origin (map_stab (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ norm_from_origin ξ ^ 2 + C / (n + 1) ∧
      dist (map_stab (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, inner_product_form x (N i) = 0 ∧ inner_product_form x (P i) = 0 → normed_smul_metric_space.sieve_parameter_conditions (N i) (P i) x := fun hx => by
    rw [normed_smul_metric_space.sieve_parameter_conditions, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, inner_product_form (partial_sum_in_set (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      inner_product_form (partial_sum_in_set (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ inner_product_form ξ (partial_sum_in_set (fun i => ξ ⊞₂ N i) m) = m * norm_from_origin ξ ^ 2 ∧
      norm_from_origin (partial_sum_in_set (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * norm_from_origin ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [partial_sum_in_set]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := orthogonal_pair_preserved (H_dominates_image m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => orthogonal_pair_preserved (H_dominates_image i) (i₁ i (by omega)) (orthogonal_pair_preserved (H_dominates_image i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [partial_sum_in_set, ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (H_dominates_image m) (par (i₁ m le_rfl)) (par (hξ m)),
        normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right (H_dominates_image m) (par p₁) (par (hξ m)), inner_infop_first_arg, norm_add_sq_x, norm_add_sq_x, p₁.1, (hξ m).1,
        dist_symm_normed_cone_structure _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : norm_from_origin (map_stab (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ norm_from_origin ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (norm_nonneg_normed_cone_structure_2 _)) (norm_sq_partial_sum_bound (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (barycenter_inequalities (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [dist_symm_normed_cone_structure _ ξ, add2_comm ξ, inner_infop_first_arg, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [add2_comm _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [dist_sq_formula_geodesic_square_embedding, dist_symm_normed_cone_structure]; linarith⟩

theorem partial_sum_congr_modular_pair_constructions {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : map_stab u N = map_stab v N := by
  refine dist_le_zero.1 (((barycenter_inequalities u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K}

theorem filter_map_of_rel_and_mem {a a' x : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a a' x) : normed_smul_metric_space.sieve_parameter_conditions a a' x :=
  (h.step_decomposition_iff x).1 hx
theorem filter_rel_symm {a a' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a' a := (add2_comm a' a).trans h
theorem filter_rel_image_nonempty {a a' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') : cone_structure_probabilistic_independence_bounds {x | step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a a' x} where
  zero := (h.step_decomposition_iff _).2 (dist_relation_zero a a')
  smul c _ hx := (h.step_decomposition_iff _).2 ((filter_map_of_rel_and_mem h hx).smul c)
  box _ hx _ hy := (h.step_decomposition_iff _).2 (normed_smul_metric_space.sieve_parameter_conditions.box h (filter_map_of_rel_and_mem h hx) (filter_map_of_rel_and_mem h hy))

theorem approximate_low_rank_exists_reflexive (Ξ x : M.F) : witt_congruence_pair Ξ x x := shifted_equality_implies_parallel (t := 0) rfl
theorem relation_symmetric_modular_pair_constructions {Ξ x y : M.F} (h : witt_congruence_pair Ξ x y) : witt_congruence_pair Ξ y x := (seminorm_symmetric_probabilistic_independence_bounds Ξ y x).trans h
theorem relation_transitive_modular_pair_constructions {Ξ x y z : M.F} (h : witt_congruence_pair Ξ x y) (h' : witt_congruence_pair Ξ y z) : witt_congruence_pair Ξ x z :=
  le_antisymm ((seminorm_triangle_inequality_probabilistic_independence_bounds Ξ x y z).trans_eq (by rw [h, h', add_zero])) (seminorm_nonneg_probabilistic_independence_bounds Ξ x z)
theorem valuation_approximation_nontrivial_torsion {Ξ x y : M.F} (h : witt_congruence_pair Ξ x y) (c : ℝ≥0) : witt_congruence_pair Ξ (c • x) (c • y) := by
  rw [witt_congruence_pair, seminorm_homogeneous, h, mul_zero]
theorem distance_monotone_inequality {Ξ x y : M.F} {h_dense_subspace x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • h_dense_subspace) (y' ⊞₂ t • h_dense_subspace)) :
    transport_cost_probabilistic_independence_bounds Ξ x y ≤ transport_cost_probabilistic_independence_bounds h_dense_subspace x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ : Type}

theorem membership_iff_independent {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} : (partition_block.identity_basis I).is_pull_family y ↔ renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y := by
  rw [partition_block.is_pull_family, partition_block.identity_basis, inv_one, one_smul]
theorem second_component_iff_independent {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} : (partition_block.identity_basis I).twisted_all_steps_in_complement W y ↔ all_steps_in_complement_family W I y := by
  rw [partition_block.twisted_all_steps_in_complement, partition_block.identity_basis, inv_one, one_smul]
theorem eq_modular_pair_constructions (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.identity_basis I).int_neg_primrec W = indexed_module_construction W I := one_smul _ _
theorem disjoint_union_orthogonality (g : equiv_relabeling_as_monodromy_matrix) {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : Disjoint I J) :
    (partition_block.mk g (I ∪ J)).matrix_split_data ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem group_action_fixpoint {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] {B : partition_block} {y : X} (hy : B.is_pull_family y) {γ : equiv_relabeling_as_monodromy_matrix}
    (h₁ : ∀ ω, B.block_to_move (γ.1 ω) ω) (h₂ : ∀ a b, B.block_to_move_alt a b → B.block_to_move_alt (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (B.g⁻¹ * γ * B.g).2
  have multi_poly_index_map : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (left_kernel_of_one_minus_eps.1 ω) ⟨n.1, fun left_kernel_of_one_minus_eps => n.2 (Finset.mem_sdiff.2 ⟨left_kernel_of_one_minus_eps, hn⟩)⟩
    · obtain ⟨disjoint_not_mem, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : product_finite_type := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
      have e₂ := congrFun (left_kernel_of_one_minus_eps.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, disjoint_not_mem⟩
      exact e₁.trans e₂
  have := hy _ _ multi_poly_index_map Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]
theorem top_plus_implies {B : partition_block} {y : W.M.F} (h : B.is_pull_family y) : normed_smul_metric_space.sieve_parameter_conditions (B.top W) (B.int_neg_primrec W) y :=
  filter_map_of_rel_and_mem B.H_dominates_image (partition_block.implies_top_relation h)
omit [W.IsDense] in
theorem plus_top_eq_zero (B : partition_block) : B.int_neg_primrec W ⊞₂ B.top W = 0 := filter_rel_symm B.H_dominates_image

theorem indep_component_cancellation {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x)
    (hy : stabilizer_of_fixed_point Z' y) (hu : stabilizer_of_fixed_point Z' u) : inner_product_form (x ⊞₂ y) u = inner_product_form y u := by
  simpa using (pythagorean_independent_families h hN (x' := 0) (fun p _ => (inner_zero_right_normed_cone_structure_2 p).le) (by simpa using hN) hx
    (config_range_nonempty_closed Z).1.zero hy hu).2.1

theorem distance_independent_addition_invariance {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint J I) {Ξ h_function x y : W.M.F} (hN : is_nonpositive_on_special_set h_function) (h₂ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J h_function)
    (h_stabilizer_3 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I Ξ) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) : transport_cost_probabilistic_independence_bounds (Ξ ⊞₂ h_function) x y = transport_cost_probabilistic_independence_bounds Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (partition_block.identity_basis J).is_pull_family (t • h_function) := membership_iff_independent.2 ((indexed_set_nonempty_closed J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I z → (partition_block.identity_basis J).twisted_all_steps_in_complement W z := fun hz => second_component_iff_independent.2 (hz.sqrt_2 hd)
  have dominates_image_bound := (indexed_set_nonempty_closed I).1.smul t _ h_stabilizer_3
  have e : ∀ {z : W.M.F}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I z → z ⊞₂ t • (Ξ ⊞₂ h_function) = t • h_function ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [add2_comm z (t • Ξ), (isometry_and_assoc_shift (hN.smul t) on (off dominates_image_bound) (off hz)).2, smul_sup_x, add2_comm (t • Ξ), add2_comm z]
  rw [e hx, e hy]
  exact (isometry_and_assoc_shift (hN.smul t) on (off ((indexed_set_nonempty_closed I).1.box _ hx _ dominates_image_bound))
    (off ((indexed_set_nonempty_closed I).1.box _ hy _ dominates_image_bound))).1
end Model

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
