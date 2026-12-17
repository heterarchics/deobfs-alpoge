module

public import Proofs.probabilistic_independence_bounds_6

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions

open normed_smul_metric_space katet_metric_space

section Cone

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type}

private theorem foldr_single_exponent_evaluation [DecidableEq σ] {a : σ} {l : List σ} (hl : l.Nodup) {u : σ → X}
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = if a ∈ l then u a else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih hl.2 fun i hi => hu i (List.mem_cons_of_mem b hi)]
    by_cases hb : b = a
    · subst hb; simp [hl.1]
    · rw [hu b (List.mem_cons_self) hb, midpoint_zero_left]
      simp [Ne.symm hb]

theorem finite_sum_congruence_scaled_grid_lattice_3 {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) :
    span_of_finset_pairwise s u = span_of_finset_pairwise s v := by
  unfold span_of_finset_pairwise
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem finsum_pair_eq_add [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) :
    span_of_finset_pairwise {a, b} u = u a ⊞₂ u b := by
  have hlen : ({a, b} : Finset σ).toList.length = 2 := by simp [Finset.card_pair h]
  have hnd := ({a, b} : Finset σ).nodup_toList
  have hmem : ∀ x, x ∈ ({a, b} : Finset σ).toList ↔ x = a ∨ x = b := by simp
  unfold span_of_finset_pairwise
  match ({a, b} : Finset σ).toList, hlen, hnd, hmem with
  | [x, y], _, hnd, hmem =>
    have hxy : x ≠ y := by simpa using hnd
    have hx := (hmem x).1 (by simp)
    have hy := (hmem y).1 (by simp)
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, op_zero_right]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [op_commutativity]

theorem fin2_sum_eq_binary_op (u : Fin 2 → X) : span_of_finset_pairwise Finset.univ u = u 0 ⊞₂ u 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  exact finsum_pair_eq_add (by decide) u

theorem finset_sum_zero {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : span_of_finset_pairwise s u = 0 := by
  rw [finite_sum_congruence_scaled_grid_lattice_3 (v := fun _ => 0) h, span_of_finset_pairwise]
  induction s.toList <;> simp_all [op_zero_right]

theorem finprod_single {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X}
    (hu : ∀ i ∈ s, i ≠ a → u i = 0) : span_of_finset_pairwise s u = u a := by
  classical
  rw [span_of_finset_pairwise, foldr_single_exponent_evaluation s.nodup_toList fun i hi => hu i (Finset.mem_toList.1 hi),
    if_pos (Finset.mem_toList.2 ha)]

theorem convex_hull_like_set.box_add_rearrangement {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦)
    (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.shift_associativity ha hb (h.box c hc d hd), ← h.shift_associativity hb hc hd, op_commutativity b c,
    h.shift_associativity hc hb hd, ← h.shift_associativity ha hc (h.box b hb d hd)]

theorem finset_sum_distributes_over_binary_op {𝒦 : Set X} (h : convex_hull_like_set 𝒦) {s : Finset σ} {u v : σ → X}
    (hu : ∀ i ∈ s, u i ∈ 𝒦) (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) :
    span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise s v = span_of_finset_pairwise s fun i => u i ⊞₂ v i := by
  classical
  have hc : convex_cone_with_addition 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [span_of_finset_pairwise, op_zero_right]
  | insert a s ha ih =>
    have hs := fun {w : σ → X} (hw : ∀ i ∈ insert a s, w i ∈ 𝒦) i (hi : i ∈ s) =>
      hw i (Finset.mem_insert_of_mem hi)
    have ha' := Finset.mem_insert_self a s
    rw [weighted_avg_insert_decompose h ha hu, weighted_avg_insert_decompose h ha boolean_component_weight,
      weighted_avg_insert_decompose h ha fun i hi => h.box _ (hu i hi) _ (boolean_component_weight i hi),
      convex_hull_like_set.box_add_rearrangement h (hu a ha') (hc.span_of_finset_pairwise (hs hu)) (boolean_component_weight a ha') (hc.span_of_finset_pairwise (hs boolean_component_weight)),
      ih (hs hu) (hs boolean_component_weight)]

theorem inner_op_left (ξ x : X) : fin_sum_inclusion ξ (x ⊞₂ ξ) = fin_sum_inclusion ξ x + p_adic_norm_formula ξ ^ 2 := by
  rw [op_commutativity, fin_sum_inclusion, norm_sq_expansion, dist_op_right]
  ring

theorem orthogonality_preserved_under_sum {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : fin_sum_inclusion x n = 0 ∧ fin_sum_inclusion x n' = 0)
    (hy : fin_sum_inclusion y n = 0 ∧ fin_sum_inclusion y n' = 0) : fin_sum_inclusion (x ⊞₂ y) n = 0 ∧ fin_sum_inclusion (x ⊞₂ y) n' = 0 := by
  have e1 := additive_pairing n x y; have e2 := additive_pairing n' x y; have g_inverse_lipschitz := additive_pairing (x ⊞₂ y) n n'
  rw [h, inner_zero_right_normed_cone_structure_3] at g_inverse_lipschitz
  simp only [hermitian_trace_form_symmetric n, hermitian_trace_form_symmetric n'] at e1 e2
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem norm_partial_sum_bound_modular_pair_constructions (u : ℕ → X) (N : ℕ) : (N + 1) * p_adic_norm_formula (conjugate_tau u N) ≤ p_adic_norm_formula (average_in_convex_set u (N + 1)) := by
  have self := (weighted_barycenter_properties _ _ u
    (fun _ _ => by positivity : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1))
    (by simp; field_simp : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1)).2
  change ∑ i ∈ _, 1 / (N + 1 : ℝ) * fin_sum_inclusion (u i) (conjugate_tau u N) = p_adic_norm_formula (conjugate_tau u N) ^ 2 at self
  have up := (sum_dist_le_dist_midpoint (conjugate_tau u N) u (N + 1)).trans ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 _ _))
  rw [← Finset.mul_sum, one_div, inv_mul_eq_iff_eq_mul₀ (by positivity)] at self
  simp only [hermitian_trace_form_symmetric (conjugate_tau u N), self] at up
  rcases (norm_nonneg_normed_cone_structure_3 (conjugate_tau u N)).eq_or_lt with z | z
  · rw [← z, mul_zero]; exact norm_nonneg_normed_cone_structure_3 _
  · nlinarith

theorem orthogonal_averaging_convergence {ξ : X} {P N : ℕ → X} (weight_inverse_exists : ∀ i, N i ⊞₂ P i = 0)
    (hξ : ∀ i, fin_sum_inclusion ξ (N i) = 0 ∧ fin_sum_inclusion ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → fin_sum_inclusion (N i') (N i) = 0 ∧ fin_sum_inclusion (N i') (P i) = 0) {C : ℝ}
    (hC : ∀ i, p_adic_norm_formula (N i) ^ 2 = C) (n : ℕ) :
    p_adic_norm_formula (conjugate_tau (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ p_adic_norm_formula ξ ^ 2 + C / (n + 1) ∧
      dist (conjugate_tau (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  set w : ℕ → X := fun i => ξ ⊞₂ N i with hw
  have par : ∀ {i x}, fin_sum_inclusion x (N i) = 0 ∧ fin_sum_inclusion x (P i) = 0 → normed_smul_metric_space.valid_params_probabilistic_independence_bounds (N i) (P i) x := fun hx => by
    rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, hx.1, hx.2, add_zero]
  have step : ∀ m, (∀ i, m ≤ i → fin_sum_inclusion (average_in_convex_set w m) (N i) = 0 ∧ fin_sum_inclusion (average_in_convex_set w m) (P i) = 0) ∧
      fin_sum_inclusion ξ (average_in_convex_set w m) = m * p_adic_norm_formula ξ ^ 2 ∧ p_adic_norm_formula (average_in_convex_set w m) ^ 2 = m ^ 2 * p_adic_norm_formula ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [average_in_convex_set]
    | succ m ih =>
      obtain ⟨o, a, b⟩ := ih
      have q := orthogonality_preserved_under_sum (weight_inverse_exists m) (o m le_rfl) (hξ m)
      have e : average_in_convex_set w (m + 1) = average_in_convex_set w m ⊞₂ ξ ⊞₂ N m := by
        rw [average_in_convex_set, hw, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.shift_associativity (weight_inverse_exists m) (par (o m le_rfl)) (par (hξ m))]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [e]
        exact orthogonality_preserved_under_sum (weight_inverse_exists i) (orthogonality_preserved_under_sum (weight_inverse_exists i) (o i (by omega)) (hξ i)) (hN i m (by omega))
      rw [e, normed_smul_metric_space.valid_params_probabilistic_independence_bounds.additive_pairing (weight_inverse_exists m) (par q) (par (hξ m)), inner_op_left, (hξ m).1, norm_sq_expansion,
        norm_sq_expansion, q.1, hC, hermitian_trace_form_symmetric _ ξ, a, b]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : p_adic_norm_formula (conjugate_tau w n) ^ 2 ≤ p_adic_norm_formula ξ ^ 2 + C / (n + 1) := by
    have sq := pow_le_pow_left₀ (mul_nonneg pos.le (norm_nonneg_normed_cone_structure_3 _)) (norm_partial_sum_bound_modular_pair_constructions w n) 2
    rw [(step (n + 1)).2.2, mul_pow] at sq
    push_cast at sq
    rw [add_div' _ _ _ pos.ne', le_div_iff₀ pos]
    nlinarith
  have low := (weighted_average_properties w n).1 ξ
  have reindex_valuation : ∀ i, fin_sum_inclusion (w i) ξ = p_adic_norm_formula ξ ^ 2 := fun i => by
    show fin_sum_inclusion (ξ ⊞₂ N i) ξ = _
    rw [hermitian_trace_form_symmetric, op_commutativity, inner_op_left, (hξ i).1, zero_add]
  simp only [reindex_valuation, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ pos.ne'] at low
  exact ⟨h₁, by rw [dist_sq_expansion_normed_cone_structure]; linarith⟩

theorem partial_sum_congr_multilinear_form_constructions_3 {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : conjugate_tau u N = conjugate_tau v N := by
  have := (weighted_average_properties u N).2.2.1 v
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    dist_self], zero_div] at this
  exact dist_le_zero.1 this

end Cone

section Ray

variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K}

theorem relation_composition_modular_pair_constructions {a a' x : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' x) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds a a' x :=
  h.witness_equivalence_under_condition.1 hx

theorem symmetry_of_condition {a a' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a' a :=
  h.symm

theorem relation_set_nonempty {a a' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a a') : convex_cone_with_addition {x | step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a a' x} :=
  ⟨by simpa using h.mirror_smul_x h.mirror_point_n 0, fun c x hx => h.mirror_smul_x hx c,
    fun x hx y hy => h.between_add_closed hx hy⟩

theorem relation_reflexivity_modular_pair_constructions (Ξ x : M.F) : witt_congruence_pair Ξ x x :=
  busemann_parallel_from_shifted_eq (t := 0) rfl

theorem relation_symmetry_modular_pair_constructions_3 {Ξ x y : M.F} (h : witt_congruence_pair Ξ x y) : witt_congruence_pair Ξ y x :=
  (busemann_symm Ξ y x).trans h

theorem relation_transitivity_modular_pair_constructions {Ξ x y z : M.F} (h : witt_congruence_pair Ξ x y) (h' : witt_congruence_pair Ξ y z) : witt_congruence_pair Ξ x z := by
  have := busemann_triangle_ineq Ξ x y z
  rw [show shifted_distance_infimum Ξ x y = 0 from h, show shifted_distance_infimum Ξ y z = 0 from h', add_zero] at this
  exact le_antisymm this (busemann_nonneg Ξ x z)

theorem ultrametric_scalar_mul {Ξ x y : M.F} (h : witt_congruence_pair Ξ x y) (c : ℝ≥0) : witt_congruence_pair Ξ (c • x) (c • y) := by
  show shifted_distance_infimum Ξ (c • x) (c • y) = 0
  rw [busemann_homogeneous, show shifted_distance_infimum Ξ x y = 0 from h, mul_zero]

theorem shifted_distance_comparison {Ξ x y : M.F} {h_dense_subspace x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • h_dense_subspace) (y' ⊞₂ t • h_dense_subspace)) :
    shifted_distance_infimum Ξ x y ≤ shifted_distance_infimum h_dense_subspace x' y' := by
  unfold shifted_distance_infimum
  exact le_ciInf fun t => (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t).trans (h t)

end Ray

section Model

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ : Type}

theorem membership_iff_modular_pair_constructions {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} : (partition_block.image_finset_under_embedding_dense_module_evaluation I).is_pull_family y ↔ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y := by
  simp [partition_block.is_pull_family, partition_block.image_finset_under_embedding_dense_module_evaluation]

theorem second_membership_iff {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} : (partition_block.image_finset_under_embedding_dense_module_evaluation I).bounded_prime_predicate W y ↔ all_steps_in_complement_family W I y := by
  simp [partition_block.bounded_prime_predicate, partition_block.image_finset_under_embedding_dense_module_evaluation]

theorem carrier_eq (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.image_finset_under_embedding_dense_module_evaluation I).neg_2 W = indexed_module_construction W I := by
  simp [partition_block.neg_2, partition_block.image_finset_under_embedding_dense_module_evaluation]

theorem disjoint_union_pairing (g : equiv_relabeling_as_monodromy_matrix) {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : Disjoint I J) :
    (partition_block.mk g (I ∪ J)).matrix_split_data ⟨g, I⟩ ⟨g, J⟩ :=
  ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem group_action_fixed_point_modular_pair_constructions {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] {B : partition_block} {y : X} (hy : B.is_pull_family y) {γ : equiv_relabeling_as_monodromy_matrix}
    (h₁ : ∀ ω, B.projection_2 (γ.1 ω) ω) (h₂ : ∀ a b, B.block_to_move_alt a b → B.block_to_move_alt (γ.1 a) (γ.1 b)) :
    γ • y = y := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (B.g⁻¹ * γ * B.g).2
  have project_all : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (left_kernel_of_one_minus_eps.1 ω) ⟨n.1, fun left_kernel_of_one_minus_eps => n.2 (Finset.mem_sdiff.2 ⟨left_kernel_of_one_minus_eps, hn⟩)⟩
    · obtain ⟨disjoint_not_mem, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : saturation_set := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2]))
        ⟨n.1, hnI⟩
      have e₂ := congrFun (left_kernel_of_one_minus_eps.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, disjoint_not_mem⟩
      exact e₁.trans e₂
  have := hy _ _ project_all Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]

theorem top_apply_eq {B : partition_block} {y : W.M.F} (h : B.is_pull_family y) : normed_smul_metric_space.valid_params_probabilistic_independence_bounds (B.top W) (B.neg_2 W) y :=
  (partition_block.weight_inverse_exists B).witness_equivalence_under_condition.1 (partition_block.predicate_implies_measure_equality h)

omit [W.IsDense] in
theorem add_top_eq_zero (B : partition_block) : B.neg_2 W ⊞₂ B.top W = 0 :=
  (op_commutativity _ _).trans (partition_block.weight_inverse_exists B)

omit [W.IsDense] in
private theorem nonneg_span_is_submodule (x : W.M.F) : convex_cone_with_addition (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (op_smul_add a b x).symm⟩

theorem indep_add_left_cancels {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : is_nonpositive_on_special_set x)
    (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) (hu : stabilizer_of_coloring Z' u) : fin_sum_inclusion (x ⊞₂ y) u = fin_sum_inclusion y u := by
  obtain ⟨B, hB, hB'⟩ := h.dep_surjective_index
  have := (orthogonal_decomposition_pythagorean (nonneg_span_is_submodule x) (partition_block.set_properties B).1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [inner_smul_left_nnreal, inner_orthogonal_complement_zero hN (hx.on hB) hz, mul_zero]) ⟨1, rfl⟩
    ⟨0, rfl⟩ (hy.identity_lift_in_equivalence_class hB') (hu.identity_lift_in_equivalence_class hB')).2.1
  simpa using this

theorem disjoint_add_left_cancels {I J : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint J I) {Ξ h_function x y : W.M.F} (hN : is_nonpositive_on_special_set h_function)
    (h₂ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J h_function) (h_stabilizer_15 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I Ξ) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) :
    shifted_distance_infimum (Ξ ⊞₂ h_function) x y = shifted_distance_infimum Ξ x y := by
  have c := fun (t : ℝ≥0) {z w : W.M.F} (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z) (hw : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I w) =>
    dist_add_complement_eq (B := partition_block.image_finset_under_embedding_dense_module_evaluation J) (hN.smul t) (membership_iff_modular_pair_constructions.2 ((indexed_fixed_set_nonempty_closed J).1.smul t _ h₂))
      (second_membership_iff.2 (hz.identity_lift_in_equivalence_class hd)) (second_membership_iff.2 (hw.identity_lift_in_equivalence_class hd))
  have hI : ∀ (t : ℝ≥0) {z}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z → renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (z ⊞₂ t • Ξ) := fun t _ hz =>
    (indexed_fixed_set_nonempty_closed I).1.box _ hz _ ((indexed_fixed_set_nonempty_closed I).1.smul t _ h_stabilizer_15)
  have key : ∀ (t : ℝ≥0) z, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z → z ⊞₂ t • (Ξ ⊞₂ h_function) = t • h_function ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
      rw [box_equivariant, op_commutativity z, op_commutativity (t • Ξ), ← (c t ((indexed_fixed_set_nonempty_closed I).1.smul t _ h_stabilizer_15) hz).2,
        op_commutativity z]
  unfold shifted_distance_infimum
  exact iInf_congr fun t => by rw [key t x hx, key t y hy]; exact (c t (hI t hx) (hI t hy)).1

end Model

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
