import Proofs.sieve_bilinear_implication
import Proofs.mackey_prime_distance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space mackey_prime_distance_and_weight_swap

section Pair
variable {A : masking_structure} {n : ℕ} {S : algebraic_cocycle_data A n} {P : A.pair_type_of_A_F} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.computable_with_exp_bound} {E : zmod_equidistribution_main A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem valid_partition_main_estimates_and_descent.top_injective (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (uniform_height_bound_for_genus_at_least_two.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem valid_partition_main_estimates_and_descent.bot_injective (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (uniform_height_bound_for_genus_at_least_two.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem valid_partition_main_estimates_and_descent.top_bot_disjoint (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (uniform_height_bound_for_genus_at_least_two.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem valid_partition_main_estimates_and_descent.swap_involutive_main_estimates_and_descent (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o) :
    Function.Involutive (swap_extend_composition top bot) :=
  swap_extend_involutive uniform_height_bound_for_genus_at_least_two.top_injective uniform_height_bound_for_genus_at_least_two.bot_injective uniform_height_bound_for_genus_at_least_two.top_bot_disjoint

omit [DecidableEq σ] in
private theorem min_sum_identity (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o) :
    ∑ α, min (o α) (o (swap_extend_composition top bot α)) + count_nonzero_order top o = ∑ α, o α := by
  classical
  have ht := uniform_height_bound_for_genus_at_least_two.top_injective
  have key : ∀ α, min (o α) (o (swap_extend_composition top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [swap_extend_maps_top_to_bot ht, uniform_height_bound_for_genus_at_least_two.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [swap_extend_maps_bot_to_top uniform_height_bound_for_genus_at_least_two.bot_injective uniform_height_bound_for_genus_at_least_two.top_bot_disjoint, uniform_height_bound_for_genus_at_least_two.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [uniform_height_bound_for_genus_at_least_two.top_bot_disjoint β' β])]
      omega
    simp only [not_exists] at h h'
    rw [swap_extend_fixes_uncovered h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = count_nonzero_order top o := by
    rw [Finset.sum_comm, count_nonzero_order, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem rank_monotonicity (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o)
    (h_pos_zero_two : ∀ α l, tag_of (fun j : Fin n => equiv_from_composition o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    tag_of (fun j : Fin n => equiv_from_composition o (bot β, j)) l ≤
      tag_of (fun j : Fin n => equiv_from_composition o (top β, j)) l := by
  rw [h_pos_zero_two, h_pos_zero_two, uniform_height_bound_for_genus_at_least_two.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem bilinear_form_add_right_main_estimates_and_descent (S : algebraic_cocycle_data A n) (f g h : σ × Fin n → ℝ) :
    atom_collection S f (fun q => g q + h q) = atom_collection S f g + atom_collection S f h := by
  simp only [atom_collection, mul_add, Finset.sum_add_distrib]

private theorem bilinear_form_add_left_main_estimates_and_descent (S : algebraic_cocycle_data A n) (f g h : σ × Fin n → ℝ) :
    atom_collection S (fun q => f q + g q) h = atom_collection S f h + atom_collection S g h := by
  simp only [atom_collection, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem bilinear_form_self_eval (order : combinatorial_ordering_statement) (S : algebraic_cocycle_data A n) (ho : ∀ α, o α ≤ n) :
    atom_collection S (fun q => (equiv_from_composition o q : ℝ)) (fun q => (equiv_from_composition o q : ℝ)) = weighted_distance S (equiv_from_composition o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem bilinear_form_eval_complement_cross (order : combinatorial_ordering_statement) (S : algebraic_cocycle_data A n) (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o)
    (ho : ∀ α, o α ≤ n) :
    atom_collection S (fun q => (equiv_from_composition o q : ℝ)) (fun q => (equiv_from_composition (o ∘ swap_extend_composition top bot) q : ℝ)) =
      weighted_distance S (equiv_from_composition o) 0 ^ 2 - count_nonzero_order top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ swap_extend_composition top bot) (fun α => ho _), (order S o ho).1,
    ← min_sum_identity uniform_height_bound_for_genus_at_least_two]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem bilinear_form_complement_eval_cross (order : combinatorial_ordering_statement) (S : algebraic_cocycle_data A n) (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o)
    (ho : ∀ α, o α ≤ n) :
    atom_collection S (fun q => (equiv_from_composition (o ∘ swap_extend_composition top bot) q : ℝ)) (fun q => (equiv_from_composition o q : ℝ)) =
      weighted_distance S (equiv_from_composition o) 0 ^ 2 - count_nonzero_order top o * S.κ := by
  rw [(order S (o ∘ swap_extend_composition top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← min_sum_identity uniform_height_bound_for_genus_at_least_two]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem bilinear_form_complement_self (order : combinatorial_ordering_statement) (S : algebraic_cocycle_data A n) (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o)
    (ho : ∀ α, o α ≤ n) :
    atom_collection S (fun q => (equiv_from_composition (o ∘ swap_extend_composition top bot) q : ℝ))
      (fun q => (equiv_from_composition (o ∘ swap_extend_composition top bot) q : ℝ)) = weighted_distance S (equiv_from_composition o) 0 ^ 2 := by
  rw [(order S (o ∘ swap_extend_composition top bot) (fun α => ho _)).2.2.2.1 (o ∘ swap_extend_composition top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (uniform_height_bound_for_genus_at_least_two.swap_involutive_main_estimates_and_descent.toPerm _) o

variable (point : matrix_update_approximation) (order : combinatorial_ordering_statement) (hP : P ∈ S.W) (bool_generator : uniform_random_variable fun ω α => E α ω)
  (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP bool_generator uniform_height_bound_for_genus_at_least_two in
private theorem constant_frame_preservation [Finite σ] (frame : polynomial_vanishes_on_weight_matrix P w) (t : A.computable_with_exp_bound) :
    polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame bool_generator).shear_map top bot (fun _ => t)
    ⟨uniform_height_bound_for_genus_at_least_two.top_injective, uniform_height_bound_for_genus_at_least_two.top_bot_disjoint⟩).1

include point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho in
private theorem unit_diff_frame_and_integral_eq (frame : polynomial_vanishes_on_weight_matrix P w) (x y : A.computable_with_exp_bound)
    (hd : IsUnit (P.2 (y - x))) :
    polynomial_vanishes_on_weight_matrix P (swap_top_bot_weights top bot x y w) ∧ S.scaled_y0 (extend_weight_by_correction top bot (fun _ => x) w) (equiv_from_composition o) P E =
      S.scaled_y0 (swap_top_bot_weights top bot x y w) (equiv_from_composition o) P E := by
  have f1 := constant_frame_preservation point hP bool_generator uniform_height_bound_for_genus_at_least_two frame x
  have hu := unit_preservation_under_extend P uniform_height_bound_for_genus_at_least_two.bot_injective hd
  have f2 := unit_preservation_under_transform P f1 hu
  obtain ⟨parametric_hypotheses_imply_cardinality_bound, eval_rename_sum_inr_eq_aeval_map⟩ := (point S P _ E hP f2 bool_generator).shear_map bot top (fun _ => 1)
    ⟨uniform_height_bound_for_genus_at_least_two.bot_injective, fun β β' e => uniform_height_bound_for_genus_at_least_two.top_bot_disjoint β' β e.symm⟩
  refine ⟨parametric_hypotheses_imply_cardinality_bound, ?_⟩
  rw [swap_top_bot_weights, eval_rename_sum_inr_eq_aeval_map _ fun β => .inr (rank_monotonicity uniform_height_bound_for_genus_at_least_two (order S o ho).2.2.1 β),
    invariant_under_unit_transform S hP bool_generator f1 hu]

include point hP bool_generator uniform_height_bound_for_genus_at_least_two in
private theorem integral_swap_symmetry (x y : A.computable_with_exp_bound) (f : polynomial_vanishes_on_weight_matrix P (swap_top_bot_weights top bot x y w)) :
    S.scaled_y0 (swap_top_bot_weights top bot y x w) (equiv_from_composition o) P E =
      S.scaled_y0 (swap_top_bot_weights top bot x y w) (equiv_from_composition (o ∘ swap_extend_composition top bot)) P E := by
  have inv := uniform_height_bound_for_genus_at_least_two.swap_involutive_main_estimates_and_descent
  obtain ⟨-, e⟩ := (point S P _ E hP f bool_generator).sub (swap_extend_composition top bot)
    (equiv_from_composition (o ∘ swap_extend_composition top bot))
    (equiv_from_composition o) inv.injective (fun β j => by simp [equiv_from_composition, inv β])
    (fun q hq => absurd ⟨swap_extend_composition top bot q.1, inv q.1⟩ hq)
  rw [e, bilinear_form_swap_symmetry_mackey_prime_distance_and_weight_swap uniform_height_bound_for_genus_at_least_two.top_injective uniform_height_bound_for_genus_at_least_two.bot_injective uniform_height_bound_for_genus_at_least_two.top_bot_disjoint]

include point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho in
private theorem pairing_of_shifted_integrals (frame : polynomial_vanishes_on_weight_matrix P w) (x y : A.computable_with_exp_bound) (hd : IsUnit (P.2 (y - x))) :
    inner_product_form (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => x) w) (equiv_from_composition o) P E)
      (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => y) w) (equiv_from_composition o) P E) =
      weighted_distance S (equiv_from_composition o) 0 ^ 2 - count_nonzero_order top o * S.κ := by
  obtain ⟨f, ex⟩ := unit_diff_frame_and_integral_eq point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame x y hd
  obtain ⟨-, eval_mv_poly_map⟩ := unit_diff_frame_and_integral_eq point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, eval_mv_poly_map, integral_swap_symmetry point hP bool_generator uniform_height_bound_for_genus_at_least_two x y f,
    ((point S P _ E hP f bool_generator).metric _ _).2.2.2, bilinear_form_eval_complement_cross order S uniform_height_bound_for_genus_at_least_two ho]

include point hP bool_generator uniform_height_bound_for_genus_at_least_two in
private theorem integral_shift_independence (x y s : A.computable_with_exp_bound) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : polynomial_vanishes_on_weight_matrix P (swap_top_bot_weights top bot x y w)) (f' : polynomial_vanishes_on_weight_matrix P (swap_top_bot_weights top bot x s w)) :
    S.scaled_y0 (swap_top_bot_weights top bot x y w) (equiv_from_composition o + equiv_from_composition (o ∘ swap_extend_composition top bot)) P E =
      S.scaled_y0 (swap_top_bot_weights top bot x s w) (equiv_from_composition o + equiv_from_composition (o ∘ swap_extend_composition top bot)) P E := by
  have ht := uniform_height_bound_for_genus_at_least_two.top_injective
  have hb := uniform_height_bound_for_genus_at_least_two.bot_injective
  have disjoint_spans_preserved := uniform_height_bound_for_genus_at_least_two.top_bot_disjoint
  have hu := unit_preservation_under_extend P hb he
  have f2 := unit_preservation_under_transform P f hu
  have sym : ∀ β,
      (fun j : Fin n => (equiv_from_composition o + equiv_from_composition (o ∘ swap_extend_composition top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (equiv_from_composition o + equiv_from_composition (o ∘ swap_extend_composition top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, equiv_from_composition, Function.comp_apply, swap_extend_maps_top_to_bot ht, swap_extend_maps_bot_to_top hb disjoint_spans_preserved]
    exact add_comm _ _
  obtain ⟨-, eval_rename_sum_inr_eq_aeval_map⟩ := (point S P _ E hP f2 bool_generator).shear_map bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disjoint_spans_preserved β' β e.symm⟩
  have key : extend_weight_by_correction bot top (fun _ => (y - x) - (s - x))
      (scale_weight_by_unit (extend_bot_to_const bot (s - x)) (swap_top_bot_weights top bot x y w)) =
      scale_weight_by_unit (extend_bot_to_const bot (y - x)) (swap_top_bot_weights top bot x s w) := by
    refine function_extensionality_top_bot (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [away_from_top _ _ _ (fun β' => (disjoint_spans_preserved β β').symm)]
      simp only [scale_weight_by_unit, extend_bot_to_const_away _ (fun β' => (disjoint_spans_preserved β β').symm),
        swap_top_bot_weights_at_top ht disjoint_spans_preserved]
    · rw [at_top_image hb]
      simp only [scale_weight_by_unit, extend_bot_to_const_at_bot hb, extend_bot_to_const_away _ (fun β' => (disjoint_spans_preserved β β').symm),
        swap_top_bot_weights_at_top ht disjoint_spans_preserved, swap_top_bot_weights_at_bot ht hb disjoint_spans_preserved]
      ring
    · rw [away_from_top _ _ _ h']
      simp only [scale_weight_by_unit, extend_bot_to_const_away _ h', swap_top_bot_weights_away _ _ _ h h']
  rw [← invariant_under_unit_transform S hP bool_generator f hu, ← eval_rename_sum_inr_eq_aeval_map _ fun β => .inr fun l => (congrArg (tag_of · l) (sym β)).le,
    key, invariant_under_unit_transform S hP bool_generator f' (unit_preservation_under_extend P hb hd)]

include point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho in
private theorem sieve_sum_distance_bound (frame : polynomial_vanishes_on_weight_matrix P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.project_x P).M.F) (s : A.computable_with_exp_bound) (t : witt_vector_over_Zp P.1) (hQ : IsUnit (Q : witt_vector_over_Zp P.1))
    (height_one_spectrum_of_maximal : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1))) :
    ∑ v, weighted_distance S (equiv_from_composition o) 0 * (weighted_distance S (equiv_from_composition o) 0 -
        dist (u v) (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E)) -
      count_nonzero_order top o * S.κ ≤
      inner_product_form (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t))
        (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.computable_with_exp_bound)) := by rwa [map_natCast]
  have hq := unit_preservation_under_extend P uniform_height_bound_for_genus_at_least_two.bot_injective hQ'
  have quadratic_form_expr := unit_preservation_under_transform P frame hq
  have node : ∀ (c : A.computable_with_exp_bound) (t' : witt_vector_over_Zp P.1), P.2 (Q : A.computable_with_exp_bound) * t' = P.2 c →
      S.ξ P.1 E (matrix_row_update_add top bot t'
        (Matrix.of fun α l => P.2 (scale_weight_by_unit (extend_bot_to_const bot (Q : A.computable_with_exp_bound)) w α l)))
        (equiv_from_composition o) = S.scaled_y0 (extend_weight_by_correction top bot (fun _ => c) w) (equiv_from_composition o) P E := fun c t' h => by
    rw [matrix_identity_under_swap P uniform_height_bound_for_genus_at_least_two.bot_injective uniform_height_bound_for_genus_at_least_two.top_bot_disjoint w _ c t' h]
    exact invariant_under_unit_transform S hP bool_generator (constant_frame_preservation point hP bool_generator uniform_height_bound_for_genus_at_least_two frame c) hq _
  have extended_node_to_base : ∀ v, S.ξ P.1 E (matrix_row_update_add top bot (N v : witt_vector_over_Zp P.1)
      (Matrix.of fun α l => P.2 (scale_weight_by_unit (extend_bot_to_const bot (Q : A.computable_with_exp_bound)) w α l))) (equiv_from_composition o) =
      S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact height_one_spectrum_of_maximal)
  have h0 : normed_smul_metric_space.norm_from_origin
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (scale_weight_by_unit (extend_bot_to_const bot (Q : A.computable_with_exp_bound)) w α l))
      (equiv_from_composition o)) = weighted_distance S (equiv_from_composition o) 0 := by
    rw [← ((point S P w E hP frame bool_generator).metric (equiv_from_composition o) (equiv_from_composition o)).2.1]
    exact congrArg normed_smul_metric_space.norm_from_origin (invariant_under_unit_transform S hP bool_generator frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot uniform_height_bound_for_genus_at_least_two
  have law := (S.cont P hP).def_X E _ (equiv_from_composition o) top bot k N u t bool_generator quadratic_form_expr uniform_height_bound_for_genus_at_least_two.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [extended_node_to_base, h0] using law

include point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho in
private theorem convex_combination_distance_bound_main_estimates_and_descent (frame : polynomial_vanishes_on_weight_matrix P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.computable_with_exp_bound) (t : witt_vector_over_Zp P.1) (hQ : IsUnit (Q : witt_vector_over_Zp P.1))
    (height_one_spectrum_of_maximal : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (transcendence_basis_card_le_generating_set : ∀ v, c v ≤ 1) :
    dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
        (fun v => c v • S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E)
        (constant_term_to_one_point t))
      ((∑ v, c v) • S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E) ≤
      √(2 * (count_nonzero_order top o * S.κ)) := by
  have hr : ∀ x : A.computable_with_exp_bound, normed_smul_metric_space.norm_from_origin (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => x) w) (equiv_from_composition o) P E) =
      weighted_distance S (equiv_from_composition o) 0 := fun x =>
    ((point S P _ E hP (constant_frame_preservation point hP bool_generator uniform_height_bound_for_genus_at_least_two frame x) bool_generator).metric (equiv_from_composition o)
      (equiv_from_composition o)).2.1
  have hc := sieve_sum_distance_bound point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame (k + 2) Q N
    (fun v => c v • S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E) s t hQ height_one_spectrum_of_maximal
    hN hu
  simp only [dist_scaled_unit_scalar (transcendence_basis_card_le_generating_set _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have h_sum_eq_4 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have h_separation : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      normed_smul_metric_space.norm_from_origin (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E) ^ 2 -
      count_nonzero_order top o * S.κ ≤
      inner_product_form (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
        (fun v => c v • S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E)
        (constant_term_to_one_point t)) (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E) := by
    have e : ∑ v, weighted_distance S (equiv_from_composition o) 0 * (weighted_distance S (equiv_from_composition o) 0 - (1 - (c v : ℝ)) * weighted_distance S (equiv_from_composition o) 0) =
        (∑ v, (c v : ℝ)) * weighted_distance S (equiv_from_composition o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_sum_eq_4] at hc
    rw [hr]
    exact hc
  have kernel_nonzero : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have is_unit_preserved_under_ring_map : ∀ v, P.2 ((N v : A.computable_with_exp_bound) * Q) = (Q : witt_vector_over_Zp P.1) * (N v : witt_vector_over_Zp P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.computable_with_exp_bound) * Q - (N 0 : A.computable_with_exp_bound) * Q)) := by
    rw [map_sub, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, ← mul_sub]
    exact hQ.mul (zmod_difference_is_unit kernel_nonzero)
  have hyx : IsUnit (P.2 ((N 0 : A.computable_with_exp_bound) * Q - (N 1 : A.computable_with_exp_bound) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.computable_with_exp_bound) * Q)) := by
    rw [map_sub, is_unit_preserved_under_ring_map, ← height_one_spectrum_of_maximal, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.computable_with_exp_bound) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have approx_result := integer_indexed_approx (A.project_x P) k N
    (fun v => c v • S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E) t hN
  simp only [c0, c1, one_smul, norm_smul_normed_cone_structure, hr] at approx_result
  rw [← Finset.sum_mul] at approx_result
  obtain ⟨fxy, h_frame_integral⟩ := unit_diff_frame_and_integral_eq point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame _ _ hxy
  obtain ⟨-, h_unit_diff_eq⟩ := unit_diff_frame_and_integral_eq point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame _ _ hyx
  obtain ⟨galois_fixes_generators, -⟩ := unit_diff_frame_and_integral_eq point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame _ _ hxs
  obtain ⟨-, unit_diff_integral_eq⟩ := unit_diff_frame_and_integral_eq point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame _ _ hsx
  have hV : S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 0 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E ⊞₂
      S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 1 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E =
      S.scaled_y0 (swap_top_bot_weights top bot ((N 0 : A.computable_with_exp_bound) * Q) s w)
        (equiv_from_composition o + equiv_from_composition (o ∘ swap_extend_composition top bot)) P E := by
    rw [← integral_shift_independence point hP bool_generator uniform_height_bound_for_genus_at_least_two _ _ s hxy hxs fxy galois_fixes_generators, h_frame_integral, h_unit_diff_eq,
      integral_swap_symmetry point hP bool_generator uniform_height_bound_for_genus_at_least_two _ _ fxy]
    exact ((S.cont P hP).construct_jacket_instance.add E _ _ _ bool_generator fxy).symm
  have hzs : S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E =
      S.scaled_y0 (swap_top_bot_weights top bot ((N 0 : A.computable_with_exp_bound) * Q) s w) (equiv_from_composition (o ∘ swap_extend_composition top bot)) P E := by
    rw [unit_diff_integral_eq, integral_swap_symmetry point hP bool_generator uniform_height_bound_for_genus_at_least_two _ _ galois_fixes_generators]
  have lattice_admits_trivialization := (point S P _ E hP galois_fixes_generators bool_generator).metric
  have coe : (fun q => ((equiv_from_composition o + equiv_from_composition (o ∘ swap_extend_composition top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (equiv_from_composition o q : ℝ) + (equiv_from_composition (o ∘ swap_extend_composition top bot) q : ℝ) := by
    funext q
    simp
  have hzV : inner_product_form (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E)
      (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 0 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E ⊞₂
        S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 1 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E) =
      2 * normed_smul_metric_space.norm_from_origin (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E) ^ 2 -
        count_nonzero_order top o * S.κ := by
    rw [hr, hV, hzs, (lattice_admits_trivialization _ _).2.2.2, coe, bilinear_form_add_right_main_estimates_and_descent, bilinear_form_complement_eval_cross order S uniform_height_bound_for_genus_at_least_two ho,
      bilinear_form_complement_self order S uniform_height_bound_for_genus_at_least_two ho]
    ring
  have h_exp_v_ge_one : inner_product_form (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 0 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E ⊞₂
        S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 1 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E)
      (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 0 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E ⊞₂
        S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 1 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E) +
      4 * normed_smul_metric_space.norm_from_origin (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E) ^ 2 -
      4 * inner_product_form (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E)
        (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 0 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E ⊞₂
          S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 1 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E) =
      2 * (count_nonzero_order top o * S.κ) := by
    rw [hzV, hr, hV, (lattice_admits_trivialization _ _).2.2.2, coe, bilinear_form_add_right_main_estimates_and_descent, bilinear_form_add_left_main_estimates_and_descent, bilinear_form_add_left_main_estimates_and_descent,
      bilinear_form_complement_eval_cross order S uniform_height_bound_for_genus_at_least_two ho, bilinear_form_complement_self order S uniform_height_bound_for_genus_at_least_two ho, bilinear_form_eval_complement_cross order S uniform_height_bound_for_genus_at_least_two ho,
      bilinear_form_self_eval order S ho]
    ring
  have hdist : dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
        (fun v => c v • S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E)
        (constant_term_to_one_point t))
      (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 0 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E ⊞₂
        S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N 1 : A.computable_with_exp_bound) * Q) w) (equiv_from_composition o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        normed_smul_metric_space.norm_from_origin (S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) (equiv_from_composition o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact approx_result
  rw [hsum]
  exact dist_scaled_point_sqrt_bound h_separation hdist hzV h_exp_v_ge_one

end Pair

theorem main_result_main_estimates_and_descent_2 : hypothesis_triple_2 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame bool_generator uniform_height_bound_for_genus_at_least_two ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ height_one_spectrum_of_maximal hN hu => ?_,
    fun k Q N c s t hQ height_one_spectrum_of_maximal hN hu c0 c1 transcendence_basis_card_le_generating_set => ?_⟩
  · exact pairing_of_shifted_integrals point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact sieve_sum_distance_bound point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame k Q N u s t hQ height_one_spectrum_of_maximal hN hu
  · exact convex_combination_distance_bound_main_estimates_and_descent point order hP bool_generator uniform_height_bound_for_genus_at_least_two ho frame k Q N c s t hQ height_one_spectrum_of_maximal hN hu c0 c1 transcendence_basis_card_le_generating_set

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
