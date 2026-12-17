import Proofs.sieve_bilinear_implication_chain
import Proofs.mackey_prime_distance

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space mackey_prime_distance_and_weight_swap

section Pair
variable {A : masking_structure} {n : ℕ} {S : algebraic_cocycle_data A n} {P : A.e7_structure} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2} {E : zmod_equidistribution_main A n P 𝒜}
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
    ∑ α, min (o α) (o (swap_extend_composition top bot α)) + nonzero_order_count top o = ∑ α, o α := by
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
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = nonzero_order_count top o := by
    rw [Finset.sum_comm, nonzero_order_count, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem rank_monotonicity (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o)
    (h_pos_zero_two : ∀ α l, tag_of (fun j : Fin n => index_indicator o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    tag_of (fun j : Fin n => index_indicator o (bot β, j)) l ≤
      tag_of (fun j : Fin n => index_indicator o (top β, j)) l := by
  rw [h_pos_zero_two, h_pos_zero_two, uniform_height_bound_for_genus_at_least_two.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem bilinear_form_add_right_main_estimates_and_descent (S : algebraic_cocycle_data A n) (f g h : σ × Fin n → ℝ) :
    atom_collection S f (fun q => g q + h q) = atom_collection S f g + atom_collection S f h := by
  simp only [atom_collection, mul_add, Finset.sum_add_distrib]

private theorem bilinear_form_add_left_main_estimates_and_descent (S : algebraic_cocycle_data A n) (f g h : σ × Fin n → ℝ) :
    atom_collection S (fun q => f q + g q) h = atom_collection S f h + atom_collection S g h := by
  simp only [atom_collection, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem bilinear_form_self_eval (order : monomial_ordering_and_counting) (S : algebraic_cocycle_data A n) (ho : ∀ α, o α ≤ n) :
    atom_collection S (fun q => (index_indicator o q : ℝ)) (fun q => (index_indicator o q : ℝ)) = h_mu_property S (index_indicator o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem bilinear_form_eval_complement_cross (order : monomial_ordering_and_counting) (S : algebraic_cocycle_data A n) (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o)
    (ho : ∀ α, o α ≤ n) :
    atom_collection S (fun q => (index_indicator o q : ℝ)) (fun q => (index_indicator (o ∘ swap_extend_composition top bot) q : ℝ)) =
      h_mu_property S (index_indicator o) 0 ^ 2 - nonzero_order_count top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ swap_extend_composition top bot) (fun α => ho _), (order S o ho).1,
    ← min_sum_identity uniform_height_bound_for_genus_at_least_two]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem bilinear_form_complement_eval_cross (order : monomial_ordering_and_counting) (S : algebraic_cocycle_data A n) (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o)
    (ho : ∀ α, o α ≤ n) :
    atom_collection S (fun q => (index_indicator (o ∘ swap_extend_composition top bot) q : ℝ)) (fun q => (index_indicator o q : ℝ)) =
      h_mu_property S (index_indicator o) 0 ^ 2 - nonzero_order_count top o * S.κ := by
  rw [(order S (o ∘ swap_extend_composition top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← min_sum_identity uniform_height_bound_for_genus_at_least_two]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem bilinear_form_complement_self (order : monomial_ordering_and_counting) (S : algebraic_cocycle_data A n) (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o)
    (ho : ∀ α, o α ≤ n) :
    atom_collection S (fun q => (index_indicator (o ∘ swap_extend_composition top bot) q : ℝ))
      (fun q => (index_indicator (o ∘ swap_extend_composition top bot) q : ℝ)) = h_mu_property S (index_indicator o) 0 ^ 2 := by
  rw [(order S (o ∘ swap_extend_composition top bot) (fun α => ho _)).2.2.2.1 (o ∘ swap_extend_composition top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (uniform_height_bound_for_genus_at_least_two.swap_involutive_main_estimates_and_descent.toPerm _) o

variable (point : embedding_exists) (order : monomial_ordering_and_counting) (hP : P ∈ S.W) (equiv_extension_preserves_injectivity : proper_analytic_action_data fun ω α => E α ω)
  (uniform_height_bound_for_genus_at_least_two : valid_partition_main_estimates_and_descent top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two in
private theorem constant_frame_preservation [Finite σ] (frame : cone_relation P w) (t : A.main_hypotheses_bundle_automorphic_transfer_framework_2) :
    cone_relation P (modified_weights top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame equiv_extension_preserves_injectivity).apply_equiv_x top bot (fun _ => t)
    ⟨uniform_height_bound_for_genus_at_least_two.top_injective, uniform_height_bound_for_genus_at_least_two.top_bot_disjoint⟩).1

include point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho in
private theorem unit_diff_frame_and_integral_eq (frame : cone_relation P w) (x y : A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (hd : IsUnit (P.2 (y - x))) :
    cone_relation P (swap_top_bot_weights top bot x y w) ∧ S.scaled_y0 (modified_weights top bot (fun _ => x) w) (index_indicator o) P E =
      S.scaled_y0 (swap_top_bot_weights top bot x y w) (index_indicator o) P E := by
  have f1 := constant_frame_preservation point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two frame x
  have hu := unit_preservation_under_extend P uniform_height_bound_for_genus_at_least_two.bot_injective hd
  have f2 := unit_preservation_under_transform P f1 hu
  obtain ⟨l_fixes_vector_c, g_inverse_lipschitz⟩ := (point S P _ E hP f2 equiv_extension_preserves_injectivity).apply_equiv_x bot top (fun _ => 1)
    ⟨uniform_height_bound_for_genus_at_least_two.bot_injective, fun β β' e => uniform_height_bound_for_genus_at_least_two.top_bot_disjoint β' β e.symm⟩
  refine ⟨l_fixes_vector_c, ?_⟩
  rw [swap_top_bot_weights, g_inverse_lipschitz _ fun β => .inr (rank_monotonicity uniform_height_bound_for_genus_at_least_two (order S o ho).2.2.1 β),
    invariant_under_unit_transform S hP equiv_extension_preserves_injectivity f1 hu]

include point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two in
private theorem integral_swap_symmetry (x y : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (f : cone_relation P (swap_top_bot_weights top bot x y w)) :
    S.scaled_y0 (swap_top_bot_weights top bot y x w) (index_indicator o) P E =
      S.scaled_y0 (swap_top_bot_weights top bot x y w) (index_indicator (o ∘ swap_extend_composition top bot)) P E := by
  have inv := uniform_height_bound_for_genus_at_least_two.swap_involutive_main_estimates_and_descent
  obtain ⟨-, e⟩ := (point S P _ E hP f equiv_extension_preserves_injectivity).sub (swap_extend_composition top bot)
    (index_indicator (o ∘ swap_extend_composition top bot))
    (index_indicator o) inv.injective (fun β j => by simp [index_indicator, inv β])
    (fun q hq => absurd ⟨swap_extend_composition top bot q.1, inv q.1⟩ hq)
  rw [e, bilinear_form_swap_symmetry_mackey_prime_distance_and_weight_swap uniform_height_bound_for_genus_at_least_two.top_injective uniform_height_bound_for_genus_at_least_two.bot_injective uniform_height_bound_for_genus_at_least_two.top_bot_disjoint]

include point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho in
private theorem pairing_of_shifted_integrals (frame : cone_relation P w) (x y : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hd : IsUnit (P.2 (y - x))) :
    fin_sum_inclusion (S.scaled_y0 (modified_weights top bot (fun _ => x) w) (index_indicator o) P E)
      (S.scaled_y0 (modified_weights top bot (fun _ => y) w) (index_indicator o) P E) =
      h_mu_property S (index_indicator o) 0 ^ 2 - nonzero_order_count top o * S.κ := by
  obtain ⟨f, ex⟩ := unit_diff_frame_and_integral_eq point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame x y hd
  obtain ⟨-, eval_mv_poly_map⟩ := unit_diff_frame_and_integral_eq point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, eval_mv_poly_map, integral_swap_symmetry point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two x y f,
    ((point S P _ E hP f equiv_extension_preserves_injectivity).metric _ _).2.2.2, bilinear_form_eval_complement_cross order S uniform_height_bound_for_genus_at_least_two ho]

include point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two in
private theorem integral_shift_independence (x y s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : cone_relation P (swap_top_bot_weights top bot x y w)) (f' : cone_relation P (swap_top_bot_weights top bot x s w)) :
    S.scaled_y0 (swap_top_bot_weights top bot x y w) (index_indicator o + index_indicator (o ∘ swap_extend_composition top bot)) P E =
      S.scaled_y0 (swap_top_bot_weights top bot x s w) (index_indicator o + index_indicator (o ∘ swap_extend_composition top bot)) P E := by
  have ht := uniform_height_bound_for_genus_at_least_two.top_injective
  have hb := uniform_height_bound_for_genus_at_least_two.bot_injective
  have disjoint_spans_preserved := uniform_height_bound_for_genus_at_least_two.top_bot_disjoint
  have hu := unit_preservation_under_extend P hb he
  have f2 := unit_preservation_under_transform P f hu
  have sym : ∀ β,
      (fun j : Fin n => (index_indicator o + index_indicator (o ∘ swap_extend_composition top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (index_indicator o + index_indicator (o ∘ swap_extend_composition top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, index_indicator, Function.comp_apply, swap_extend_maps_top_to_bot ht, swap_extend_maps_bot_to_top hb disjoint_spans_preserved]
    exact add_comm _ _
  obtain ⟨-, g_inverse_lipschitz⟩ := (point S P _ E hP f2 equiv_extension_preserves_injectivity).apply_equiv_x bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disjoint_spans_preserved β' β e.symm⟩
  have key : modified_weights bot top (fun _ => (y - x) - (s - x))
      (scaled_weight_main_estimates_and_descent (extend_bot_to_const bot (s - x)) (swap_top_bot_weights top bot x y w)) =
      scaled_weight_main_estimates_and_descent (extend_bot_to_const bot (y - x)) (swap_top_bot_weights top bot x s w) := by
    refine function_extensionality_top_bot (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [away_from_top _ _ _ (fun β' => (disjoint_spans_preserved β β').symm)]
      simp only [scaled_weight_main_estimates_and_descent, extend_bot_to_const_away _ (fun β' => (disjoint_spans_preserved β β').symm),
        swap_top_bot_weights_at_top ht disjoint_spans_preserved]
    · rw [at_top_image hb]
      simp only [scaled_weight_main_estimates_and_descent, extend_bot_to_const_at_bot hb, extend_bot_to_const_away _ (fun β' => (disjoint_spans_preserved β β').symm),
        swap_top_bot_weights_at_top ht disjoint_spans_preserved, swap_top_bot_weights_at_bot ht hb disjoint_spans_preserved]
      ring
    · rw [away_from_top _ _ _ h']
      simp only [scaled_weight_main_estimates_and_descent, extend_bot_to_const_away _ h', swap_top_bot_weights_away _ _ _ h h']
  rw [← invariant_under_unit_transform S hP equiv_extension_preserves_injectivity f hu, ← g_inverse_lipschitz _ fun β => .inr fun l => (congrArg (tag_of · l) (sym β)).le,
    key, invariant_under_unit_transform S hP equiv_extension_preserves_injectivity f' (unit_preservation_under_extend P hb hd)]

include point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho in
private theorem distance_sum_lower_bound (frame : cone_relation P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.lift_zmod_equidistribution_approximation P).M.F) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (t : witt_vector_over_Zp P.1) (hQ : IsUnit (Q : witt_vector_over_Zp P.1))
    (height_one_spectrum_of_maximal : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1))) :
    ∑ v, h_mu_property S (index_indicator o) 0 * (h_mu_property S (index_indicator o) 0 -
        dist (u v) (S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E)) -
      nonzero_order_count top o * S.κ ≤
      fin_sum_inclusion (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t))
        (S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) := by rwa [map_natCast]
  have hq := unit_preservation_under_extend P uniform_height_bound_for_genus_at_least_two.bot_injective hQ'
  have quadratic_form_expr := unit_preservation_under_transform P frame hq
  have node : ∀ (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (t' : witt_vector_over_Zp P.1), P.2 (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * t' = P.2 c →
      S.ξ P.1 E (matrix_sum_elim_construction top bot t'
        (Matrix.of fun α l => P.2 (scaled_weight_main_estimates_and_descent (extend_bot_to_const bot (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) w α l)))
        (index_indicator o) = S.scaled_y0 (modified_weights top bot (fun _ => c) w) (index_indicator o) P E := fun c t' h => by
    rw [matrix_identity_under_swap P uniform_height_bound_for_genus_at_least_two.bot_injective uniform_height_bound_for_genus_at_least_two.top_bot_disjoint w _ c t' h]
    exact invariant_under_unit_transform S hP equiv_extension_preserves_injectivity (constant_frame_preservation point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two frame c) hq _
  have extended_node_to_base : ∀ v, S.ξ P.1 E (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp P.1)
      (Matrix.of fun α l => P.2 (scaled_weight_main_estimates_and_descent (extend_bot_to_const bot (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) w α l))) (index_indicator o) =
      S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact height_one_spectrum_of_maximal)
  have h0 : normed_smul_metric_space.p_adic_norm_formula
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (scaled_weight_main_estimates_and_descent (extend_bot_to_const bot (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) w α l))
      (index_indicator o)) = h_mu_property S (index_indicator o) 0 := by
    rw [← ((point S P w E hP frame equiv_extension_preserves_injectivity).metric (index_indicator o) (index_indicator o)).2.1]
    exact congrArg normed_smul_metric_space.p_adic_norm_formula (invariant_under_unit_transform S hP equiv_extension_preserves_injectivity frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot uniform_height_bound_for_genus_at_least_two
  have law := (S.cont P hP).base_structure_exists E _ (index_indicator o) top bot k N u t equiv_extension_preserves_injectivity quadratic_form_expr uniform_height_bound_for_genus_at_least_two.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [extended_node_to_base, h0] using law


include point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho in
private theorem convex_combination_distance_bound_main_estimates_and_descent (frame : cone_relation P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (t : witt_vector_over_Zp P.1) (hQ : IsUnit (Q : witt_vector_over_Zp P.1))
    (height_one_spectrum_of_maximal : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : witt_vector_over_Zp P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (nat_cast_le_pow_of_ge_two : ∀ v, c v ≤ 1) :
    dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
        (fun v => c v • S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E)
        (constant_term_to_one_point t))
      ((∑ v, c v) • S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E) ≤
      √(2 * (nonzero_order_count top o * S.κ)) := by
  have hr : ∀ x : A.main_hypotheses_bundle_automorphic_transfer_framework_2, normed_smul_metric_space.p_adic_norm_formula (S.scaled_y0 (modified_weights top bot (fun _ => x) w) (index_indicator o) P E) =
      h_mu_property S (index_indicator o) 0 := fun x =>
    ((point S P _ E hP (constant_frame_preservation point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two frame x) equiv_extension_preserves_injectivity).metric (index_indicator o)
      (index_indicator o)).2.1
  have hc := distance_sum_lower_bound point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame (k + 2) Q N
    (fun v => c v • S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E) s t hQ height_one_spectrum_of_maximal
    hN hu
  simp only [dist_scaled_unit_scalar (nat_cast_le_pow_of_ge_two _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have h_sum_eq_5 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have h_separation_4 : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      normed_smul_metric_space.p_adic_norm_formula (S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E) ^ 2 -
      nonzero_order_count top o * S.κ ≤
      fin_sum_inclusion (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
        (fun v => c v • S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E)
        (constant_term_to_one_point t)) (S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E) := by
    have e : ∑ v, h_mu_property S (index_indicator o) 0 * (h_mu_property S (index_indicator o) 0 - (1 - (c v : ℝ)) * h_mu_property S (index_indicator o) 0) =
        (∑ v, (c v : ℝ)) * h_mu_property S (index_indicator o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_sum_eq_5] at hc
    rw [hr]
    exact hc
  have kernel_nonzero : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have is_unit_preserved_under_ring_map : ∀ v, P.2 ((N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) = (Q : witt_vector_over_Zp P.1) * (N v : witt_vector_over_Zp P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q - (N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q)) := by
    rw [map_sub, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, ← mul_sub]
    exact hQ.mul (zmod_difference_is_unit kernel_nonzero)
  have hyx : IsUnit (P.2 ((N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q - (N 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q)) := by
    rw [map_sub, is_unit_preserved_under_ring_map, ← height_one_spectrum_of_maximal, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have approx_result := integer_indexed_approx (A.lift_zmod_equidistribution_approximation P) k N
    (fun v => c v • S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E) t hN
  simp only [c0, c1, one_smul, norm_smul_nnreal, hr] at approx_result
  rw [← Finset.sum_mul] at approx_result
  obtain ⟨fxy, h_frame_integral⟩ := unit_diff_frame_and_integral_eq point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame _ _ hxy
  obtain ⟨-, h_unit_diff_eq⟩ := unit_diff_frame_and_integral_eq point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame _ _ hyx
  obtain ⟨galois_fixes_generators, -⟩ := unit_diff_frame_and_integral_eq point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame _ _ hxs
  obtain ⟨-, unit_diff_integral_eq⟩ := unit_diff_frame_and_integral_eq point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame _ _ hsx
  have hV : S.scaled_y0 (modified_weights top bot (fun _ => (N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E ⊞₂
      S.scaled_y0 (modified_weights top bot (fun _ => (N 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E =
      S.scaled_y0 (swap_top_bot_weights top bot ((N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) s w)
        (index_indicator o + index_indicator (o ∘ swap_extend_composition top bot)) P E := by
    rw [← integral_shift_independence point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two _ _ s hxy hxs fxy galois_fixes_generators, h_frame_integral, h_unit_diff_eq,
      integral_swap_symmetry point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two _ _ fxy]
    exact ((S.cont P hP).derivation_orbit_set.add E _ _ _ equiv_extension_preserves_injectivity fxy).symm
  have hzs : S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E =
      S.scaled_y0 (swap_top_bot_weights top bot ((N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) s w) (index_indicator (o ∘ swap_extend_composition top bot)) P E := by
    rw [unit_diff_integral_eq, integral_swap_symmetry point hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two _ _ galois_fixes_generators]
  have lattice_admits_trivialization := (point S P _ E hP galois_fixes_generators equiv_extension_preserves_injectivity).metric
  have coe : (fun q => ((index_indicator o + index_indicator (o ∘ swap_extend_composition top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (index_indicator o q : ℝ) + (index_indicator (o ∘ swap_extend_composition top bot) q : ℝ) := by
    funext q
    simp
  have hzV : fin_sum_inclusion (S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E)
      (S.scaled_y0 (modified_weights top bot (fun _ => (N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E ⊞₂
        S.scaled_y0 (modified_weights top bot (fun _ => (N 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E) =
      2 * normed_smul_metric_space.p_adic_norm_formula (S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E) ^ 2 -
        nonzero_order_count top o * S.κ := by
    rw [hr, hV, hzs, (lattice_admits_trivialization _ _).2.2.2, coe, bilinear_form_add_right_main_estimates_and_descent, bilinear_form_complement_eval_cross order S uniform_height_bound_for_genus_at_least_two ho,
      bilinear_form_complement_self order S uniform_height_bound_for_genus_at_least_two ho]
    ring
  have h_exp_v_ge_one : fin_sum_inclusion (S.scaled_y0 (modified_weights top bot (fun _ => (N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E ⊞₂
        S.scaled_y0 (modified_weights top bot (fun _ => (N 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E)
      (S.scaled_y0 (modified_weights top bot (fun _ => (N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E ⊞₂
        S.scaled_y0 (modified_weights top bot (fun _ => (N 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E) +
      4 * normed_smul_metric_space.p_adic_norm_formula (S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E) ^ 2 -
      4 * fin_sum_inclusion (S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E)
        (S.scaled_y0 (modified_weights top bot (fun _ => (N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E ⊞₂
          S.scaled_y0 (modified_weights top bot (fun _ => (N 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E) =
      2 * (nonzero_order_count top o * S.κ) := by
    rw [hzV, hr, hV, (lattice_admits_trivialization _ _).2.2.2, coe, bilinear_form_add_right_main_estimates_and_descent, bilinear_form_add_left_main_estimates_and_descent, bilinear_form_add_left_main_estimates_and_descent,
      bilinear_form_complement_eval_cross order S uniform_height_bound_for_genus_at_least_two ho, bilinear_form_complement_self order S uniform_height_bound_for_genus_at_least_two ho, bilinear_form_eval_complement_cross order S uniform_height_bound_for_genus_at_least_two ho,
      bilinear_form_self_eval order S ho]
    ring
  have hdist : dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1))
        (fun v => c v • S.scaled_y0 (modified_weights top bot (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E)
        (constant_term_to_one_point t))
      (S.scaled_y0 (modified_weights top bot (fun _ => (N 0 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E ⊞₂
        S.scaled_y0 (modified_weights top bot (fun _ => (N 1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * Q) w) (index_indicator o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        normed_smul_metric_space.p_adic_norm_formula (S.scaled_y0 (modified_weights top bot (fun _ => s) w) (index_indicator o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact approx_result
  rw [hsum]
  exact dist_scaled_point_sqrt_bound h_separation_4 hdist hzV h_exp_v_ge_one

end Pair

theorem main_result_main_estimates_and_descent_2 : hypothesis_triple_2 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ height_one_spectrum_of_maximal hN hu => ?_,
    fun k Q N c s t hQ height_one_spectrum_of_maximal hN hu c0 c1 nat_cast_le_pow_of_ge_two => ?_⟩
  · exact pairing_of_shifted_integrals point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact distance_sum_lower_bound point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame k Q N u s t hQ height_one_spectrum_of_maximal hN hu
  · exact convex_combination_distance_bound_main_estimates_and_descent point order hP equiv_extension_preserves_injectivity uniform_height_bound_for_genus_at_least_two ho frame k Q N c s t hQ height_one_spectrum_of_maximal hN hu c0 c1 nat_cast_le_pow_of_ge_two

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
