import Proofs.valuation_dichotomy_permutation

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

theorem pow_seven_order {a b c : Γ} (h : (c * a ^ 7) ^ 7 < (c * b ^ 7) ^ 7) : a < b := by
  by_contra hn
  exact absurd h (not_lt.2 (by have := not_lt.1 hn; gcongr))

theorem valuation_edge_propagation : conclusion_from_choice_and_conditions := by
  rintro ⟨⟨⟨hF, -⟩, hS, hC, hN, hA, -⟩, -, -, -, -, hL, h_generic, multi_index_state_construction, norm_sq_eq_x, hE⟩ K F _ _ _ _ _ D u s f B hB C
  have norm_of_two_eq_half : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have s0 : ∀ x, (C.S x).base_valuation 2 < 1 := fun x => by simpa using (C.S x).small
  have s2 : ∀ x d, (C.S x).w d 2 < 1 := fun x d => by
    simpa using complex_structure_derivation_valuation_complex.valuation_order_respects_height (C.S x) d (g := 2) (h := 1) (by simpa using s0 x)
  have bs : ∀ x, ∃ t, alg_indep_data_algebraic_independence_bounding (C.S x) t := fun x => have ⟨t, h, _⟩ := C.set_deriv_val_cond x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hF K F D u s _ _ t (s0 x) (C.S x).alpha_idempotent_on_projection h.1
  choose q0 hq using hq
  have sub : ∀ δ q, closure_set D δ u ⊆ permuted_extended_span_set D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  obtain ⟨d0⟩ := C.star_nonempty_dirs s hB C.root
  have three_le_two_pow_I1 : ∀ x d, valuation_int_part ((C.S x).w d 2) = 0 := fun x d => by simpa [map_ofNat] using (C.S x).const d 2
  obtain ⟨Z, extended_structure_prop_valuation_geometric_conditions, h_max_prop, morphism_evaluation_at_points⟩ := C.max (fun e => (C.S e.1).w e.2 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨by simpa using norm_of_two_eq_half, by simp only [(C.S x).size]⟩, fun _ => three_le_two_pow_I1 x⟩)
    (fun e e' he n => C.edge_valuation_difference_bound he (sub _ _ (mem_of_list_in_construction (by norm_num) (by simp [test_list]))) n)
    (fun e => .inr (three_le_two_pow_I1 _ _).ge) (e0 := ⟨_, d0⟩) (by simpa using norm_of_two_eq_half) trivial
  have sum_three_permuted_u_equals_one := fun x d => (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1
  have rc := fun x => hC K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
  obtain ⟨X, lam_sq_over_56, set_def, hX⟩ := C.max (fun e => total_rank_sum D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) u) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨sum_three_permuted_u_equals_one x d', (rc x d').trans (rc x d).symm⟩, fun h d' => by
      obtain ⟨g, g1, g2, unit_valuation_of_u3⟩ := hL K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
      exact le_antisymm (nonneg_finsupp_sum_zero_implies_zero g1 (fun i => (h i).trans (g2 i)) unit_valuation_of_u3 d' ▸ g2 d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨a, -, l, -, h⟩ := C.edge e e' he
      obtain ⟨g, hg, g1, g2⟩ := (hE K F D u s _ _ _ (C.q e.1 e.2)).1 fun g hg => (h g (sub _ _ hg)).2.2
      rw [← a, g1, g2]; exact C.edge_valuation_difference_bound he (sub _ _ hg) (g1 ▸ n))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      rintro (⟨R, h1, h2⟩ | ⟨v, triple_from_xy, normed_field_to_absolute_value_eq_norm, h1, h2, h3⟩)
      · exact (h_generic K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).1
          ⟨R, h1, fun g hg => ⟨(h2 g hg).1, (h2 g hg).2.1, (h2 g hg).2.2.2⟩⟩
      · simpa using multi_index_state_construction K F D u s _ _ v 0 1 7 triple_from_xy (by norm_num) (by norm_num) (by simpa using h1)
          (fun g => (h2 g).1) (f v triple_from_xy normed_field_to_absolute_value_eq_norm) fun g hg => h3 g (sub _ _ hg))
    (e0 := ⟨_, d0⟩) (sum_three_permuted_u_equals_one _ _) trivial
  have cross_term_matrix := fun x => hS K F D u s _ _ _ (s0 x) (C.S x).alpha_idempotent_on_projection (hq x)
  have h_log_height_nonneg_3 : ∀ x, total_rank_sum D (C.S x).base_valuation (C.S x).δ0 u = X := fun x => by
    obtain ⟨d⟩ := C.star_nonempty_dirs s hB x
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).base_valuation _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    exact valuation_injective_on_positive (cross_term_matrix x).1 lam_sq_over_56 ((rc x d).symm.trans (congrArg log_cubed_bound (hX ⟨x, d⟩))) (by rw [g1, (C.S x).valuation_int_zero, set_def])
  have h_z_nonneg : ∀ x, (C.S x).base_valuation 2 = Z := fun x => by
    obtain ⟨d⟩ := C.star_nonempty_dirs s hB x
    exact valuation_injective_on_positive (by simpa using norm_of_two_eq_half) extended_structure_prop_valuation_geometric_conditions (((C.S x).size d 2).symm.trans (congrArg log_cubed_bound (morphism_evaluation_at_points ⟨x, d⟩)))
      (by rw [(C.S x).valuation_int_zero, h_max_prop])
  set τ := Z ^ 49 * X with hτ
  have h_intro_19 : τ ≠ 0 := mul_ne_zero (pow_ne_zero _ extended_structure_prop_valuation_geometric_conditions) lam_sq_over_56
  have h_theta_prod_id : valuation_int_part τ = 0 := by rw [second_component_multiplicative (pow_ne_zero _ extended_structure_prop_valuation_geometric_conditions) lam_sq_over_56, residue_pow extended_structure_prop_valuation_geometric_conditions, h_max_prop, set_def]; simp
  have log_cubed_lt : log_cubed_bound τ < log_cubed_bound X := by
    have := s0 C.root
    rw [h_z_nonneg, lex_order_lt_iff_lex_order_valuation_injectivity extended_structure_prop_valuation_geometric_conditions one_ne_zero, h_max_prop, one_valuation_int_part_algebraic_laws, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at this
    rw [first_component_multiplicative (pow_ne_zero _ extended_structure_prop_valuation_geometric_conditions) lam_sq_over_56, valuation_pow_gamma_ordered_group_construction extended_structure_prop_valuation_geometric_conditions]
    rcases this with h | h
    · push_cast; linarith
    · exact absurd h.2 (lt_irrefl _)
  let val := fun k (e : Σ x, (C.S x).Dir) => normed_field_to_absolute_value_eq_norm D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) (C.q e.1 e.2) u k
  have form : ∀ k x d, ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧
      solution_form D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ σ) E ∧ val k ⟨x, d⟩ = valuation_lt_r ((C.S x).w d) (u ∘ σ) E := by
    intro k x d
    obtain ⟨σ, E, h⟩ := (hN K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1 k
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
      solution_form D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), h⟩
    exact ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, dif_pos h'⟩
  have vle : ∀ k e, val k e ≤ X := fun k ⟨x, d⟩ => by
    obtain ⟨σ, E, -, h, e⟩ := form k x d
    rw [e, ← hX ⟨x, d⟩, ← (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2.1 σ]
    exact ((hN K F D _ (s.bounded_equiv σ) _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2 E h).1
  have v2 : ∀ k e e', C.Edge e e' → val k e ≠ 0 →
      val k e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ log_cubed_bound (val k e') = log_cubed_bound (val k e) - l * valuation_int_part (val k e) := fun k e e' he n => by
    obtain ⟨a, a', l, -, h⟩ := C.edge e e' he
    rcases (hE K F D u s _ _ _ _).2.2 (fun g hg => (h g hg).2.2) k with z | ⟨g, hg, g1, g2⟩
    · exact absurd z.1 n
    · simp only [val] at n ⊢
      rw [← a, ← a', g1, g2]; exact C.edge_valuation_difference_bound he hg (g1 ▸ n)
  have v3 : ∀ k e, (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (val k e) := fun k e => (C.kinds e.1 e.2).imp_right <| by
    rintro (h | h)
    · exact (h_generic K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).2 h k
    · rcases eq_or_ne (val k e) 0 with z | n
      · rw [z]; simp [valuation_int_part]
      · exact (norm_sq_eq_x K F D u s _ _ _ (bs _) (hq _) (C.frob _) f e.2 k h n).1
  have sigma_tendsto_at_top : ∀ k e, val k e ≠ 0 → log_cubed_bound τ < log_cubed_bound (val k e) → ∃ Y, Y ≠ 0 ∧ valuation_int_part Y = 0 ∧ ∀ e, val k e = Y := by
    intro k e n c
    refine C.max (val k) (log_cubed_bound τ < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n c => ?_) (v2 k) (v3 k) n c
    obtain ⟨h_prime_order, schwarz_lemma_monotonicity, drop_first_var_aeval, h0⟩ := (hN K F D u s _ _ _ (s0 x) (C.S x).alpha_idempotent_on_projection (hq x)).1 k
    set a := (∏ i, u i) ^ 2 / u k
    have component_x : ∀ d, ∃ E, val k ⟨x, d⟩ = (C.S x).w d ((a * E ^ 7) ^ 7) ∧
        ((C.S x).base_valuation a * (C.S x).base_valuation (schwarz_lemma_monotonicity - E) ^ 7) ^ 7 ≤ τ := fun d => by
      obtain ⟨σ, E, product_le_c_m_sq_both_le_m, h, e⟩ := form k x d
      have := hA K F D _ (s.bounded_equiv h_prime_order) _ _ _ (bs x) (hq x) (C.frob x) d (h_prime_order⁻¹ * σ) schwarz_lemma_monotonicity E (by simp [product_le_c_m_sq_both_le_m, ← drop_first_var_aeval]) h0
        (by convert h using 1; ext; simp)
      rw [perm_valuation_formula, drop_first_var_aeval, (cross_term_matrix x).2.1, h_z_nonneg, h_log_height_nonneg_3] at this
      exact ⟨E, by rw [e, perm_valuation_formula, product_le_c_m_sq_both_le_m]; simp [a], this⟩
    obtain ⟨E, e, le⟩ := component_x d
    have lt : τ < ((C.S x).base_valuation a * (C.S x).base_valuation E ^ 7) ^ 7 := by
      rw [e] at n c
      rw [← map_pow, ← map_mul, ← map_pow, lex_order_lt_iff_lex_order_valuation_injectivity h_intro_19 (by simpa using n)]
      exact .inl ((C.S x).size d _ ▸ c)
    rw [← (C.S x).base_valuation.map_eq_of_sub_lt (pow_seven_order (le.trans_lt lt))] at lt
    have all : ∀ d', val k ⟨x, d'⟩ = (C.S x).w d' ((a * schwarz_lemma_monotonicity ^ 7) ^ 7) := fun d' => by
      obtain ⟨E', e', le'⟩ := component_x d'
      have := complex_structure_derivation_valuation_complex.valuation_order_respects_height (C.S x) d' (pow_seven_order (le'.trans_lt lt))
      rw [Valuation.map_sub_swap] at this
      rw [e']; simp only [map_pow, map_mul, ((C.S x).w d').map_eq_of_sub_lt this]
    simp only [all] at n ⊢
    exact ⟨fun d' => ⟨by simpa using n, by simp only [(C.S x).size]⟩,
      fun h => nonneg_finsupp_sum_zero_implies_zero ((C.S x).fin _) h ((C.S x).sum _).le⟩
  have low : ∀ k, (∀ e, val k e ≠ 0 → log_cubed_bound (val k e) ≤ log_cubed_bound τ) → ∀ e, val k e ≤ τ := fun k h e => by
    rcases eq_or_ne (val k e) 0 with z | n
    · rw [z]; exact zero_le'
    rw [lex_order_le_iff_lex_order_valuation_injectivity n h_intro_19, h_theta_prod_id]
    refine (h e n).lt_or_eq.imp_right fun c => ⟨c, (v3 k e).elim (fun ⟨e', he⟩ => ?_) id⟩
    obtain ⟨n', l, hl, el⟩ := v2 k e e' he n
    have := h e' n'
    have : (0 : ℝ) ≤ valuation_int_part (val k e) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨{k | ∀ e, val k e = X}, ⟨X, h_log_height_nonneg_3⟩, fun x => ⟨fun d => (congrArg valuation_int_part (hX ⟨x, d⟩)).trans set_def, fun k d =>
    ⟨fun h => (h ⟨x, d⟩).trans (h_log_height_nonneg_3 x).symm, fun h => ?_⟩⟩⟩, ?_⟩
  · rw [h_log_height_nonneg_3]
    by_cases c : ∀ e, val k e ≠ 0 → log_cubed_bound (val k e) ≤ log_cubed_bound τ
    · exact ⟨τ, h_theta_prod_id, low k c ⟨x, d⟩, (lex_order_lt_iff_lex_order_valuation_injectivity h_intro_19 lam_sq_over_56).2 (.inl log_cubed_lt)⟩
    · push_neg at c
      obtain ⟨e, n, c⟩ := c
      obtain ⟨Y, -, h_deficiency, hY⟩ := sigma_tendsto_at_top k e n c
      exact ⟨Y, h_deficiency, (hY ⟨x, d⟩).le, lt_of_le_of_ne (hY e ▸ vle k e) fun z => h fun e => (hY e).trans z⟩
  · by_cases c : ∀ k e, val k e ≠ 0 → log_cubed_bound (val k e) ≤ log_cubed_bound τ
    · refine .inr fun x d k => ?_
      rw [show (C.S x).w d 2 = Z from morphism_evaluation_at_points ⟨x, d⟩, show total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u = X from hX ⟨x, d⟩]
      exact low k (c k) ⟨x, d⟩
    · push_neg at c
      obtain ⟨k, e, n, c⟩ := c
      obtain ⟨Y, covering_property_fast_growing_bounds_algebraic, h_deficiency, hY⟩ := sigma_tendsto_at_top k e n c
      exact .inl fun x d h => (norm_sq_eq_x K F D u s _ _ _ (bs _) (hq _) (C.frob _) f d k h
        (fun z => covering_property_fast_growing_bounds_algebraic ((hY ⟨x, d⟩).symm.trans z))).2 ((congrArg valuation_int_part (hY ⟨x, d⟩)).trans h_deficiency)

end bounded_height_framework.valuation_dichotomy_main
