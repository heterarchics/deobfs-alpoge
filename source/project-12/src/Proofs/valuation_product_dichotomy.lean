import Proofs.valuation_edge_inequality

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_product_identity_valuation_dichotomy_main [IsAlgClosed K] [CharZero K] (hA : seventh_power_product_identity) (hL : Loc) {v : Fin 4 → F} (s : sub_equiv_inductive D v) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : approximation_sequence 2 w δ) (fr : q_add_mul_structure w δ q) (sum_three_permuted_u_equals_one : perm_invariant_valuation_property D w δ q v 0)
    (r1 : perm_invariant_valuation_property D w δ q v 1) (o : with_gamma_self_bound w v) :
    (w (pp_element D v 0 1 3) * w (pp_element D v 1 3 3)) ^ 7 = total_rank_sum D w δ v ∧ w (pp_element D v 0 3 3) = w (pp_element D v 1 3 3) := by
  have cross_term_matrix := hL.2.1 K F D v s w δ q h2 ap fr
  have degree_triple := (o.stdBasis_x s).2
  have a := hA hL K F D v s w δ q h2 ap fr (degree_triple ▸ o.1) (degree_triple ▸ o.2) sum_three_permuted_u_equals_one
  have b := hA hL K F D _ (s.bounded_equiv (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [perm_invariance_of, ← degree_triple]; exact o.2)
    (by rw [perm_invariance_of, ← degree_triple]; exact o.1) ((perm_invariance_of_valuation_dichotomy_main _ (cross_term_matrix.2.1 _) 0).2 r1)
  rw [pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main, cross_term_matrix.2.1, ← a] at b
  change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
  rw [pp_symmetric_valuation_dichotomy_main w s.ne 1 0] at b
  simp only [valuation_of_pp_element degree_triple] at a b
  exact ⟨a, mul_left_cancel₀ (fun z => cross_term_matrix.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩

theorem implies_main_result (hD : valuation_sum_and_ratio_property) : full_conditions_imply_no_decrease_univ := by
  rintro ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C ⟨⟨X, hX⟩, ty⟩ σ x0 m key_bound
  have sub : ∀ δ q, closure_set D δ u ⊆ permuted_extended_span_set D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, alg_indep_data_algebraic_independence_bounding (C.S x) t := fun x => have ⟨t, h, _⟩ := C.set_deriv_val_cond x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (S_valuations_of_two_are_unit _).1 (C.S x).alpha_idempotent_on_projection h.1
  choose q0 hq using hq
  have product_cardinality_term := s.bounded_equiv σ
  have cross_term_matrix := fun x d => hL.2.1 K F D u s _ _ _ ((S_valuations_of_two_are_unit (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have reflection_fixes_v := fun x d k => type_index_characterization hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have s0 := fun x => hL.2.1 K F D u s _ _ _ (S_valuations_of_two_are_unit _).1 (C.S x).alpha_idempotent_on_projection (hq x)
  have lam_sq_over_56 : X ≠ 0 := hX x0 ▸ (s0 x0).1
  have set_def : valuation_int_part X = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x0).base_valuation _ (C.S x0).δ0 (q0 x0)).1 fun _ _ => Iff.rfl
    rw [← hX x0, g1, (C.S x0).valuation_int_zero]
  have teichmuller_lift_zero_teichmuller_lift_aggregation : ∀ x d, total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u = X := fun x d => valuation_injective_on_positive (cross_term_matrix x d).1 lam_sq_over_56
    (hX x ▸ hL.2.2.1 K F D u s _ _ _ (bs x) (hq x) (C.frob x) d) (((ty x).1 d).trans set_def.symm)
  have reindex_multiset_element := fun x d k => (perm_invariance_of_valuation_dichotomy_main σ ((cross_term_matrix x d).2.1 σ) k).2 ((reflection_fixes_v x d k).2.2 trivial)
  have galois_stability_and_eigenvalue_rigidity := fun x d o => valuation_product_identity_valuation_dichotomy_main (seventh_power_product_identity_from_valuation hD) hL product_cardinality_term ((S_valuations_of_two_are_unit (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) (reindex_multiset_element x d 0)
    (reindex_multiset_element x d 1) o
  have h_cardinality := fun x => hL.2.1 K F D _ product_cardinality_term _ _ _ (S_valuations_of_two_are_unit _).1 (C.S x).alpha_idempotent_on_projection (hq x)
  have subtype_injection : ∀ x, total_rank_sum D (C.S x).base_valuation (C.S x).δ0 (u ∘ σ) = X := fun x => ((s0 x).2.1 σ).trans (hX x)
  have prime_divisor_valuation_one : ∀ x d, total_rank_sum D ((C.S x).w d) ((C.S x).δ d) (u ∘ σ) = X := fun x d => ((cross_term_matrix x d).2.1 σ).trans (teichmuller_lift_zero_teichmuller_lift_aggregation x d)
  simp only [prime_divisor_valuation_one] at galois_stability_and_eigenvalue_rigidity
  have level_c_preservation := fun d => lt_preserved_under_direction s.ne (C.S x0) d σ key_bound
  replace level_c_preservation := fun d => (level_c_preservation d).trans_eq (derivation_symmetric_fn_perm_invariant _ u σ).symm
  replace key_bound := key_bound.trans_eq (derivation_symmetric_fn_perm_invariant _ u σ).symm
  have h_edge_min_valuation := fun e => edge_min_valuation_inequality s hB C sub e (i := σ 0) (j := σ 1) (σ.injective.ne (by decide))
  have upper_half_digit := fun δ => mem_of_list_in_construction one_pos (sum_of_two_elements_in_enumerated_list (D := D) δ u (σ 0) (σ 1))
  have p_is_nonunit := fun w => perm_invariance_of w u σ
  have shift_odd_indexed_linear_map := edge_or_valuation_bound_valuation_dichotomy_main s.ne f hB C sub
  have mu := fun δ a => mem_of_list_in_construction one_pos (mem_derivation_set D δ u (σ a))
  have deg_lex_monomial_order := fun δ a b => mem_of_list_in_construction one_pos (ratio_in_span_of_derivatives (D := D) δ u (σ a) (σ b))
  have membership_predicate_from_set_family := fun δ a b c => pp_element_in_level_set (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => not_special_when_uniform s.ne (C.S x0) (i := σ i)
  have triple_y_one_one_y_inv := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨one_le_I1, three_le_two_pow_I1⟩ := product_cardinality_term.derivation_ratio_identities
  have v0 := product_cardinality_term.ne 0; have v1 := product_cardinality_term.ne 1; have v2 := product_cardinality_term.ne 2; have v3 := product_cardinality_term.ne 3
  have h_beta_2 := product_cardinality_term.off 0 1 (by decide)
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have back : ∀ x d {a b : F}, (C.S x).w d a = (C.S x).w d b → (C.S x).base_valuation a = (C.S x).base_valuation b := fun x d _ _ h =>
    le_antisymm (complex_structure_derivation_valuation_complex.valuation_min_monotone _ d h.le) (complex_structure_derivation_valuation_complex.valuation_min_monotone _ d h.ge)
  have units : ∀ x d, with_gamma_self_bound ((C.S x).w d) v → ¬ with_gamma_self_bound (C.S x).base_valuation v → (C.S x).base_valuation (v 0) = (C.S x).base_valuation (v 1) →
      ∀ i, (C.S x).base_valuation (v i) = norm_sup (C.S x).base_valuation v := fun x d o n e i => by
    have weight_vector_root_height_bounds_3_3 : (C.S x).base_valuation (v 3) = norm_sup (C.S x).base_valuation v := valuation_min_char_fin4.2 fun j => complex_structure_derivation_valuation_complex.valuation_min_monotone _ d (valuation_min_char_fin4.1 (o.stdBasis_x product_cardinality_term).2 j)
    have period_matrix_col0 : (C.S x).base_valuation (v 1) = (C.S x).base_valuation (v 3) := le_antisymm (valuation_min_char_fin4.1 weight_vector_root_height_bounds_3_3 1) (not_lt.1 fun c => n ⟨e ▸ c, c⟩)
    fin_cases i
    exacts [e.trans (period_matrix_col0.trans weight_vector_root_height_bounds_3_3), period_matrix_col0.trans weight_vector_root_height_bounds_3_3, (back x d (o.stdBasis_x product_cardinality_term).1).trans weight_vector_root_height_bounds_3_3, weight_vector_root_height_bounds_3_3]
  have analytic_family_q_expansion : ¬ with_gamma_self_bound (C.S x0).base_valuation v := fun o => nm 3 (fun d =>
    (with_gamma_self_bound.stdBasis_x product_cardinality_term ⟨complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d o.1, complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d o.2⟩).2.trans (p_is_nonunit _)) m
  obtain ⟨d0, valuation_int_zero⟩ : ∃ d, with_gamma_self_bound ((C.S x0).w d) v := by
    by_contra c
    exact nm 1 (fun d => ((valuation_dichotomy_valuation_dichotomy_main product_cardinality_term (hD K F D _ product_cardinality_term _ (level_c_preservation d)).1).resolve_right fun p =>
      c ⟨d, p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩).2.trans (p_is_nonunit _)) m
  obtain ⟨h_beta_le_iterate, sum_three_permuted_u_equals_one⟩ := hD K F D _ product_cardinality_term _ key_bound
  have pu := (valuation_dichotomy_valuation_dichotomy_main product_cardinality_term h_beta_le_iterate).resolve_right fun p => analytic_family_q_expansion ⟨p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩
  have un := units x0 d0 valuation_int_zero analytic_family_q_expansion (pu.1.trans pu.2.symm)
  have ne : pp_element D v 0 1 3 ≠ 0 ∧ pp_element D v 1 3 3 ≠ 0 := by
    constructor <;> intro z <;> exact lam_sq_over_56 (by rw [← (galois_stability_and_eigenvalue_rigidity x0 d0 valuation_int_zero).1, z]; simp)
  have h_u0_u1_ne_zero : derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [pp_element, z])
  have h_cubic_bound_5 : derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [pp_element, z])
  have max_distance : ∀ x d, with_gamma_self_bound ((C.S x).w d) v → (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) < (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) →
      (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) = (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ∧ (C.S x).w d (v 0) = (C.S x).w d (v 1) :=
    fun x d o r => by
      have a : (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) = (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← one_le_I1])
      have b := (galois_stability_and_eigenvalue_rigidity x d o).2
      simp only [pp_element, map_mul, map_pow, ← a] at b
      exact ⟨a, mul_right_cancel₀ (by simp [v3, h_cubic_bound_5]) (mul_left_cancel₀ (by simp [v3]) b)⟩
  have c0 : ∀ x d, with_gamma_self_bound ((C.S x).w d) v → (C.S x).base_valuation (pp_element D v 0 1 3 * pp_element D v 1 3 3) ^ 7 = X := fun x d o => by
    rw [← map_pow]
    exact valuation_injective_on_positive (by simp [ne]) lam_sq_over_56 (by rw [← (galois_stability_and_eigenvalue_rigidity x d o).1, ← map_mul, ← map_pow, (C.S x).size]) (by rw [set_def, (C.S x).valuation_int_zero])
  obtain ⟨g, hg⟩ : ∃ g, g = ((v 0 + v 1) / v 3) ^ 7 * (pp_element D v 1 3 3 ^ 2 * (v 3 / v 1) ^ 6) := ⟨_, rfl⟩
  have permuted_u_nonzero : g ≠ 0 := by rw [hg]; simp [h_beta_2, v1, v3, ne]
  have start : (C.S x0).w d0 (g ^ 7) = X * (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
    obtain ⟨τ, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide
    have matrix_dim : (C.S x0).base_valuation (v 2 + v 3) < norm_sup (C.S x0).base_valuation v := by
      rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination product_cardinality_term.all_four_holds, Valuation.map_neg]
    have N : witt_congruence_pair D (C.S x0).base_valuation (v ∘ τ) := ⟨by rwa [derivation_symmetric_fn_perm_invariant _ v τ, cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main _ v τ 0 1, pp_permutation_equivariance_valuation_dichotomy_main _ v τ 2 3, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, max_comm],
      by simpa [t0, t1, un] using matrix_dim, by simpa [t0, t1, bound_on_bind_one_pow_lie_lattice_entry_bounds, un] using matrix_dim⟩
    have a := valuation_bound_on_rational_expression hL.2.1 (product_cardinality_term.bounded_equiv τ) (S_valuations_of_two_are_unit _).1 (C.S x0).alpha_idempotent_on_projection (hq x0) N (fun i => (un _).trans (perm_invariance_of _ v τ).symm)
      (by rw [(h_cardinality x0).2.1, subtype_injection, ← c0 x0 d0 valuation_int_zero, derivation_symmetric_fn_perm_invariant _ v τ, map_mul, ← valuation_of_pp_element (un 3), ← valuation_of_pp_element (un 3),
            show 14 = 2 * 7 from rfl, pow_mul, sq]
          exact pow_lt_pow_left₀ ((mul_le_mul_right (pp_bounded_by_f _ _ _ _) _).trans_lt (mul_lt_mul_of_pos_right
            ((le_max_left _ _).trans_lt key_bound) (zero_le'.trans_lt key_bound))) zero_le' (by norm_num))
    obtain ⟨ρ, E, product_triple_homomorphism, residue_field_alg_instance, exp_quadratic_approx⟩ := reindex_multiset_element x0 d0 2
    have b := (hL.2.2.2.2.1 K F D _ (product_cardinality_term.bounded_equiv τ) _ _ _ (bs x0) (hq x0) (C.frob x0) d0 (τ⁻¹ * ρ) _ E
      (by simp [product_triple_homomorphism, ← t0]) (.inl ⟨N, rfl⟩) (by convert residue_field_alg_instance using 1; ext; simp)).trans_lt (mul_lt_of_lt_one_left
        (zero_lt_iff.2 (by rw [(h_cardinality x0).2.1]; exact (h_cardinality x0).1)) (pow_lt_one₀ zero_le' (S_valuations_of_two_are_unit _).1 (by norm_num)))
    rw [perm_valuation_formula _ v τ, (h_cardinality x0).2.1, subtype_injection] at a b
    rw [perm_valuation_formula _ v ρ, prime_divisor_valuation_one, product_triple_homomorphism] at exp_quadratic_approx
    simp only [Function.comp_apply, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds] at a b
    generalize normalized_cross_term D _ _ _ / v 2 = schwarz_lemma_monotonicity at a b
    have kronecker_pow_eq : ((C.S x0).base_valuation ((∏ i, v i) ^ 2 / v 2) * (C.S x0).base_valuation E ^ 7) ^ 7 = X := by
      rw [← map_pow _ E, ← map_mul, ← map_pow] at exp_quadratic_approx ⊢
      exact valuation_injective_on_positive (fun z => lam_sq_over_56 (exp_quadratic_approx ▸ (Valuation.zero_iff _).2 ((Valuation.zero_iff _).1 z))) lam_sq_over_56 (by rw [← exp_quadratic_approx, (C.S x0).size]) (by rw [set_def, (C.S x0).valuation_int_zero])
    have c := (C.S x0).base_valuation.map_sub_lt (pow_seven_order (b.trans_eq kronecker_pow_eq.symm)) (pow_seven_order (a.trans_eq kronecker_pow_eq.symm))
    rw [sub_sub_sub_cancel_left] at c
    rw [← ((C.S x0).w d0).map_eq_of_sub_lt (complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d0 c), ← map_pow _ _ 7, ← map_mul,
      show derivative_ratio_valuation_dichotomy_main D (v 3 / v 1) = -derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) by rw [valuation_quotient_rule_pairing_valuation_bounds v3 v1, valuation_quotient_rule_pairing_valuation_bounds v1 v3]; ring, Fin.prod_univ_four] at exp_quadratic_approx
    obtain ⟨-, h_upper_unipotent_apply⟩ := max_distance x0 d0 valuation_int_zero (complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d0 (sum_three_permuted_u_equals_one un))
    have h_log_sum_two_three := (valuation_int_zero.stdBasis_x product_cardinality_term).1
    have p := (galois_stability_and_eigenvalue_rigidity x0 d0 valuation_int_zero).1
    have one_le_Co_choice_cardinality_bounds_2 : (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) = -(v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) + v 0 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) := by
      rw [one_le_I1]; linear_combination three_le_two_pow_I1
    have h_snd := valuation_int_zero.2
    have p1 := pos ((C.S x0).w d0) v1; have two_pow_le_ack_three := pos ((C.S x0).w d0) v3; have one_point_to_pair_snd := pos ((C.S x0).w d0) h_cubic_bound_5
    have pt := pos ((C.S x0).w d0) h_u0_u1_ne_zero
    have eq := (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (exp_quadratic_approx.trans p.symm)
    rw [hg, ← exp_quadratic_approx]
    unfold pp_element at eq ⊢
    generalize derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) = y at eq one_le_Co_choice_cardinality_bounds_2 one_point_to_pair_snd ⊢
    generalize derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) = z at eq one_le_Co_choice_cardinality_bounds_2 ⊢
    generalize derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) = t at eq one_le_Co_choice_cardinality_bounds_2 pt
    have := p1.ne'; have := two_pow_le_ack_three.ne'; have := one_point_to_pair_snd.ne'
    have lt : (C.S x0).w d0 (v 0 * t) < (C.S x0).w d0 (v 2 * z) := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le' ?_
      have : (C.S x0).w d0 (v 2 * z) ^ 7 = (C.S x0).w d0 (v 0 * t) ^ 7 * ((C.S x0).w d0 (v 3) / (C.S x0).w d0 (v 1)) := by
        simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, h_upper_unipotent_apply, h_log_sum_two_three] at eq ⊢
        have k := congrArg (· * ((C.S x0).w d0 (v 3) ^ 4 * (C.S x0).w d0 (v 1) ^ 3 / (C.S x0).w d0 y ^ 7)) eq
        refine Eq.trans ?_ (k.trans ?_) <;> field_simp
      rw [this]
      exact lt_mul_of_one_lt_right (pow_pos (by rw [map_mul, h_upper_unipotent_apply]; exact mul_pos p1 pt) _) ((one_lt_div₀ p1).2 h_snd)
    have eβ : (C.S x0).w d0 (v 0 + v 1) = (C.S x0).w d0 (v 3) * (C.S x0).w d0 z / (C.S x0).w d0 y := by
      rw [eq_div_iff one_point_to_pair_snd.ne', ← map_mul, one_le_Co_choice_cardinality_bounds_2, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ lt, map_mul, h_log_sum_two_three]
    simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, h_upper_unipotent_apply, h_log_sum_two_three, eβ]
    field_simp
  let P := fun w : Valuation F Γ => with_gamma_self_bound w v ∧ w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) < w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3))
  let val := fun e : Σ x, (C.S x).Dir => if P ((C.S e.1).w e.2) then (C.S e.1).w e.2 (g ^ 7) else 0
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 →
      val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ log_cubed_bound (val e') = log_cubed_bound (val e) - l * valuation_int_part (val e) := fun e e' he n => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have c : ∀ a b : F, a ∈ bounded_integer_span_derivation_valuation_complex 1 (test_list D ((C.S e.1).δ e.2) u) → b ∈ bounded_integer_span_derivation_valuation_complex 1 (test_list D ((C.S e.1).δ e.2) u) →
        (C.S e.1).w e.2 a < (C.S e.1).w e.2 b → (C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b := fun a b ha hb => by
      rw [← not_le, ← not_le, valuation_order_agreement_on_elements (fun g hg => (t g (sub _ _ hg)).2.2) (sublist_monotone (by norm_num) hb)
        (sublist_monotone (by norm_num) ha)]
      exact id
    have p : P ((C.S e.1).w e.2) := by by_contra k; exact n (if_neg k)
    have p' : P ((C.S e'.1).w e'.2) :=
      ⟨⟨c _ _ (mu _ 0) (mu _ 3) p.1.1, c _ _ (mu _ 1) (mu _ 3) p.1.2⟩, c _ _ (deg_lex_monomial_order _ 0 1) (deg_lex_monomial_order _ 0 3) p.2⟩
    simp only [val, if_pos p, if_pos p']
    refine C.edge_valuation_difference_bound he (sub _ _ ?_) (by simp [permuted_u_nonzero])
    rw [hg]
    exact sublist_monotone (by norm_num) (membership_power_in_scaled_level 7 (mem_mul_of_mem_levels (pow_ne_zero 7 (div_ne_zero h_beta_2 v3)) (membership_power_in_scaled_level 7
      (quotient_in_span_set one_pos (sum_of_two_elements_in_enumerated_list _ u (σ 0) (σ 1)) (mem_derivation_set D _ u (σ 3)) v3)) (mem_mul_of_mem_levels (pow_ne_zero 2 ne.2)
      (membership_power_in_scaled_level 2 (membership_predicate_from_set_family _ 1 3 3)) (membership_power_in_scaled_level 6 (quotient_in_span_set one_pos (mem_derivation_set D _ u (σ 3)) (mem_derivation_set D _ u (σ 1)) v1)))))
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (val e) := fun ⟨x, d⟩ => (shift_odd_indexed_linear_map ⟨x, d⟩).elim .inl fun ⟨h1, h2⟩ =>
    (h_edge_min_valuation ⟨x, d⟩).imp_right fun h4 => by
      by_cases p : P ((C.S x).w d)
      swap
      · simp only [val, if_neg p]; simp [valuation_int_part]
      have degree_triple := (p.1.stdBasis_x product_cardinality_term).2.trans (p_is_nonunit _)
      have c : 0 ≤ valuation_int_part ((C.S x).w d (pp_element D v 1 3 3)) := (h2 _ _ _ degree_triple ne.2).1
      have k := h1 (σ 1)
      rw [to_fin_conversion, ← degree_triple] at k
      change valuation_int_part ((C.S x).w d (v 1)) - valuation_int_part ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ valuation_int_part ((C.S x).w d (v 1)) - valuation_int_part ((C.S x).w d (v 3)) at k
      change min (valuation_int_part ((C.S x).w d (v 0))) (valuation_int_part ((C.S x).w d (v 1))) ≤ valuation_int_part ((C.S x).w d (v 0 + v 1)) at h4
      rw [(max_distance x d p.1 p.2).2, min_self] at h4
      simp only [val, if_pos p]
      rw [map_pow, residue_pow (by simp [permuted_u_nonzero]), hg, map_mul, map_mul, map_pow, map_pow, map_pow,
        second_component_multiplicative (by simp [h_beta_2, v3]) (by simp [ne, v1, v3]), second_component_multiplicative (by simp [ne]) (by simp [v1, v3]), residue_pow (by simp [h_beta_2, v3]),
        residue_pow (by simp [ne]), residue_pow (by simp [v1, v3]), valuation_div_ordered_group_valuation h_beta_2 v3, valuation_div_ordered_group_valuation v3 v1]
      push_cast; omega
  have p0 : P ((C.S x0).w d0) := ⟨valuation_int_zero, complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d0 (sum_three_permuted_u_equals_one un)⟩
  have q0 : (C.S x0).w d0 ((v 3 / v 1) ^ 7) ≠ 0 := by simp [v1, v3]
  have bit_length_le_threshold : log_cubed_bound ((C.S x0).w d0 ((v 3 / v 1) ^ 7)) = 0 := by
    rw [(C.S x0).size, map_pow, map_div₀, (un 3).trans (un 1).symm, div_self (pos _ v1).ne', one_pow, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  have relative_measure_of_cell_submodule : log_cubed_bound (val ⟨x0, d0⟩) = log_cubed_bound X := by simp only [val, if_pos p0]; rw [start, first_component_multiplicative lam_sq_over_56 q0, bit_length_le_threshold, add_zero]
  have approx_zero_diophantine_approximation_main_3 : valuation_int_part (val ⟨x0, d0⟩) < 0 := by
    have : 1 < (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
      rw [map_pow, map_div₀]; exact one_lt_pow₀ ((one_lt_div₀ (pos _ v1)).2 valuation_int_zero.2) (by norm_num)
    rw [lex_order_lt_iff_lex_order_valuation_injectivity one_ne_zero q0, bit_length_le_threshold, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, one_valuation_int_part_algebraic_laws] at this
    simp only [val, if_pos p0]; rw [start, second_component_multiplicative lam_sq_over_56 q0, set_def, zero_add]
    exact (this.resolve_left (lt_irrefl _)).2
  obtain ⟨e1, he⟩ := (h3 ⟨x0, d0⟩).resolve_right approx_zero_diophantine_approximation_main_3.not_ge
  obtain ⟨n1, l, hl, e⟩ := h2 _ _ he (by simp only [val, if_pos p0]; simp [permuted_u_nonzero])
  have g23_has_valuation_one : log_cubed_bound X < log_cubed_bound (val e1) := by
    have : (valuation_int_part (val ⟨x0, d0⟩) : ℝ) < 0 := by exact_mod_cast approx_zero_diophantine_approximation_main_3
    rw [e, relative_measure_of_cell_submodule]; nlinarith
  refine (C.max val (log_cubed_bound X < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n b => ?_) h2 h3 n1 g23_has_valuation_one).elim fun Y y =>
    approx_zero_diophantine_approximation_main_3.ne ((congrArg valuation_int_part (y.2.2 _)).trans y.2.1)
  have p : P ((C.S x).w d) := by by_contra k; exact n (if_neg k)
  simp only [val, if_pos p] at b
  have pc : P (C.S x).base_valuation := by
    by_contra k
    refine absurd (rank_mono_x (a := (C.S x).base_valuation (g ^ 7)) (b := X) (by simp [permuted_u_nonzero]) ?_) (not_le.2 ((C.S x).size d _ ▸ b))
    obtain ⟨a1, a2⟩ := max_distance x d p.1 p.2
    have a1 := back x d a1; have a2 := back x d a2
    have h_kron_delta_add : (C.S x).base_valuation (v 0 + v 1) ≤ (C.S x).base_valuation (v 1) := (C.S x).base_valuation.map_add_le a2.le le_rfl
    rw [map_pow]
    by_cases o : with_gamma_self_bound (C.S x).base_valuation v
    · rw [← c0 x d p.1, show g = pp_element D v 0 1 3 * pp_element D v 1 3 3 * (((v 0 + v 1) / v 1) ^ 7 *
        (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) / derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 * (v 1 / v 0)) by
          rw [hg]; unfold pp_element; generalize derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) = y; generalize derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) = t at h_u0_u1_ne_zero ⊢; field_simp,
        map_mul _ _ (_ * (v 1 / v 0))]
      refine pow_le_pow_left₀ zero_le' (mul_le_of_le_one_right' ?_) 7
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_div₀, a2, div_self (pos _ v1).ne', mul_one, a1]
      exact mul_le_one' (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ v1)).2 h_kron_delta_add))
        (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ h_u0_u1_ne_zero)).2 (not_lt.1 fun c => k ⟨o, c⟩)))
    have un := units x d p.1 o a2
    have valuation_bound_submodule : norm_sup (C.S x).base_valuation v ≠ 0 := un 1 ▸ (pos _ v1).ne'
    have perm_cond_apply := pp_bounded_by_f (D := D) (C.S x).base_valuation v 1 3
    rw [← subtype_injection x, hg, map_mul, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, un 3, un 1, div_self valuation_bound_submodule, one_pow, mul_one,
      ← valuation_of_pp_element (un 3)]
    by_cases z : cross_pair_norm D (C.S x).base_valuation v < pair_sup D (C.S x).base_valuation v
    · rw [(h_cardinality x).2.2 z]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [min_pair_ratio, un 0, un 1, un 2, un 3, max_self, min_self, div_self valuation_bound_submodule, one_pow, div_one]
      gcongr
    have nz : ¬ exists_small_pair D (C.S x).base_valuation v := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (product_cardinality_term.bounded_equiv (Equiv.swap 1 i.succ)) _ (by rw [derivation_symmetric_fn_perm_invariant]; exact lt_preserved_under_direction product_cardinality_term.ne _ d _ hi)).1
      rw [perm_invariance_of, ← (p.1.stdBasis_x product_cardinality_term).2] at this
      fin_cases i
      · exact z (by rw [good_tuple_drop, cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main _ v _ 0 1, pp_permutation_equivariance_valuation_dichotomy_main _ v _ 2 3] at hi; exact hi)
      · exact this.ne ((Valuation.map_add_eq_of_lt_right _ ((p.1.stdBasis_x product_cardinality_term).1 ▸ p.1.1)).trans (p.1.stdBasis_x product_cardinality_term).1)
      · exact this.ne (Valuation.map_add_eq_of_lt_right _ p.1.1)
    rw [total_rank_sum, dif_neg nz, show 14 = 2 * 7 from rfl, pow_mul]
    exact pow_le_pow_left₀ zero_le' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' ((div_le_one₀ (zero_lt_iff.2 valuation_bound_submodule)).2
      (un 1 ▸ h_kron_delta_add)))).trans (pow_le_pow_left₀ zero_le' (le_max_of_le_left perm_cond_apply) 2)) 7
  have all : ∀ d', P ((C.S x).w d') := fun d' =>
    ⟨⟨complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d' pc.1.1, complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d' pc.1.2⟩, complex_structure_derivation_valuation_complex.valuation_order_respects_height _ d' pc.2⟩
  simp only [val, if_pos (all _)]
  exact ⟨fun d' => ⟨by simp [permuted_u_nonzero], by simp only [(C.S x).size]⟩,
    fun h => nonneg_finsupp_sum_zero_implies_zero ((C.S x).fin _) h ((C.S x).sum _).le⟩

end bounded_height_framework.valuation_dichotomy_main
