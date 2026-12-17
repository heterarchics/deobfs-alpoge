import Proofs.frobenius_lift_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix X
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)

theorem local_equiv_compose_shift {p : ℕ} {e : Loc p} {b h h'} (s : e.equivalence_mod_G h h') (N : ℕ) : e.equivalence_mod_G (e.iterated_twist b N h) (e.iterated_twist b N h') := by
  induction N with
  | zero => exact s
  | succ N ih =>
    obtain ⟨k, m, q⟩ := ih
    exact ⟨k.map e.σ, group_map_ring_hom_preserves_membership e.σ.toRingHom iterate_R_ge_two (fun a h => (e.sigma_on_W ⟨a, h⟩).2) m, by rw [Loc.iterated_twist, Loc.iterated_twist, q, Matrix.map_mul, mul_assoc]⟩
theorem local_equiv_trans {p : ℕ} {e : Loc p} {h h' h''} (s : e.equivalence_mod_G h h') (t : e.equivalence_mod_G h' h'') : e.equivalence_mod_G h h'' :=
  let ⟨_, m, q⟩ := s
  let ⟨_, m', q'⟩ := t
  ⟨_, mul_mem m m', by rw [q', q, mul_assoc]⟩
set_option maxHeartbeats 1000000 in
theorem height_bound_from_derivations_weight_support_and_adic_conditions (k : set_indicator_representation hensel_lift_structure) (psi : extension_step_statement) (height_range_card : nonempty_perfectoid_data) (perturbed_matrix : trace_norm_inequality) (coherence_axiom_holds : coherence_axiom) (property_one_from_group_and_function : equivariant_polynomial_functor_property) (field_extension_factorization : pair_stability_property) (tow : unique_solution_existence_property) (good_prong_implies_main_result : solution_independence_property) (co_exp_ad_eq_xi : period_axiom)
    (group_theoretic_consequence : solution_galois_compatibility_property) (opaque_combinatorial_conclusion : equivariant_lift_property) (bounded_inverse_property_under_hypotheses : bounded_inverse_property) : main_existence_conjecture_p_adic_valuation_galois_2 := fun D 𝒞 g s => by
  obtain ⟨c, c0, u⟩ := bounded_inverse_property_under_hypotheses D 𝒞 g s
  obtain ⟨c', -, v⟩ := (k.tower_le_prod (set_indicator_representation.tower_le_prod psi ((eval_mod_p height_range_card).tower_le_prod ((eval_mod_p perturbed_matrix).tower_le_prod (set_indicator_representation.tower_le_prod coherence_axiom_holds (set_indicator_representation.tower_le_prod property_one_from_group_and_function (set_indicator_representation.tower_le_prod field_extension_factorization (set_indicator_representation.tower_le_prod tow (set_indicator_representation.tower_le_prod good_prong_implies_main_result
    (set_indicator_representation.tower_le_prod co_exp_ad_eq_xi (set_indicator_representation.tower_le_prod group_theoretic_consequence opaque_combinatorial_conclusion))))))))))) D 𝒞 g s
  refine ⟨c + c', by omega, fun p _ e t l => ?_⟩
  obtain ⟨J, ok, ⟨-, ⟨r⟩⟩, ⟨_, perturbed_matrix⟩, coherence_axiom_holds, property_one_from_group_and_function, field_extension_factorization, tow, good_prong_implies_main_result, co_exp_ad_eq_xi, group_theoretic_consequence, opaque_combinatorial_conclusion⟩ := v p e t (by omega)
  have witt_trunc_lift : ∀ {P Q : triplet_structure e}, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q P := fun n => (coherence_axiom_holds.1 _ _ n).1
  have tr : ∀ {P Q T : triplet_structure e}, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q T → approx_pair_polynomial_approximation_bounds_2 P T := fun n m => (coherence_axiom_holds.1 _ _ n).2.1 _ (.inl m)
  have submatrix_2 : ∀ {P Q : triplet_structure e} {h b h' b'}, structure_special_element_closure_congruence P h b → structure_special_element_closure_congruence Q h' b' → approx_pair_polynomial_approximation_bounds_2 P Q → b = b' ∧ e.equivalence_mod_G h h' := fun a b n =>
    ((coherence_axiom_holds.2 _ _ _ a).2.2.2.2.1 _ _ _ b).1 n
  have at_5 : ∀ {h h'}, e.equivalence_mod_G h h' → e.equivalence_mod_G h' h := fun ⟨_, m, q⟩ => ⟨_, (J.inverse_and_lift_in_subring m).1, by rw [q, mul_assoc, (J.unit_inverse_in_group (seq_q_param_toM m)).1, mul_one]⟩
  refine ⟨constant_gamma_eta r, fun N P h b h' m x z => ?_, ?_, ?_, ?_, ?_, ?_, fun N P h b h' Q Λ Δ Δ' m y x x' => ?_⟩
  · obtain ⟨k, mk, G', w'⟩ := (perturbed_matrix r ⊤ b).1 h' x
    have f : period_domain_seminorm_axiom_bundle P h b := ⟨1, one_mem _, iff_nonneg.2 (diagonal_matrix_weight_support (to_nat_primrec e.μ).zero_mem _), (mul_one h).symm ▸ m⟩
    obtain ⟨G, w⟩ := J.existence_of_G f
    obtain ⟨k', rfl, -⟩ := (J.inverse_and_lift_in_subring mk).2
    obtain ⟨U, U', V, option_elim_int, -⟩ := (perturbed_matrix r ⊤ b).2.2 N h _ G G' ((perturbed_matrix r ⊤ b).2.1 h G w (J.membership_in_G coherence_axiom_holds f)) w w' fun i j => by
      rw [← mul_assoc, mul_apply, Finset.mul_sum]
      exact sum_mem fun q _ => mul_assoc (_ : e.K) _ _ ▸ mul_mem (z i q) (k' q j).2
    obtain ⟨Q, st⟩ := (tow r ok N ⟨b, h, _, U, U', V, option_elim_int⟩ P f).1
    obtain ⟨_, -, -, map_int_poly_to_rat⟩ := id st.2.1
    exact ⟨Q, _, P, Q, (coherence_axiom_holds.2 _ _ _ m).1, (coherence_axiom_holds.2 _ _ _ map_int_poly_to_rat).1, ⟨_, map_int_poly_to_rat⟩, ⟨_, mk, rfl⟩, st⟩
  · rintro N P h b h' Q m ⟨𝔞, P₁, Q₁, n, n', ⟨h'', map_int_poly_to_rat⟩, s, ⟨_, -, -, m₁⟩, ⟨k, mk, -, m₂⟩, -⟩
    obtain rfl := (submatrix_2 m m₁ n).1
    exact ⟨h'', map_int_poly_to_rat, local_equiv_trans (local_equiv_compose_shift s N) (local_equiv_trans ⟨k, mk, rfl⟩ (submatrix_2 m₂ map_int_poly_to_rat n').2)⟩
  · rintro N P P' h' h'' Q Q' ⟨𝔞, P₁, Q₁, n, n', -, s, st⟩ ⟨𝔟, P₂, Q₂, o, o', -, s', st'⟩ q sl
    have p_is_nonunit := tr (tr (witt_trunc_lift n) q) o
    obtain ⟨_, -, -, m₁⟩ := id st.1
    obtain ⟨_, -, -, m₂⟩ := id st'.1
    obtain ⟨k, mk, -, m₃⟩ := id st.2.1
    have prime_bound := (submatrix_2 m₁ m₂ p_is_nonunit).1
    obtain ⟨_, G', _, -, w', -⟩ := 𝔟.ok
    rw [← prime_bound] at w'
    have s₂ := local_equiv_trans (local_equiv_trans (at_5 s) sl) s'
    obtain ⟨Q₃, n₃, f₃⟩ := (field_extension_factorization Q₁ _ _).2 _ _ m₃ (local_equiv_trans (at_5 ⟨k, mk, rfl⟩) (local_equiv_compose_shift s₂ N)) (((field_extension_factorization _ _ _).1 st.1).2.2.2 N _ _ w')
    obtain ⟨𝔠, e1, e2, g_inverse_lipschitz, sc⟩ := co_exp_ad_eq_xi r ok N 𝔞 _ _ P₂ Q₃ 𝔟.h 𝔟.h' G' st p_is_nonunit n₃ (prime_bound ▸ st'.1) w' s₂ f₃
    exact tr ((coherence_axiom_holds.1 _ _ (tr (witt_trunc_lift n') n₃)).2.1 _ (.inr ((tow r ok N 𝔟 P₂ st'.1).2 _ _ (good_prong_implies_main_result r ok N 𝔠 𝔟 _ _ (e1.trans prime_bound) e2 g_inverse_lipschitz sc) st'))) o'
  · rintro N P h' Q η m ⟨𝔞, P₁, Q₁, n, n', ⟨_, map_int_poly_to_rat⟩, s, st⟩
    exact ⟨𝔞, _, _, (coherence_axiom_holds.1 _ _ n).2.2.1 η m, (coherence_axiom_holds.1 _ _ n').2.2.1 η m, ((coherence_axiom_holds.2 _ _ _ map_int_poly_to_rat).2.2.1 η m).imp fun _ h => h.1, s,
      (group_theoretic_consequence r ok N 𝔞 _ _ st).1 η m⟩
  · rintro N P h' Q g m ⟨𝔞, P₁, Q₁, n, n', ⟨_, map_int_poly_to_rat⟩, ⟨k, mk, s⟩, st⟩
    obtain ⟨𝔟, e1, e2, block_extract_lower_right⟩ := (group_theoretic_consequence r ok N 𝔞 _ _ st).2 g m
    exact ⟨𝔟, _, _, (coherence_axiom_holds.1 _ _ n).2.2.2.1 g, (coherence_axiom_holds.1 _ _ n').2.2.2.1 g, ⟨_, e1 ▸ (coherence_axiom_holds.2 _ _ _ map_int_poly_to_rat).2.2.2.1 g m⟩,
      ⟨k, mk, by rw [e2, s, mul_assoc]⟩, block_extract_lower_right⟩
  · rintro N P h' Q P' Q' ⟨𝔞, P₁, Q₁, n, n', ⟨_, map_int_poly_to_rat⟩, ⟨k, mk, s⟩, st⟩ cp int_to_rat_coe
    have matrix_conjugate := property_one_from_group_and_function 1
    simp only [pow_one] at matrix_conjugate
    obtain ⟨_, -, -, -, _, _, a₁, -⟩ := id st.1
    obtain ⟨_, -, -, -, _, _, a₂, -⟩ := id st.2.1
    obtain ⟨P₂, c₁⟩ := (matrix_conjugate P₁).1 _ _ _ a₁
    obtain ⟨Q₂, c₂⟩ := (matrix_conjugate Q₁).1 _ _ _ a₂
    obtain ⟨𝔟, e1, e2, block_extract_lower_right⟩ := opaque_combinatorial_conclusion r N 𝔞 _ _ _ _ st c₁ c₂
    exact ⟨𝔟, P₂, Q₂, (((matrix_conjugate P).2 _ cp).1 _ _ c₁).2.2 n, (((matrix_conjugate Q₁).2 _ c₂).1 _ _ int_to_rat_coe).2.2 n', ⟨_, e1 ▸ ((matrix_conjugate Q).2 _ int_to_rat_coe).2.2.2.2 _ _ map_int_poly_to_rat⟩,
      ⟨k.map e.σ, group_map_ring_hom_preserves_membership e.σ.toRingHom iterate_R_ge_two (fun a h => (e.sigma_on_W ⟨a, h⟩).2) mk, by rw [e2, s, Matrix.map_mul]⟩, block_extract_lower_right⟩
  obtain ⟨U, U', ev, eval2_vanishing_specialized, g, ⟨a1, a2, a3, -, a_le_t_minus_invR_times_J_with_Q⟩, ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, -, block_matrix_assembly⟩, z⟩ := u p e t (by omega) r ok N P h b h' Q Λ Δ Δ' m y x x'
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q : (0 : ℝ) < c * p ^ (N + 1) := by positivity
  have q' : (c : ℝ) * p ^ (N + 1) ≤ (c + c' : ℕ) * p ^ (N + 1) := by gcongr; omega
  have le := Real.rpow_le_rpow_of_exponent_le p1.le (show -1 / (c * p ^ (N + 1) : ℝ) ≤ -1 / ((c + c' : ℕ) * p ^ (N + 1)) by
    rw [neg_div, neg_div]; exact neg_le_neg (one_div_le_one_div_of_le q q'))
  have lt := Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (q.trans_le q'))
  exact ⟨U, U', ev, eval2_vanishing_specialized, g, ⟨a1, a2, fun i => (a3 i).trans le, lt, a_le_t_minus_invR_times_J_with_Q⟩, ⟨bound_iterated, k_leq_R_bound, fun i => (card_le_two_pow_T i).trans le, lt, block_matrix_assembly⟩, z⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
