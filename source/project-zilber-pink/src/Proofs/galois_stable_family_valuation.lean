import Proofs.vanishing_set_valuation
import Proofs.galois_analytic_approximation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open Matrix MvPolynomial Filter Topology almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (proportional_entries_from algebraic_closure_Q_in_C)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property)
variable {M : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (c₁ : Fin (C.r 3)) (T : Finset (Fin (C.r 3))) (c₀ : Fin (C.r M))

theorem valuation_one_of_divisor (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) : O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O a)).antisymm
    (h.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O c))))
theorem finite_family_valuation_bounded (O : ValuationSubring ℂ) {κ : Type} [Finite κ] {u : κ → ℂ} (h : u ≠ 0) : ∃ a, u a ≠ 0 ∧ ∀ i, u i / u a ∈ O := by
  obtain ⟨b, index_three⟩ := Function.ne_iff.1 h
  haveI : Nonempty κ := ⟨b⟩
  obtain ⟨a, e⟩ := Finite.exists_max fun i => O.valuation (u i)
  have p := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 index_three)).trans_le (e b)
  exact ⟨a, O.valuation.ne_zero_iff.1 p.ne', fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact (div_le_one₀ p).2 (e i))⟩

def unitary_embedding : Set (Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ) := {e | ∃ x ∈ D.X, ∃ γ : Fin 2 → gl_int D.n,
  γ 1 * (γ 0)⁻¹ ∉ D.tag_of M ∧ C.θ 3 x c₁ ≠ 0 ∧ (fun i => e (.inl (some i))) = proportional_entries_from (C.θ 3) c₁ x ∧
  e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, γ s ∈ D.tag_of 3 ∧ C.θ M (multiplicative_action_instance (γ s) x) c₀ ≠ 0 ∧
    (fun i => e (.inr (s, i))) = proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance (γ s) x)}
variable {C c₁ T c₀} (M0 : 0 < M) (block_matrix_type : 3 ∣ M)
include M0 block_matrix_type
theorem ne_zero_graded_complex_eigenspace {e} (h : e ∈ unitary_embedding C c₁ T c₀) : ∃ b, e (.inr (1, b)) - e (.inr (0, b)) ≠ 0 := by
  obtain ⟨x, m, γ, n, -, -, -, a⟩ := h
  by_contra! k
  obtain ⟨β, b, e⟩ := ((C.base M M0 block_matrix_type).1.sep _ (scaled_sum_in_lattice (a 0).1 m) _ (scaled_sum_in_lattice (a 1).1 m)).1 (rel_from_commuting_products (a 0).2.1 (a 1).2.1 fun b =>
    (congrFun (a 1).2.2 b).symm.trans ((sub_eq_zero.1 (k b)).trans (congrFun (a 0).2.2 b)))
  have := congrArg Subtype.val (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.of_card_le_r field_property_instance dvd_rfl m ⟨(γ 1)⁻¹ * (β * γ 0), mul_mem (inv_mem (a 1).1)
    (mul_mem (set_antitone_in_M block_matrix_type b) (a 0).1)⟩ (by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, ← e, action_inv_right]))
  rw [inv_mul_eq_one.1 this, mul_inv_cancel_right] at n
  exact n b
theorem galois_stability_of_family (σ : ℂ ≃+* ℂ) (h : ∀ a ∈ algebraic_closure_Q_in_C, σ a = a) : ∀ e ∈ unitary_embedding C c₁ T c₀, (fun j => σ (e j)) ∈ unitary_embedding C c₁ T c₀ := by
  rintro e ⟨x, m, γ, n, n1, e1, e2, a⟩
  have ex := C.ex M σ M0 block_matrix_type (h _ (zeta_M_in_set_for_divisible_M C M0 block_matrix_type))
  obtain ⟨x', u, matrix_right_inverse, matrix_left_inverse⟩ := ex.1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl (h _ (zeta_M_in_set_for_divisible_M C three_pos dvd_rfl))).2 _ _ _ matrix_right_inverse (C.wf _ _ _ _ matrix_right_inverse).2.2.1
  have k : ∀ s, ∃ β ∈ D.tag_of 3, congruent_mod_n M (γ s).1 β.1 ∧ matrix_quadratic_form_bounds.F.filtered_module_data D.X (C.θ M) σ (multiplicative_action_instance (γ s) x) (multiplicative_action_instance β x') := fun s => by
    obtain ⟨z, v, l1, choice_q_H_pi_bound⟩ := ex.1 _ (scaled_sum_in_lattice (a s).1 m)
    obtain ⟨β, b, rfl, l⟩ := (transfer_from_class C).map_submodule_by_linear matrix_right_inverse (a s).1 l1
    have := relation_M_transitive (relation_M_symmetric (approx_cong_mul choice_q_H_pi_bound congruent_mod_N_refl)) (relation_M_transitive (l M M0) (approx_cong_mul congruent_mod_N_refl matrix_left_inverse))
    rw [one_mul, mul_one] at this
    exact ⟨β, b, this, ex.2 _ _ _ l1 choice_q_H_pi_bound⟩
  choose β bound_iterated k_leq_R_bound card_le_two_pow_T using k
  exact ⟨x', j.2.1, β, fun w => n ((mem_set_iff_norm_and_coprime (a 1).1 (a 0).1).2 (relation_M_transitive (k_leq_R_bound 1) (relation_M_transitive ((mem_set_iff_norm_and_coprime (bound_iterated 1) (bound_iterated 0)).1 w)
    (relation_M_symmetric (k_leq_R_bound 0))))), (theta_nonzero_equiv_under_relation j _).2 n1, _root_.funext fun i => (congrArg σ (congrFun e1 i)).trans (sigma_preserves j _ i),
    by rw [← map_prod σ, ← map_mul, e2, map_one], fun s => ⟨bound_iterated s, (theta_nonzero_equiv_under_relation (card_le_two_pow_T s) _).2 (a s).2.1,
      _root_.funext fun i => (congrArg σ (congrFun (a s).2.2 i)).trans (sigma_preserves (card_le_two_pow_T s) _ i)⟩⟩
theorem family_is_closed (c : chart_data_structure D) (hT : T ∈ C.𝒯 3) : IsClosed (unitary_embedding C c₁ T c₀) := by
  refine isClosed_iff_ultrafilter.2 fun z 𝒰 le hE => ?_
  obtain ⟨p, hp⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun (e : Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ)
    (p : vec_2 D.n ℝ × (Fin 2 → gl_int D.n)) => p.1 ∈ D.X ∧
    p.2 1 * (p.2 0)⁻¹ ∉ D.tag_of M ∧ C.θ 3 p.1 c₁ ≠ 0 ∧ (fun i => e (Sum.inl (some i))) = proportional_entries_from (C.θ 3) c₁ p.1 ∧
    e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, p.2 s ∈ D.tag_of 3 ∧ C.θ M (multiplicative_action_instance (p.2 s) p.1) c₀ ≠ 0 ∧
      (fun i => e (.inr (s, i))) = proportional_entries_from (C.θ M) c₀ (multiplicative_action_instance (p.2 s) p.1))
    (Eventually.mono (f := 𝒰.toFilter) (p := fun e => e ∈ unitary_embedding C c₁ T c₀) hE fun e he => by
      obtain ⟨x, m, γ, a⟩ := he
      exact ⟨(x, γ), m, a⟩)
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((t _).mul (tendsto_finset_prod T fun i _ => t _)) tendsto_const_nhds (hp.mono fun _ a => a.2.2.2.2.1)
  obtain ⟨g, y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := ultrafilter_limit_point_existence c (card_le_two_pow_T C) three_pos 𝒰 (z := fun e => (p e).1) (hp.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl (some i))).congr' (hp.mono fun _ a => a.2.2.2.1)) hT (right_ne_zero_of_mul_eq_one e2)
  choose β bound_iterated k_leq_R_bound using fun s => zmod_char_group_homomorphism M0 𝒰 (g := fun e => (p e).2 s * (g e)⁻¹)
    ((hp.and y2).mono fun _ a => mul_mem (a.1.2.2.2.2.2 s).1 (inv_mem a.2))
  refine ⟨y, one_le_y_x, β, fun w => ?_, def_delta_weighted_term, h_self_of_nhds_2.symm, e2, fun s => ⟨bound_iterated s, (coefficient_ratio_limit c (C.base M M0 block_matrix_type).1 (scaled_sum_in_lattice (bound_iterated s) one_le_y_x)
    (tendsto_composition_gamma (bound_iterated s) h_zero_set_cover) (x := fun e => multiplicative_action_instance ((p e).2 s) (p e).1) ((hp.and (k_leq_R_bound s)).mono fun e a => ⟨(a.1.2.2.2.2.2 s).2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr (s, i))).congr' (hp.mono fun _ a => (a.2.2.2.2.2 s).2.2))).imp_right Eq.symm⟩⟩
  · obtain ⟨e, a, a0, a1⟩ := (hp.and ((k_leq_R_bound 0).and (k_leq_R_bound 1))).exists
    refine a.2.1 ?_
    convert mul_mem (mul_mem (inv_mem a1) w) a0 using 1
    group
  · have := theta_proportional_under_action (C.base M M0 block_matrix_type).1 a.2 (scaled_sum_in_lattice (a.1.2.2.2.2.2 s).1 a.1.1)
    rwa [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, show β s * ((p e).2 s * (g e)⁻¹)⁻¹ * (p e).2 s = β s * g e by group, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2] at this
theorem eval_separates_family (cn : image_density_property) (c : chart_data_structure D) : ∀ e ∈ unitary_embedding C c₁ T c₀, ∃ h, eval e h ≠ 0 ∧
    ∀ z, polynomial_closure (unitary_embedding C c₁ T c₀) z → eval z h ≠ 0 → z ∈ unitary_embedding C c₁ T c₀ := fun e he => by
  have B := (C.base M M0 block_matrix_type).1
  obtain ⟨b, hb⟩ := ne_zero_graded_complex_eigenspace M0 block_matrix_type he
  obtain ⟨x, m, γ, -, -, -, -, a⟩ := he
  choose S s1 s2 using fun s => B.model.Z_F_family _ (scaled_sum_in_lattice (a s).1 m)
  refine ⟨(∏ s, ∏ i ∈ S s, MvPolynomial.X (.inr (s, i))) * (MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))),
    ?_, fun z hz h => ?_⟩
  · simp only [map_mul, map_prod, map_sub, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i w =>
      (congrFun (a s).2.2 i).trans_ne (div_ne_zero (Finset.prod_ne_zero_iff.1 (s2 s) i w) (a s).2.1)) hb
  simp only [map_mul, map_prod, map_sub, eval_X] at h
  have o : z (.inl (some c₁)) = 1 := by
    simpa only [eval_X, map_one] using hz.eq (MvPolynomial.X (.inl (some c₁))) 1 fun e ⟨x, _, _, _, n, w, _⟩ => by
      rw [eval_X, map_one]; exact (congrFun w c₁).trans (div_self n)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := by
    simpa only [map_mul, map_prod, eval_X, map_one] using hz.eq (MvPolynomial.X (.inl none) *
      ∏ i ∈ T, MvPolynomial.X (.inl (some i))) 1 fun e ⟨x, _, _, _, _, _, w, _⟩ => by
        simpa only [map_mul, map_prod, eval_X, map_one] using w
  have k : ∀ s, ∃ y ∈ D.X, C.θ M y c₀ ≠ 0 ∧ (fun i => z (.inr (s, i))) = proportional_entries_from (C.θ M) c₀ y ∧
      (fun i => z (.inl (some i))) = proportional_entries_from (C.θ 3) c₁ y := fun s => by
    obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := matrix_condition_approximation B (hz.map (fun i => .inr (s, i)) fun e ⟨x, m, γ, _, _, _, _, a⟩ =>
      ⟨_, scaled_sum_in_lattice (a s).1 m, (a s).2⟩) ⟨_, s1 s, Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) s (Finset.mem_univ _)⟩
    exact ⟨y, one_le_y_x, y2, h_zero_set_cover, (vanishing_injection_component_determination cn c identity_satisfies_predicate (fun γ g => ⟨γ, set_antitone_in_M block_matrix_type g, (one_mul _).trans (mul_one _).symm⟩) C M0 block_matrix_type
      (hz.map (Sum.elim (fun i => .inr (s, i)) fun i => .inl (some i)) fun e ⟨x, m, γ, _, _, w, _, a⟩ =>
        ⟨_, scaled_sum_in_lattice (a s).1 m, (a s).2.1, (a s).2.2, w.trans ((congrArg _ (one_one_id _)).trans
          (theta_ratio_equality (theta_proportional_under_action (card_le_two_pow_T C) (a s).1 m))).symm⟩) one_le_y_x y2 h_zero_set_cover).trans (congrArg _ (one_one_id y))⟩
  choose y one_le_y_x y2 h_zero_set_cover def_delta_weighted_term using k
  have n : ∀ s, C.θ 3 (y s) c₁ ≠ 0 := fun s => (div_ne_zero_iff.1 (((congrFun (def_delta_weighted_term s) c₁).symm.trans o).trans_ne one_ne_zero)).1
  choose β bound_iterated k_leq_R_bound using fun s => ((card_le_two_pow_T C).sep _ (one_le_y_x 0) _ (one_le_y_x s)).1 (rel_from_commuting_products (n 0) (n s) (congrFun ((def_delta_weighted_term s).symm.trans (def_delta_weighted_term 0))))
  refine ⟨y 0, one_le_y_x 0, β, fun w => right_ne_zero_of_mul h (sub_eq_zero.2 ?_), n 0, def_delta_weighted_term 0, e2, fun s =>
    ⟨bound_iterated s, by rw [← k_leq_R_bound]; exact ⟨y2 s, h_zero_set_cover s⟩⟩⟩
  have := theta_ratio_equality (c₀ := c₀) (theta_proportional_under_action B w (scaled_sum_in_lattice (bound_iterated 0) (one_le_y_x 0)))
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel_right, ← k_leq_R_bound, ← k_leq_R_bound, ← h_zero_set_cover, ← h_zero_set_cover] at this
  exact congrFun this b
omit M0 block_matrix_type

theorem fderiv_re_eq_mul_re (cn : image_density_property) (ch : group_action_analytic_solution.domain_topology_conditions) (bounded_of_succ : nullstellensatz_closure) (evaluation_norm_bound : valuation_integrality_criterion) : odd_prime_quadratic_form_condition := by
  intro D C M M0 block_matrix_type
  obtain ⟨c, -⟩ := ch D
  choose N triangular_action_conditions hN using fun t : Fin (C.r 3) × C.𝒯 3 × Fin (C.r M) => evaluation_norm_bound _ _ (unitary_embedding C t.1 t.2.1.1 t.2.2)
    (fun b => MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))) (galois_stability_of_family M0 block_matrix_type) fun z hz => by
      simpa only [map_sub, aeval_X] using ne_zero_graded_complex_eigenspace M0 block_matrix_type ((bounded_of_succ _).2 _ (family_is_closed M0 block_matrix_type c t.2.1.2) (eval_separates_family M0 block_matrix_type cn c) hz)
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => triangular_action_conditions t, fun x m γ g O c₀ v nb n n' h => by_contra fun w => ?_⟩
  obtain ⟨c₁, matrix_right_inverse, matrix_left_inverse⟩ := finite_family_valuation_bounded O ((card_le_two_pow_T C).model.ne x m)
  obtain ⟨T, hT, unit_shift_lemma⟩ : ∃ T ∈ C.𝒯 3, 1 ≤ O.valuation (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁) := by
    by_contra! k
    exact nb ⟨c₁, matrix_left_inverse, matrix_right_inverse, k⟩
  obtain ⟨b, hb⟩ := hN (c₁, ⟨T, hT⟩, c₀) O (valuation_one_of_divisor O (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) v)
    (Sum.elim (fun o => o.elim (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁)⁻¹ (proportional_entries_from (C.θ 3) c₁ x))
      fun p => proportional_entries_from (C.θ M) c₀ (![x, multiplicative_action_instance γ x] p.1) p.2)
    ⟨x, m, ![1, γ], fun a => w (by simpa using a), matrix_right_inverse, rfl,
      inv_mul_cancel₀ (O.valuation.ne_zero_iff.1 (zero_lt_one.trans_le unit_shift_lemma).ne'), Fin.forall_fin_two.2
        ⟨⟨one_mem _, (congrArg (C.θ M · c₀) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one x)).trans_ne n, 
          congrArg (proportional_entries_from (C.θ M) c₀) (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one x).symm⟩, g, n', rfl⟩⟩ (by
      rintro ((_ | i) | ⟨s, i⟩)
      · exact (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ unit_shift_lemma))
      · exact matrix_left_inverse i
      · revert s
        exact Fin.forall_fin_two.2 ⟨(h i).1, Set.mem_of_eq_of_mem (sub_add_cancel _ _).symm
          (add_mem ((O.valuation_le_one_iff _).1 (h i).2.le) (h i).1)⟩)
  rw [map_sub (aeval _), aeval_X, aeval_X] at hb
  exact (h b).2.ne hb

end almost_complex_lattice_automorphic.Z.OpSubgroupStructure
