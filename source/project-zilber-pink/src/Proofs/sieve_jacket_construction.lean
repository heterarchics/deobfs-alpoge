module

public import Proofs.weighted_sum_modular

public import Proofs.combinatorial_variance_bound

import Proofs.product_distance_decomposition_3

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space cone_pairing_decomposition

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, valid_params_probabilistic_independence_bounds p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_expand η l ≤ lo η l')
  (T : ∀ l : Λ, algebraic_cocycle_data D n η l)

include h hd

omit h hd in
private def derivation_orbit_set [NeZero p] (h : valid_partition_condition_cone_pairing_decomposition p η Λ) (hp : 3 ≤ p) : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ where
  comb := multiset_product_of_family T
  additive_cone_pairing_decomposition _ a b hE := additive_homomorphism_cone_pairing_decomposition T h hE a b
  transform_smul_linear E t a _ := by
    rw [multiset_product_of_family, multiset_product_of_family, scalar_mul_diameter]
    exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => transform_smul_linear T t _ _
  gram _ a b hE := distance_expansion T h hE a b
  sub _ i _ hE ha := embedding_invariance_cone_pairing_decomposition T h hE i ha
  r_equivariance_under_sl2z E a g hE := by
    rw [multiset_product_of_family, smul_finite_sum]
    exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => (transform_nonneg_output T h _).eqv g _ ((indep_pi_iff.1 hE).1 α)
  span_extension_criterion_span_transcendence_basis_valuation _ _ _ _ _ e := finite_sum_congruence_scaled_grid_lattice_3 fun α _ => transform_congruence_invariant T _ (e α)
  apply_equiv_x _ a _ _ β χ i e hE ha := p_power_update_invariance T h hE a β χ i e ha
  indep_zmod_bound E Z κ a ϱ hE ind ha := by
    rw [unit_index_simplification, unit_index_simplification]
    exact le_implies_shift_invariance (transform_nonneg_output T h _).eqv (bound_by_scalar_of T h _ ha) hE ind κ
  mass E a hE := by rw [unit_index_simplification, distance_to_W_expansion T hE h]
  independence_bound E Z a hE ind := by
    have x := membership_conditions hE h (weighted_sum_in T E fun q => a ((), q))
    have prod := pythagorean_indep_families ind x.1 (loc_implies_of_construction hE.1)
      (membership_conditions hE h ((is_cone_pairing_decomposition T hE h).box _ (weighted_sum_in T E _) _ (W_E_in_cone T E))).1 x.2
      (W_Z_satisfies_predicate hE.1) (fixed_set_of_cocycle_nonempty_closed Z).1.zero (W_Z_satisfies_predicate ind.2.1)
    rw [unit_index_simplification, (indep_pair_map_add_and_orthogonal ind).1, ← distance_to_W_expansion T hE h fun q => a ((), q)]
    simpa using prod.2.1
  relation_implies_domain_membership _ _ _ _ := admissible_structure_entropy_decomposition_determinant.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := pythagorean_product_distance T h hE ind a b hy.2 hy'.2
  pos E Z a y hE one_point_weighted_sum_probabilistic_independence_bounds hy := by
    rw [unit_index_simplification]
    exact nonneg_pairing_probabilistic_independence_bounds_3 (transform_nonneg_output T h _) (reflexivity_of_Le T h _) hE (hy.2.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds)
  moment _ a k hE := satisfies_approximation_property T h hE hp a k
  coprime_cube_multiple_existence E E' a ϱ hE h_k_exists_3 ha := by
    rw [unit_index_simplification, unit_index_simplification]
    simpa using cell_lifting_data (transform_nonneg_output T h _).eqv (iff_not_succ.1 (bound_by_scalar_of T h _ ha)) hE h_k_exists_3
  mean _ a hE := (membership_and_property T h hE a).1.step_mean
  unit _ _ β hE := finite_sum_congruence_scaled_grid_lattice_3 fun α _ => transform_unit_mult_invariant T _ (β α) ((indep_pi_iff.1 hE).1 α)

omit [W.IsDense] h hd in
private theorem scale_one_gives_second {n : ℕ} (x y : divisibility_structure W n) : convex_combination_probabilistic_independence_bounds_3 x y 1 = y := by
  funext E; simp [convex_combination_probabilistic_independence_bounds_3]

open Classical in
theorem jacket_combinatorial_existence [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) :
    ∃ 𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ, 𝒥.variance_bound_property ∧
    ∀ (l : Λ) (j : Fin n) E, proper_analytic_action_data E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  have hw : valid_partition_condition_cone_pairing_decomposition p η Λ := ⟨h, hd⟩
  have hp3 : 3 ≤ p := by omega
  refine ⟨derivation_orbit_set T hw hp3, fun l j E₁ E₂ N s hE hN => ?_, fun l j E hE => ?_⟩
  · have abs_le_one_cases : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
    obtain ⟨h1, h2, -⟩ := (T l).interpolation_cardinality_bound    j j.2 1 le_rfl N E₁ E₂ s hE (by
      have := (valid_params_probabilistic_independence_bounds.le_good_regime_parameter_bounds (h l l.2)).2.2
      push_cast; linarith [hη.2])
    have key : ∀ v,
        (derivation_orbit_set T hw hp3).epsilon_lift l j E₁ E₂ v = scaled_ker_projection ((T l).G (j + 1)) ((T l).G j) E₁ E₂ v := by
      intro v
      obtain ⟨u, -⟩ := single_update_comb_eq (p := p) hE v
      have ind : ∀ E, proper_analytic_action_data E → ∀ k ≤ n,
          weighted_sum_from_family T (fun q => if q.1 = l ∧ (q.2 : ℕ) + 1 = k then 1 else 0) E = (T l).G k E := by
        rintro E h_k_exists_3 (_ | k) hk
        · simpa [weighted_sum_from_family, (T l).G_at_zero_vanishes] using
            finset_sum_eq_zero_of_all_zero (s := Finset.univ) (u := fun _ : Λ × Fin n => (0 : W.M.F)) fun _ _ => rfl
        · rw [single_support_cone_pairing_decomposition T h_k_exists_3 hw (l, ⟨k, by omega⟩) fun q e => if_neg fun h' =>
            e (Prod.ext h'.1 (Fin.ext (by simpa using h'.2)))]
          simp
      have boolean_component_weight : proper_analytic_action_data fun ω α => ![one_point_linear_combo E₁ E₂ v, one_point_swap_combo E₁ E₂ v] α ω := by
        convert u.comp (equiv_is_measurable (finTwoArrowEquiv (ZMod (p ^ n))).symm) using 2 with ω
        ext α; fin_cases α <;> rfl
      suffices key : multiset_product_of_family T ![one_point_linear_combo E₁ E₂ v, one_point_swap_combo E₁ E₂ v]
          (fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0) = scaled_ker_projection _ _ E₁ E₂ v by
        cases v <;> exact key
      rw [pairwise_decomposition T hw boolean_component_weight (show (0 : Fin 2) ≠ 1 by decide)]
      have e2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
      simp only [scaled_ker_projection, Matrix.cons_val_zero, Matrix.cons_val_one, e2, finsum_empty_is_zero, op_zero_right,
        ← ind _ (indep_pair_iff_probabilistic_independence_bounds_3.1 u).1 (j + 1) j.2, ← ind _ (indep_pair_iff_probabilistic_independence_bounds_3.1 u).2.1 j j.2.le]
      congr 2; funext q; simp
    simp only [key]
    obtain ⟨u, -⟩ := single_update_comb_eq (p := p) hE s
    obtain ⟨hL, hL', h_reg_cond⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u
    rw [scale_one_gives_second] at h1 h2
    have extend_char_hom_integral : 0 ≤ lo η l := by unfold lo; nlinarith [(h l l.2).choice_q_H_pi_bound, (h l l.2).eta_lt_quarter]
    simp only [fibonacci_map_zmod_p] at h1 h2
    refine ⟨?_, by rw [mul_smul]; exact h2⟩
    rw [h1, norm_smul_nnreal, mul_pow, scaled_ker_projection, norm_sq_expansion, inner_indep_families_zero h_reg_cond
      (((T l).G_satisfies_property _ j.2).valid_implies_well_formed _ hL) (((T l).G_satisfies_property _ j.2).eqv.span_implies hL)
      (((T l).G_satisfies_property _ j.2.le).eqv.span_implies hL'), ((T l).inner_product_top_with_g_formula _ j.2 _ hL).2,
      ((T l).inner_product_top_with_g_formula _ j.2.le _ hL').2]
    simp [Real.coe_toNNReal _ extend_char_hom_integral]; ring
  · rw [show (derivation_orbit_set T hw hp3).comb = multiset_product_of_family T from rfl, unit_index_simplification]
    exact (single_support_cone_pairing_decomposition T hE hw (l, j) fun q e => if_neg fun h' => e h').trans (by simp)

end entropy_decomposition_determinant.probabilistic_independence_bounds
