module

public import Proofs.operator_distance_modular

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ} {D : dense_data_structure W} {G : modular_function_space W j}

section admissible_data_probabilistic_independence_bounds
variable {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {B : admissible_data_probabilistic_independence_bounds p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : finsupp_zmod_p p}
theorem finsupp_lapply_property (i : ℕ) : is_nonzero_vanishing_eventually p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
theorem filter_add_commute_single (hγ : measurable_bdd_above_condition p γ) (hy : B.is_invariant y) {i : ℕ} (hd : d i ≠ 0) :
    normed_smul_metric_space.sieve_parameter_conditions (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  filter_map_of_rel_and_mem (B.H_dominates_image hγ (finsupp_lapply_property i) hd) ((hy.invariant_extends_to_all_levels hγ).2.2 d _ (finsupp_lapply_property i) hd)
theorem filter_add_commute_two (hγ : measurable_bdd_above_condition p γ) (hy : B.is_invariant y) (hy' : B.is_invariant y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [add2_comm _ y', add2_comm y y', normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (B.H_dominates_image hγ (finsupp_lapply_property i) hi) (filter_add_commute_single hγ hy' hi)
    (filter_add_commute_single hγ hy hi)]
theorem filter_add_commute_independent (hγ : measurable_bdd_above_condition p γ) (hy : B.is_invariant y) (hy' : B.is_invariant y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have ne : d' ≠ 0 := ind.ne_zero 1
  have H_dominates_image := B.H_dominates_image hγ (finsupp_lapply_property i) hd
  have par : normed_smul_metric_space.sieve_parameter_conditions (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [normed_smul_metric_space.sieve_parameter_conditions, dist_symm_normed_cone_structure, B.pairing_f_f_orthogonal hγ hγ ind, B.pairing_f_h_zero_when_phi_vanishes hγ hγ (finsupp_lapply_property i) ne hd', add_zero]
  rw [add2_comm, ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc H_dominates_image (normed_smul_metric_space.sieve_parameter_conditions.box H_dominates_image (filter_add_commute_single hγ hy' hd) par) (filter_add_commute_single hγ hy hd),
    filter_add_commute_two hγ hy' hy ne, add2_comm y' y, add2_comm (B.F γ d),
    normed_smul_metric_space.sieve_parameter_conditions.shift_assoc H_dominates_image (filter_add_commute_single hγ (B.invariant_set_is_open.cone.box _ hy _ hy') hd) par]
end admissible_data_probabilistic_independence_bounds

omit [Fact p.Prime] in
theorem renaming_preserves_relation_modular_pair_constructions {γ : equiv_relabeling_as_monodromy_matrix} {I J : Finset pair_index_type_entropy_decomposition_determinant} (hγ : Renaming γ.1 I) (hd : Disjoint J I) {a b : product_finite_type}
    (h : sqrt_2 J a b) : sqrt_2 J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn : n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {u Φ : W.M.F}
omit h hG in
theorem structure_good_function.phi_satisfies_property (hΦ : structure_good_function O u Φ) : is_nonpositive_on_special_set Φ := by
  obtain ⟨Ξ, h_dense_subspace, R⟩ := dense_subspace_existence W j 2
  have p₁ := trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := upper_endpoint_nnreal η l) (indicator_identity (p := p) η l)
  have p₂ := trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := upper_endpoint_nnreal η l) (measurable_bdd_above_condition.const (p := p) 0)
  have g₀ := pair_relation_modular_pair_constructions (p := p) (j := j) zero_ne_one
  have of_target : witt_congruence_pair Ξ Φ (W_M_F_construction_good_function_structure D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.atom_in_empty_support (pair_map_preserves_equivalence (weighted_measure_well_defined p₁).eqv (weighted_measure_well_defined p₂).eqv g₀.pair_AD_satisfies))).trans hΦ.of_target
  simpa using of_target.phi_satisfies_property R.H_dominates_image ((filter_rel_image_nonempty R.H_dominates_image).box _ (R.shifted_vector_is_feasible D p₁ two_pos) _ (R.shifted_vector_is_feasible D p₂ one_lt_two))
    (pair_map_preserves_independence (weighted_measure_well_defined p₁) (weighted_measure_well_defined p₂) g₀.pair_AD_satisfies) R.inv 0

include h hG
theorem g_prime_commutes_with_g_action (g : transfer_structure_congruence p j) {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) : O.T.b.to_module_map g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.action_commutes_with_limit, module_action_eq_smul, (G_up_j_plus_1_property h hG).eqv _ _ (nonzero_a_gives_independent ha), module_equiv_commutes]
theorem structure_good_function.move (hΦ : structure_good_function O u Φ) (g : transfer_structure_congruence p j) : valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g • Φ ∈ closure_of_finsupp_set G g {0, 1} (upper_endpoint_nnreal η l) ∧
    O.full_step_window_sub (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g • Φ) = operator_T_N_F_good_function_structure O (step_update g 0) (step_update g 1) ∧ (pair_construction_modular_pair_constructions g 0 1).is_pull_family (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding g • Φ) := by
  refine ⟨by simpa using closure_of_finsupp_set.move h hG hΦ.curry_pair g, ?_, by simpa [partition_block.is_pull_family, pair_construction_modular_pair_constructions] using hΦ.on⟩
  rw [valuation_lift_structure.full_step_window_sub, ← module_action_eq_smul, ← O.T.action_commutes_with_limit, ← valuation_lift_structure.full_step_window_sub, hΦ.full_step_window_sub, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, ← g_prime_commutes_with_g_action h hG g (nonzero_on_basis 0),
    ← g_prime_commutes_with_g_action h hG g (nonzero_on_basis 1), ← O.action_step_commute h hG (indicator_identity η l) g (nonzero_on_basis 0)]
  simp only [group_action_on_matroid.to_module_map, finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation]

theorem up_maps_into_set (O : valuation_lift_structure D η l G) (g : transfer_structure_congruence p j) (a : ℕ) : G.up (j + 1) (lift_to_zmod_p_pow (step_update g a)) ∈ closure_approximable_set G g :=
  membership_implies_in_set ((O.lift_one_zero_succ h hG).lift_finsupp_single h hG g a)
theorem binary_operation_decomposition_modular_pair_constructions (g : transfer_structure_congruence p j) (a b c d : ℕ) : (O.G' (step_update g a) ⊞₂ O.G' (step_update g b)) ⊞₂ (O.G' (step_update g c) ⊞₂ O.G' (step_update g d)) =
    O.full_step_window_sub ((G.up (j + 1) (lift_to_zmod_p_pow (step_update g a)) ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (step_update g b))) ⊞₂
      (G.up (j + 1) (lift_to_zmod_p_pow (step_update g c)) ⊞₂ G.up (j + 1) (lift_to_zmod_p_pow (step_update g d)))) := by
  have mem := up_maps_into_set h hG O g
  have cone := (range_is_closed_set h hG g).1
  rw [valuation_lift_structure.full_step_window_sub, (map_preserves_dist_and_structure h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (map_preserves_dist_and_structure h hG O.T (mem a) (mem b)).2.1, (map_preserves_dist_and_structure h hG O.T (mem c) (mem d)).2.1]

theorem addition_formula_shift (i : ℕ) :
    operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3)) ⊞₂ operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds (2 * i + 3)) =
      operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds 0) (single_finsupp_probabilistic_independence_bounds 1) ⊞₂ operator_T_N_F_good_function_structure O (single_finsupp_probabilistic_independence_bounds (2 * i + 2)) (single_finsupp_probabilistic_independence_bounds (2 * i + 3)) := by
  have hψ := indicator_identity (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := transvection_zero_one_action (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have eval_with_bound : ∀ {a b : finsupp_zmod_p_pow p j}, reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0 → reduce_mod_p_probabilistic_independence_bounds_2 b ≠ 0 → O.Z.is_invariant (upper_endpoint_nnreal η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.invariant_set_is_open.cone.smul _ _ (Z_of_G_prime_sum O h hG ha hb)
  have ind := finite_product_ghost_components (transvection_zero_one p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have iterated_covering_nonvanishing : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j), reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds (2 * i + 2) : finsupp_zmod_p_pow p j)] :=
    finite_product_ghost_components 1 (by omega)
  have V := binary_operation_decomposition_modular_pair_constructions (O := O) h hG (transvection_zero_one p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := binary_operation_decomposition_modular_pair_constructions (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.G_up_n_properties h j.le_succ).2.1
  have e := pair_map_monotone (G_up_j_plus_1_property h hG) (G_up_j_plus_1_property h hG) (G_up_j_plus_1_property h hG).eqv (G_up_j_plus_1_property h hG).eqv flat flat _ _
    ((pair_relation_modular_pair_constructions zero_ne_one).prod_mk_2 (pair_relation_modular_pair_constructions (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (disjoint_pair_finsets (by omega))).pair_AD_satisfies
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, eval_poly_add_gl2_transform_polynomials] at V
  rw [operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, operator_T_N_F_good_function_structure, filter_add_commute_independent hψ (eval_with_bound (b₀ ▸ eval_coeff_nonzero _ 0) (b₁ ▸ eval_coeff_nonzero _ 1))
      (eval_with_bound (nonzero_on_basis _) (nonzero_on_basis _)) ind (i := 0) (by simp [coeff_additive_scaled_grid_lattice, single_image]) (by simp [single_image]),
    filter_add_commute_independent hψ (eval_with_bound (nonzero_on_basis _) (nonzero_on_basis _)) (eval_with_bound (nonzero_on_basis _) (nonzero_on_basis _)) iterated_covering_nonvanishing (i := 0)
      (by simp [single_image]) (by simp [single_image]), coeff_additive_scaled_grid_lattice, O.Z.f_add_d_shifts_under_independent_pair hψ iterated_covering_nonvanishing, ← smul_sup_x, ← smul_sup_x, V]
  exact congrArg₂ (fun x y => upper_endpoint_nnreal η l • x ⊞₂ y) ((congrArg O.full_step_window_sub e).trans V'.symm) rfl

theorem structure_good_function.flat (hΦ : structure_good_function O u Φ) (i : ℕ) : valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (transvection_even_odd p j i * double_swap_composite p j i) • Φ ⊞₂ valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (double_swap_composite p j i) • Φ =
    Φ ⊞₂ valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (double_swap_composite p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := transvection_even_odd_action (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := transvection_zero_one_action (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := double_swap_action (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : step_update (transvection_even_odd p j i * double_swap_composite p j i) 0 = single_finsupp_probabilistic_independence_bounds 0 + single_finsupp_probabilistic_independence_bounds (2 * i + 2) := by rw [operator_mul_apply, c₀, ← a₀]
  have e₁ : step_update (transvection_even_odd p j i * double_swap_composite p j i) 1 = single_finsupp_probabilistic_independence_bounds 1 + single_finsupp_probabilistic_independence_bounds (2 * i + 3) := by rw [operator_mul_apply, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (transvection_even_odd p j i * double_swap_composite p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (double_swap_composite p j i)
  have disjoint_spans_preserved : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := closure_of_finsupp_set.span_scaled_image h hG (span_pair_equality (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := closure_of_finsupp_set.span_scaled_image h hG (span_pair_equality (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have h_closure_6 := closure_of_finsupp_set.span_scaled_image h hG (span_pair_equality (g' := 1) c₀ c₁) m₂
  have sp : multiplicative_submultiplicative (transvection_zero_one p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = multiplicative_submultiplicative 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => smul_mem_scaled_span (1 : transfer_structure_congruence p j) hl
    have frobenius_ring_hom := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => smul_mem_scaled_span (transvection_zero_one p j i) hl
    refine mutual_span_equality ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one frobenius_ring_hom ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at frobenius_ring_hom
      exact ⟨⟨(Submodule.add_mem_iff_left _ frobenius_ring_hom.2.1).1 frobenius_ring_hom.1.1,
        (Submodule.add_mem_iff_left _ frobenius_ring_hom.2.2).1 frobenius_ring_hom.1.2⟩, frobenius_ring_hom.2⟩
  rw [← dist_eq_zero, ← (map_preserves_dist_and_structure h hG O.T (closure_of_finsupp_set.closure_subset_range (closure_of_finsupp_set.span_scaled_image h hG sp (closure_of_finsupp_set.box h hG disjoint_spans_preserved m₃ m₄)))
      (closure_of_finsupp_set.closure_subset_range (closure_of_finsupp_set.box h hG disjoint_spans_preserved hΦ.curry_pair h_closure_6))).1, (map_preserves_dist_and_structure h hG O.T (closure_of_finsupp_set.closure_subset_range m₃) (closure_of_finsupp_set.closure_subset_range m₄)).2.1,
    (map_preserves_dist_and_structure h hG O.T (closure_of_finsupp_set.closure_subset_range hΦ.curry_pair) (closure_of_finsupp_set.closure_subset_range h_closure_6)).2.1, dist_eq_zero]
  change O.full_step_window_sub _ ⊞₂ O.full_step_window_sub _ = O.full_step_window_sub _ ⊞₂ O.full_step_window_sub _
  rw [g₁, g₂, hΦ.full_step_window_sub, e₀, e₁, c₀, c₁, addition_formula_shift h hG]

theorem structure_good_function.holds_operator_norm_indicator_properties (hΦ : structure_good_function O u Φ) : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, tail_span⟩ := exists_new_index_pair (p := p) (j := j) I
  replace tail_span := tail_span i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := transvection_even_odd_action (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := double_swap_action (p := p) (j := j) i
  have capped_dyadic_ratio := pair_relation_modular_pair_constructions (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : product_finite_type → Γ}, loc_rename γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.renaming_fixes_disjoint hI tail_span.symm capped_dyadic_ratio.floor_difference)
  have block_to_move_alt := swap_preserves_span (g := double_swap_composite p j i) (by omega) c₂ c₃ c₄
  have cov' := swap_preserves_span (g := transvection_even_odd p j i * double_swap_composite p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [operator_mul_apply, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [operator_mul_apply, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [operator_mul_apply, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := pair_is_relation (double_swap_composite p j i) zero_ne_one
  have is' := pair_is_relation (transvection_even_odd p j i * double_swap_composite p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [operator_mul_apply, operator_mul_apply, c₀, c₁, ← step_update, ← step_update, a₀, a₁, lift_to_zmod_p_pow, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, eval_poly_add_gl2_transform_polynomials] at is'
  have on : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (pair_index_finset p j (2 * i + 2) (2 * i + 3)) (valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (double_swap_composite p j i) • Φ) :=
    membership_iff_independent.1 ((partition_block.fixes_congr_of_eq_data (is.symm.trans capped_dyadic_ratio.is) block_to_move_alt _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (transvection_even_odd p j i * double_swap_composite p j i) • Φ = valuation_subring_ring_hom_quadratic_adjoin_valuation _ even_embedding (transvection_even_odd p j i * double_swap_composite p j i) • Φ :=
    group_action_fixpoint (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ renaming_preserves_relation_modular_pair_constructions hI tail_span (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_add_2] at e
  rw [fixed, on γ I hI tail_span, hΦ.flat h hG i] at e
  have off := hΦ.on.sqrt_2 (W := W) (disjoint_pair_finsets (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (isometry_and_assoc_shift (hΦ.phi_satisfies_property.g _) (membership_iff_independent.2 on) (second_component_iff_independent.2 (off.g hI tail_span)) (second_component_iff_independent.2 off)).1,
    add2_comm, ← e, add2_comm, dist_self]

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
