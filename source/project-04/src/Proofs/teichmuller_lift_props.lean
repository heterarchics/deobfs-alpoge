module

public import Proofs.transvection_swap_ops
public import Proofs.modular_pair_constructions
public import Proofs.lift_measure_construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ}

theorem cast_zmod_val_lift_eq (c : ZMod p) : zmod_digit_extraction p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [zmod_digit_extraction, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem teichmuller_lift_one_modular_pair_constructions_2 : zmod_digit_extraction p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using cast_zmod_val_lift_eq (p := p) (j := j) 1
theorem coeff_additive_scaled_grid_lattice (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 (a + b) = reduce_mod_p_probabilistic_independence_bounds_2 a + reduce_mod_p_probabilistic_independence_bounds_2 b := Finsupp.ext fun l => digit_zero_additive_probabilistic_independence_bounds_2 (a l) (b l)
theorem coeff_smul_compat (c : ZMod (p ^ (j + 1))) (a : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 (c • a) = zmod_digit_extraction p 0 c • reduce_mod_p_probabilistic_independence_bounds_2 a :=
  Finsupp.ext fun l => digit_zero_multiplicative_probabilistic_independence_bounds_2 c (a l)
theorem finite_product_ghost_components (g : transfer_structure_congruence p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g a), reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g b)] := by
  obtain ⟨c, -, hc, -⟩ := surjective_ring_hom_lift (p := p) (n := j)
  have := (single_linear_independent (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, single_image]
theorem eval_coeff_nonzero (g : transfer_structure_congruence p j) (a : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g a) ≠ 0 := (finite_product_ghost_components g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem span_membership_orthogonality {g : transfer_structure_congruence p j} {a b : ℕ} {x : localization_at_prime_derivation_existence_localization p j} (h : x ∈ multiplicative_submultiplicative g {a, b}) :
    measurable_wrt (lift_to_zmod_p_pow x) (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g a)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g b))) := by
  rw [multiplicative_submultiplicative, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, vandermonde_smul_C, vandermonde_smul_C]
  exact relation_composition_right (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g a)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g b))) fun y => c * y.1 + c' * y.2

abbrev color_branch_selection (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def transition_matrix_p_j (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, color_branch_selection j (6 : ZMod p); 1, color_branch_selection j (2 : ZMod p)]
theorem difference_is_unit (h : sieve_parameter_conditions p η l) : IsUnit (color_branch_selection j (6 : ZMod p) - color_branch_selection j (2 : ZMod p)) := by
  rw [is_unit_iff_digit_zero_ne_zero]
  intro e
  have := digit_zero_additive_probabilistic_independence_bounds_2 (color_branch_selection j (6 : ZMod p) - color_branch_selection j (2 : ZMod p)) (color_branch_selection j (2 : ZMod p))
  rw [e, sub_add_cancel, cast_zmod_val_lift_eq, cast_zmod_val_lift_eq] at this
  exact four_neq_zero_mod_p h (by linear_combination this)
theorem transition_matrix_is_unit_modular_pair_constructions (h : sieve_parameter_conditions p η l) : IsUnit (transition_matrix_p_j p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, transition_matrix_p_j, Matrix.det_fin_two_of]
  simpa using (difference_is_unit h).neg

structure Base (g : transfer_structure_congruence p j) : Prop where
  base_case_implies_step : derivation_wronskian_property_transfer g 0 + color_branch_selection j (6 : ZMod p) • derivation_wronskian_property_transfer g 1 = single_finsupp_probabilistic_independence_bounds 0
  two : derivation_wronskian_property_transfer g 0 + color_branch_selection j (2 : ZMod p) • derivation_wronskian_property_transfer g 1 = single_finsupp_probabilistic_independence_bounds 1
  sp : multiplicative_submultiplicative g {0, 1} = multiplicative_submultiplicative 1 {0, 1}

theorem algebraic_independence_factorization (h : sieve_parameter_conditions p η l) : ∃ g : transfer_structure_congruence p j, Base g := by
  obtain ⟨k, hk⟩ := chain_factorization (p := p) (n := j)
    ![single_finsupp_probabilistic_independence_bounds 0 + color_branch_selection j (6 : ZMod p) • single_finsupp_probabilistic_independence_bounds 1, single_finsupp_probabilistic_independence_bounds 0 + color_branch_selection j (2 : ZMod p) • single_finsupp_probabilistic_independence_bounds 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finsupp_zmod_p p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (four_neq_zero_mod_p h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [coeff_additive_scaled_grid_lattice, coeff_smul_compat, single_image, cast_zmod_val_lift_eq, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have base_case_implies_step : derivation_wronskian_property_transfer k⁻¹ 0 + color_branch_selection j (6 : ZMod p) • derivation_wronskian_property_transfer k⁻¹ 1 = single_finsupp_probabilistic_independence_bounds 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : derivation_wronskian_property_transfer k⁻¹ 0 + color_branch_selection j (2 : ZMod p) • derivation_wronskian_property_transfer k⁻¹ 1 = single_finsupp_probabilistic_independence_bounds 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, base_case_implies_step, two, mutual_span_equality ?_ ?_⟩
  · obtain ⟨u, hu⟩ := difference_is_unit (j := j) h
    have m₁ : derivation_wronskian_property_transfer k⁻¹ 1 ∈ multiplicative_submultiplicative (1 : transfer_structure_congruence p j) {0, 1} := by
      have : derivation_wronskian_property_transfer k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (single_finsupp_probabilistic_independence_bounds 0 - single_finsupp_probabilistic_independence_bounds 1) := by
        rw [← base_case_implies_step, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (mem_finitely_supported_submodule_iff 1 (l := 0) (by simp)) (mem_finitely_supported_submodule_iff 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq base_case_implies_step ▸ sub_mem (mem_finitely_supported_submodule_iff 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show single_finsupp_probabilistic_independence_bounds 0 ∈ _ from base_case_implies_step ▸ add_mem (mem_finitely_supported_submodule_iff _ (by simp)) (Submodule.smul_mem _ _ (mem_finitely_supported_submodule_iff _ (by simp))),
      show single_finsupp_probabilistic_independence_bounds 1 ∈ _ from two ▸ add_mem (mem_finitely_supported_submodule_iff _ (by simp)) (Submodule.smul_mem _ _ (mem_finitely_supported_submodule_iff _ (by simp)))⟩

namespace Base
variable {g : transfer_structure_congruence p j} (hg : Base g)
include hg
theorem base_eval_zero_modular_base_evaluations_2 : modular_function_lifted_from_index p j 0 = fun ω => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0) ω + color_branch_selection j (6 : ZMod p) * lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1) ω := by
  rw [modular_function_lifted_from_index, ← hg.base_case_implies_step, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, vandermonde_smul_C]
theorem base_eval_one_modular_base_evaluations_2 : modular_function_lifted_from_index p j 1 = fun ω => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0) ω + color_branch_selection j (2 : ZMod p) * lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1) ω := by
  rw [modular_function_lifted_from_index, ← hg.two, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, vandermonde_smul_C]
theorem integral_step_zero_fn : linear_map_preserves_reduction (transition_matrix_p_j p j 0) ![lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0), lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)] = modular_function_lifted_from_index p j 0 := by
  rw [hg.base_eval_zero_modular_base_evaluations_2]; funext ω; simp [linear_map_preserves_reduction, transition_matrix_p_j]
theorem matrix_row_one_eq_component : linear_map_preserves_reduction (transition_matrix_p_j p j 1) ![lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0), lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)] = modular_function_lifted_from_index p j 1 := by
  rw [hg.base_eval_one_modular_base_evaluations_2]; funext ω; simp [linear_map_preserves_reduction, transition_matrix_p_j]
theorem pair_is_dependent : measurable_wrt (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1))) (pair_zmod_lift p j 0 1) := fun a b e =>
  Prod.ext (span_membership_orthogonality (g := 1) (hg.sp ▸ mem_finitely_supported_submodule_iff g (by simp)) a b e) (span_membership_orthogonality (g := 1) (hg.sp ▸ mem_finitely_supported_submodule_iff g (by simp)) a b e)
theorem dft_at_six_is_single_zero : one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 0)) (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← single_image (j := j), ← hg.base_case_implies_step, coeff_additive_scaled_grid_lattice, coeff_smul_compat, cast_zmod_val_lift_eq]; rfl
theorem dft_at_two_is_single_one : one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 0)) (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← single_image (j := j), ← hg.two, coeff_additive_scaled_grid_lattice, coeff_smul_compat, cast_zmod_val_lift_eq]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem assoc_reorder_triple {a : product_finite_type → Γ} {b : product_finite_type → Δ} {c : product_finite_type → Θ} (h : uniform_random_variable (shifted_pair (shifted_pair a b) c)) : uniform_random_variable (shifted_pair b (shifted_pair a c)) :=
  bijective_image_preserves_property h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem boxproduct_shift_lemma [W.IsDense] [AddCommGroup Γ] {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • kernel_quotient_path_construction W E) {L A : product_finite_type → Γ} {Y : product_finite_type → Δ} (h : uniform_random_variable (shifted_pair (shifted_pair L Y) A)) {y : W.M.F}
    (hN : is_nonpositive_on_special_set y) (hy : stabilizer_of_fixed_point Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • kernel_quotient_path_construction W A = (y ⊞₂ x L) ⊞₂ ϱ • kernel_quotient_path_construction W A := by
  obtain ⟨-, u, i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (assoc_reorder_triple h)
  obtain ⟨h_basis_ext_3, pi_pow_mem_A, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 u
  have spec_inclusion_localization : stabilizer_of_fixed_point (shifted_pair L A) (ϱ • kernel_quotient_path_construction W A) := ((config_range_nonempty_closed A).1.smul ϱ _ (satisfies_probabilistic_independence_bounds_2 pi_pow_mem_A.1)).mono (relation_right_projection L A)
  rw [← (isometry_and_assoc_independent i hN hy ((hx.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free u)).1).mono
      (relation_composition_right (shifted_pair L A) fun x => x.1 + x.2)) spec_inclusion_localization).2,
    ← (isometry_and_assoc_independent i hN hy ((hx.holds_operator_norm_indicator_properties h_basis_ext_3).mono (relation_left_projection L A)) spec_inclusion_localization).2, hle L A u]
end Shift

variable {D : dense_data_structure W} {G : reduction_structure_residue_map_module_structure W j}
structure step_function_structure_matrix_step_filtration_foundations (O : valuation_lift_structure D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : stabilizer_of_fixed_point (pair_zmod_lift p j 0 1) u
  lift_finsupp_single : eventually_approximation_probabilistic_independence_bounds G 1 (finsupp_sum_single {0, 1} c) u
  A_is_normal : O.A_is_normal u = c • (O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.G' (single_finsupp_probabilistic_independence_bounds 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  of_target : witt_congruence_pair (binary_split_indicator W j) u (sup_value D η l j c a (modular_function_lifted_from_index p j 0) ⊞₂ sup_value D η l j c a' (modular_function_lifted_from_index p j 1))
  shift : ∃ τ : equiv_relabeling_as_monodromy_matrix, loc_rename τ (modular_function_lifted_from_index p j 0) = (fun ω => modular_function_lifted_from_index p j 0 ω + modular_function_lifted_from_index p j 2 ω) ∧
    loc_rename τ (modular_function_lifted_from_index p j 1) = (fun ω => modular_function_lifted_from_index p j 1 ω + modular_function_lifted_from_index p j 2 ω) ∧ loc_rename τ (modular_function_lifted_from_index p j 2) = modular_function_lifted_from_index p j 2 ∧
    τ • (c • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) ⊞₂ u) = c • kernel_quotient_path_construction W (modular_function_lifted_from_index p j 2) ⊞₂ u

theorem ternary_relation_holds : uniform_random_variable (shifted_pair (pair_zmod_lift p j 0 1) (modular_function_lifted_from_index p j 2)) :=
  ((pair_relation_modular_pair_constructions zero_ne_one).shifted_pair (singleton_relation 2) (by simp [pair_index_finset, index_injective_modular_pair_constructions])).pair_AD_satisfies

variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem gprime_join_of_distinct (g : transfer_structure_congruence p j) {a b : ℕ} (hab : a ≠ b) : O.G' (derivation_wronskian_property_transfer g a) ⊞₂ O.G' (derivation_wronskian_property_transfer g b) = O.A_is_normal (mf_from_group_finset G g {a, b}) := by
  rw [mf_from_group_finset, finsum_pair hab]
  exact (map_preserves_dist_and_structure h hG O.T (membership_implies_in_set ((O.lift_one_zero_succ h hG).lift_finsupp_single h hG g a))
    (membership_implies_in_set ((O.lift_one_zero_succ h hG).lift_finsupp_single h hG g b))).2.1.symm

variable {O}
theorem to_multilinear_map {modular_pair_construction h_pair_function : ℝ → ℝ≥0} (hb : pair_function_structure p η l modular_pair_construction h_pair_function) {S : Set ℝ} (hS : MeasurableSet S) {x : reduction_structure_residue_map_module_structure W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : transfer_structure_congruence p j} (hg : Base g) :
    step_function_structure_matrix_step_filtration_foundations O (main_comparison p l) (S.indicator modular_pair_construction) (S.indicator h_pair_function) (map_fiber_function p (small_primes_finset p)
      (approximation_step_frobenius_approximation_convergence x (fun E => l.toNNReal • G.up (j + 1) E) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1))) (6 : ZMod p)) := by
  have hE := lattice_condition_holds g zero_ne_one
  have ny := equiv_smul_nonneg (O.lift_one_zero_succ h hG).Z_equiv l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), stabilizer_of_fixed_point (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)))
      (approximation_step_frobenius_approximation_convergence x (fun E => l.toNNReal • G.up (j + 1) E) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) v) := fun v =>
    (pair_map_preserves_equivalence hx.Z_equiv.eqv ny.eqv (single_row_update_preserves_independence hE v).1).mono (single_row_update_preserves_independence hE v).2.1
  refine ⟨((independent_set_nonempty_probabilistic_independence_bounds _).fib _ _ _ fun v _ => fix v).mono hg.pair_is_dependent, predicate_invariant_under_equiv_modular_pair_constructions h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := eventually_approximation_probabilistic_independence_bounds.ef h hG (small_primes_finset p) (fun v _ => (hx.lift_two_element_decomposition h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [finsupp_sum_pair_split zero_ne_one, main_comparison, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.lift_finset_card_scaling h hG, hb.to_multilinear_map _ _ _ _ (finite_product_ghost_components g zero_ne_one) S hS, hg.dft_at_six_is_single_zero, hg.dft_at_two_is_single_one,
      gprime_join_of_distinct O h hG g zero_ne_one, span_equality_implies_G_equality h hG g 1 _ _ hg.sp, ← gprime_join_of_distinct O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.lift_card_bound_and_extension h hG hE (small_primes_finset p) (p_card_eq_three h).ge (six_not_in_special_set_modular_pair_constructions_2 h)).1
    have n₂ := transformed_relation_mod_prime_power D (by linarith [h.prime_bound]) hE (transition_matrix_is_unit_modular_pair_constructions h)
      (trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := main_comparison p l) (hb.hp.admissible_indicator hS))
      (trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := main_comparison p l) (hb.hm.admissible_indicator hS))
    have e := (invariance_under_unit_matrix_transform (W := W) (independence_pair_to_vector hE) _ (transition_matrix_is_unit_modular_pair_constructions h)).1
    rw [m_f_from_family, m_f_from_family, finsum_fin_two, finsum_fin_two, hg.integral_step_zero_fn, hg.matrix_row_one_eq_component] at e
    rw [hb.bit_decode D h hS _ hE, m_f_from_family, finsum_fin_two] at n₁
    rw [hg.integral_step_zero_fn, hg.matrix_row_one_eq_component] at n₂
    simp only [transition_matrix_p_j, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, teichmuller_lift_one_modular_pair_constructions_2, cast_zmod_val_lift_eq] at n₂
    rw [binary_split_indicator, e]
    exact relation_transitive_modular_pair_constructions n₁ (relation_symmetric_modular_pair_constructions n₂)
  · obtain ⟨-, pi_pow_mem_A, iA⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (ternary_relation_holds (p := p) (j := j))
    have i := iA.mono hg.pair_is_dependent fun _ _ e => e
    have u₃ := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, pi_pow_mem_A, i⟩
    obtain ⟨prob_indep_bound, -, iX⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (u₃.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodAssoc _ _ _)) :
      uniform_random_variable (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) (modular_function_lifted_from_index p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := fiberwise_renaming prob_indep_bound iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0) (τ.1.symm ω) = lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0) ω + modular_function_lifted_from_index p j 2 ω := congrFun t₁
    have norm_via_algebra_map : ∀ ω, lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1) (τ.1.symm ω) = lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have exponential_map_definition : loc_rename τ (modular_function_lifted_from_index p j 2) = modular_function_lifted_from_index p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, exponential_map_definition, ?_⟩
    · rw [hg.base_eval_zero_modular_base_evaluations_2]; funext ω; simp only [Function.comp_apply, tX, norm_via_algebra_map]; ring
    · rw [hg.base_eval_one_modular_base_evaluations_2]; funext ω; simp only [Function.comp_apply, tX, norm_via_algebra_map]; ring
    rw [add2_comm, main_comparison, ← one_point_dense_shift pi_pow_mem_A i.symm _ _ fun v _ => fix v]
    refine (fixed_point_set_nonempty_probabilistic_independence_bounds_2 {τ}).fib _ _ _ (fun v fatou_component _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 fatou_component
    obtain ⟨h_basis_ext_3, fL, -⟩ := single_row_update_preserves_independence hE (s : OnePoint (ZMod p))
    obtain ⟨h_indep_pair, h_indep_pair_3, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_basis_ext_3
    have h_convex_comb_3 : loc_rename τ (one_point_linear_combination (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) (s : OnePoint (ZMod p))) =
        fun ω => one_point_linear_combination (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) (s : OnePoint (ZMod p)) ω + modular_function_lifted_from_index p j 2 ω := by
      funext ω; simp only [one_point_linear_combination, Function.comp_apply, tX, norm_via_algebra_map]; ring
    rw [e, Function.Embedding.coeFn_mk, approximation_step_frobenius_approximation_convergence, smul_add_2, smul_add_2, hx.Z_equiv.eqv τ _ h_indep_pair, ny.eqv τ _ h_indep_pair_3, smul_comm, group_action_on τ pi_pow_mem_A.1,
      exponential_map_definition, h_convex_comb_3, show loc_rename τ (one_point_swap_projection (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) (s : OnePoint (ZMod p))) = _ from funext norm_via_algebra_map,
      add2_comm (x _), add2_comm (x _)]
    exact boxproduct_shift_lemma hx.Z_equiv.eqv hx.le (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h_basis_ext_3, pi_pow_mem_A, i.mono fL fun _ _ e => e⟩) (ny.phi_satisfies_property _ h_indep_pair_3)
      (ny.eqv.holds_operator_norm_indicator_properties h_indep_pair_3)

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
