module

public import Proofs.gauss_sum_moment_function
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_approximation_bounds_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties
import Proofs.binomial_triangular_matrix
import Proofs.det_truncation_invariance
import Proofs.cone_inner_product_bound
import Proofs.orthogonal_lift_decomposition
import Proofs.sum_map_equivariance
import Proofs.monotone_frobenius_valuation
import Proofs.vojta_zmod_two_decomposition
import Proofs.approximation_independence
import Proofs.independent_rename_partition
import Proofs.convex_set_binary_op
import Proofs.lattice_eval_orthogonal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation.scalar_mul_cone_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.truncation_cone_approximation

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem property_of_scalar_mul_cone_evaluation (hf : bounded_support_function p n ϖ f) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (of_submodule f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold of_submodule
    exact Measurable.ite (measurableSet_lt measurable_const hf.measurable) measurable_const measurable_const
  · unfold of_submodule
    split_ifs <;> simp
  · unfold of_submodule
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hf.le μ
    simp only [of_submodule, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem scalar_mul_preserves_bound {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem scalar_mul_component_formula {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • scaled_indicator_tuple c f) i = (t * (c i : ℝ≥0)) • of_submodule f := by
  funext j μ
  simp [scaled_indicator_tuple, nsmul_eq_mul, mul_assoc]

private theorem scalar_mul_preserves_scalar_mul_cone_evaluation_3 (hf : bounded_support_function p n ϖ f) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    all_satisfy_predicate n (t • scaled_indicator_tuple c f) := fun i => by
  rw [scalar_mul_component_formula]
  exact scalar_mul_preserves_bound (property_of_scalar_mul_cone_evaluation hf) _

private theorem scalar_mul_component_bound {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • scaled_indicator_tuple c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [scalar_mul_component_formula]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold of_submodule
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private theorem transform2_smul (t : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    additive_combinatorics_sieve.Cone.top_val p n (t • a) = t * additive_combinatorics_sieve.Cone.top_val p n a := by
  unfold additive_combinatorics_sieve.Cone.top_val
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold integral_single additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ open_interval_one_to_p p <;> simp [h]

private theorem weighted_sum_coeval {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    cone_self_pairing_sum p n (t • scaled_indicator_tuple c f) = t * (∑ i, (c i : ℝ)) * additive_combinatorics_sieve.Cone.top_val p n (of_submodule f) := by
  unfold cone_self_pairing_sum
  simp only [scalar_mul_component_formula, transform2_smul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem sum_complement_fin_identity (q : ℕ) : (∑ i : Fin (q + 1), ((q - (i : ℕ) : ℕ) : ℝ)) * 2 = q * (q + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((q - i : ℕ) : ℝ)) (q + 1)]
  have h₁ : ∑ i ∈ Finset.range (q + 1), (q - i : ℕ) = ∑ i ∈ Finset.range (q + 1), i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  have h₂ := Finset.sum_range_id_mul_two (q + 1)
  rw [Nat.add_sub_cancel] at h₂
  rw [← Nat.cast_sum, h₁]
  exact_mod_cast (h₂.trans (Nat.mul_comm _ _))

private def mulVec_equiv {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := binomial_power_matrix s x
  invFun x := binomial_power_matrix (-s) x
  left_inv x := by simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, neg_add_cancel, at_zero_is_one, Matrix.one_mulVec]
  right_inv x := by simp only [binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, add_neg_cancel, at_zero_is_one, Matrix.one_mulVec]

private theorem cone_eval_sum_independent {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A α)) {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n A E) (kernel_quotient_path_construction W E) = ∑ α, additive_combinatorics_sieve.Cone.top_val p n (A α) := by
  classical
  have fiberwise_indep : ∀ α, uniform_random_variable fun ω => E ω α := fun α => ((indep_pi_iff (E := fun α ω => E ω α)).1 hE).1 α
  have hypothesis_name_2 : ∀ α, measurable_wrt (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have top_val_eq : ∀ α, inner_product_form (kernel_quotient_path_construction W E) (additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α) = additive_combinatorics_sieve.Cone.top_val p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := additive_combinatorics_sieve.Cone.cone_independent_decomposition hE (fiberwise_indep α) (hypothesis_name_2 α)
    rw [W_eq_of_mutual_equiv h₂ h₁]
    exact additive_combinatorics_sieve.Cone.cone_inner_product_with_W_indep S (hA α) (fiberwise_indep α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, stabilizer_of_coloring E (additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α) :=
    fun α _ => ((additive_combinatorics_sieve.Cone.cone_construction_is_cone S (hA α)).eqv.span_implies (fiberwise_indep α)).mono (hypothesis_name_2 α)
  have h := (additive_combinatorics_sieve.Cone.cone_fold_sum_decomposition hE (fun α => additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α) _ hfix).2
  rw [inner_symm_normed_cone_structure]
  show inner_product_form _ (span_of_finset_pairwise Finset.univ fun α => additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α) = _
  rw [span_of_finset_pairwise, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => top_val_eq α

private theorem eval_satisfies_independence {q : ℕ} {a : mono_data q} (ha : all_satisfy_predicate n a) {Z : product_finite_type → Fin (q + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (u : option_int_type) : stabilizer_of_coloring Z (cone_family_by_option_int S n a Z u) := by
  cases u with
  | none => exact additive_combinatorics_sieve.Cone.transform_output_property S (fun i => ha _) one_point_weighted_sum_probabilistic_independence_bounds
  | some w =>
    exact (additive_combinatorics_sieve.Cone.transform_output_property S ha (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _)).mono fun ω ω' h => by simp only [h]

private theorem eval_weighted_sum_identity {q : ℕ} {a : mono_data q} (ha : all_satisfy_predicate n a) {Z : product_finite_type → Fin (q + 1) → ZMod (p ^ n)}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (u : option_int_type) : inner_product_form (cone_family_by_option_int S n a Z u) (kernel_quotient_path_construction W Z) = cone_self_pairing_sum p n a := by
  cases u with
  | none =>
    show inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n (a ∘ Fin.rev) Z) (kernel_quotient_path_construction W Z) = _
    rw [cone_eval_sum_independent S (A := a ∘ Fin.rev) (fun i => ha _) one_point_weighted_sum_probabilistic_independence_bounds, cone_self_pairing_sum]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  | some w =>
    show inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n a fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (Z ω)) (kernel_quotient_path_construction W Z) = _
    have hF : kernel_quotient_path_construction W Z = kernel_quotient_path_construction W fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (Z ω) :=
      W_eq_of_mutual_equiv (fun ω ω' h => (mulVec_equiv (q := q) (w : ZMod (p ^ n))).injective h) fun ω ω' h => by simp only [h]
    rw [hF, cone_eval_sum_independent S ha (finsupp_weight_graded_submodule.elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _), cone_self_pairing_sum]

private theorem onepoint_sum_eval_decompose {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) (hz : ∀ v ∈ N, stabilizer_of_coloring Z (z v)) (s : OnePoint (ZMod p)) :
    inner_product_form (fibonacci_map_zmod_p p N z s) (kernel_quotient_path_construction W Z) = ∑ v ∈ N, inner_product_form (z v) (kernel_quotient_path_construction W Z) := by
  obtain ⟨B, hB⟩ := convex_finset_sum_and_digit_independence.exists_basis_x one_point_weighted_sum_probabilistic_independence_bounds
  have base_result_concludes_main_package : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction W Z) (B.tag_negate W) := by
    rw [← hB.top]
    exact partition_block.top_relation B
  have h_weyl_norm : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction W Z) (B.tag_negate W) (z v) := fun v boolean_component_weight => by
    rw [← hB.top]
    exact partition_block.predicate_implies_measure_equality ((hz v boolean_component_weight).on (le_of_eq hB.symm))
  have embed_extended_into_augmented : ∀ v ∈ N, valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W Z) (B.tag_negate W) (z v) := fun v boolean_component_weight =>
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition base_result_concludes_main_package).1 (h_weyl_norm v boolean_component_weight)
  have last_component_7 : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W Z) (B.tag_negate W) (fibonacci_map_zmod_p p N z s) := sc_teichmuller_lift.relation_at N s base_result_concludes_main_package embed_extended_into_augmented
  have e₀ := (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization base_result_concludes_main_package _).1 ((step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition base_result_concludes_main_package).2 last_component_7)
  have e₁ : ∀ v ∈ N, inner_product_form (z v) (kernel_quotient_path_construction W Z) + inner_product_form (z v) (B.tag_negate W) = 0 := fun v boolean_component_weight =>
    (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_partition_characterization base_result_concludes_main_package _).1 (h_weyl_norm v boolean_component_weight)
  have h₁ := sc_teichmuller_lift.weighted_sum_le_avg N (z := z) s (kernel_quotient_path_construction W Z)
  have h₂ := sc_teichmuller_lift.weighted_sum_le_avg N (z := z) s (B.tag_negate W)
  have hs : ∑ v ∈ N, inner_product_form (z v) (B.tag_negate W) = -∑ v ∈ N, inner_product_form (z v) (kernel_quotient_path_construction W Z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v boolean_component_weight => by linarith [e₁ v boolean_component_weight]
  linarith

private theorem onepoint_sum_shift_independent {Γ Δ : Type} [Fintype Δ] {T : product_finite_type → Δ} (hT : uniform_random_variable T) {X : product_finite_type → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, stabilizer_of_coloring X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => y v ⊞₂ a v • kernel_quotient_path_construction W T) s = fibonacci_map_zmod_p p N y s ⊞₂ (∑ v ∈ N, a v) • kernel_quotient_path_construction W T := by
  obtain ⟨B, hB, hoff⟩ := uniform_random_variable.indep_implies_exists_basis hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.tag_negate W) (y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) := by
    intro v boolean_component_weight
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective w]
    exact partition_block.separation_under_open_subset ((hy w hw).sqrt_2 hoff)
  have h := sum_add_smul_eq p (N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p)) (fun v => y (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) (partition_block.top_relation B) hk
    (fun v => a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v))
  have hsum : ∑ v ∈ N.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p), a (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).injective w]
  rw [hsum] at h
  exact h

private theorem eval_addition_invariance {q : ℕ} {a : mono_data q} (ha : all_satisfy_predicate n a) {ϱ : ℝ≥0} (h_kernel_cond : ∀ i, ∀ μ ∈ open_interval_one_to_p p, a i 0 μ ≤ ϱ)
    {E E' : product_finite_type → Fin (q + 1) → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E E')) (u : option_int_type) :
    cone_family_by_option_int S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • kernel_quotient_path_construction W E' = cone_family_by_option_int S n a E u ⊞₂ ϱ • kernel_quotient_path_construction W E' := by
  cases u with
  | none => exact additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S (fun i => ha _) (fun i μ hμ => h_kernel_cond _ μ hμ) E E' hE
  | some w =>
    have hU : uniform_random_variable (shifted_pair (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω)) fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E' ω)) :=
      convex_finset_sum_and_digit_independence.approximation_mapsto_under_morphisms hE (equiv_is_valid (mulVec_equiv (q := q) (w : ZMod (p ^ n))))
        (equiv_is_valid (mulVec_equiv (q := q) (w : ZMod (p ^ n))))
    have hL := additive_combinatorics_sieve.Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S ha h_kernel_cond _ _ hU
    have hF : kernel_quotient_path_construction W (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E' ω)) = kernel_quotient_path_construction W E' :=
      W_eq_of_mutual_equiv (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (mulVec_equiv (q := q) (w : ZMod (p ^ n))).injective h
    have bound_add_diophantine_approximation_bounds_7 : (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω) + binomial_power_matrix (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • kernel_quotient_path_construction W E' =
      additive_combinatorics_sieve.Cone.cone_module_from_family S n a (fun ω => binomial_power_matrix (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • kernel_quotient_path_construction W E'
    rw [bound_add_diophantine_approximation_bounds_7, ← hF]
    exact hL

private theorem eval_scalar_commute {q : ℕ} {a : mono_data q} (ha : all_satisfy_predicate n a) (g : equiv_relabeling_as_monodromy_matrix) {E : product_finite_type → Fin (q + 1) → ZMod (p ^ n)}
    (hE : uniform_random_variable E) (u : option_int_type) : g • cone_family_by_option_int S n a E u = cone_family_by_option_int S n a (loc_action g E) u := by
  cases u with
  | none => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S (fun i => ha _)).eqv g E hE
  | some w => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).eqv g _ (finsupp_weight_graded_submodule.elementary_map_preserves_property hE _)

private theorem onepoint_elements_distinct : option_int_type.mk_word p (some (-1)) ≠ option_int_type.mk_word p (some (-2)) ∧
    option_int_type.mk_word p (some (-1)) ≠ option_int_type.mk_word p none ∧ option_int_type.mk_word p (some (-2)) ≠ option_int_type.mk_word p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem onepoint_sum_expansion {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ three_point_finset p, φ v = φ (option_int_type.mk_word p (some (-1))) + φ (option_int_type.mk_word p (some (-2))) + φ (option_int_type.mk_word p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := onepoint_elements_distinct (p := p)
  unfold three_point_finset
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem three_param_eval_decompose {q : ℕ} (t₁ t₂ t₃ : mono_data q) (Z : product_finite_type → Fin (q + 1) → ZMod (p ^ n)) :
    three_branch_moment_function S n t₁ t₂ t₃ Z (option_int_type.mk_word p (some (-1))) = cone_family_by_option_int S n t₁ Z (some (-1)) ∧
    three_branch_moment_function S n t₁ t₂ t₃ Z (option_int_type.mk_word p (some (-2))) = cone_family_by_option_int S n t₂ Z (some (-2)) ∧
    three_branch_moment_function S n t₁ t₂ t₃ Z (option_int_type.mk_word p none) = cone_family_by_option_int S n t₃ Z none := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := onepoint_elements_distinct (p := p)
  refine ⟨?_, ?_, ?_⟩ <;> unfold three_branch_moment_function
  · simp [h₁₂, h₁₃]
  · simp [h₂₃]
  · simp

private theorem three_param_eval_independence {q : ℕ} {t₁ t₂ t₃ : mono_data q} (h₁ : all_satisfy_predicate n t₁) (h₂ : all_satisfy_predicate n t₂) (h₃ : all_satisfy_predicate n t₃)
    {Z : product_finite_type → Fin (q + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (v : OnePoint (ZMod p)) :
    stabilizer_of_coloring Z (three_branch_moment_function S n t₁ t₂ t₃ Z v) := by
  unfold three_branch_moment_function
  split_ifs
  · exact eval_satisfies_independence S h₃ one_point_weighted_sum_probabilistic_independence_bounds _
  · exact eval_satisfies_independence S h₂ one_point_weighted_sum_probabilistic_independence_bounds _
  · exact eval_satisfies_independence S h₁ one_point_weighted_sum_probabilistic_independence_bounds _

theorem cone_volume_exact_formula (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : bounded_support_function p n ϖ f)
    {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    inner_product_form (weighted_average_moment_function S n ϖ r 0 f Z) (kernel_quotient_path_construction W Z) = 5 * r * (r + 1) * additive_combinatorics_sieve.Cone.top_val p n (of_submodule f) := by
  have hT₁ := scalar_mul_preserves_scalar_mul_cone_evaluation_3 hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := scalar_mul_preserves_scalar_mul_cone_evaluation_3 hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  unfold weighted_average_moment_function
  rw [inner_smul_left_nnreal, onepoint_sum_eval_decompose one_point_weighted_sum_probabilistic_independence_bounds _ _ (fun v _ => three_param_eval_independence S hT₁ hT₁ hT₃ one_point_weighted_sum_probabilistic_independence_bounds v), onepoint_sum_expansion]
  obtain ⟨e₁, e₂, e₃⟩ := three_param_eval_decompose S (ϖ • scaled_indicator_tuple (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • scaled_indicator_tuple (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • scaled_indicator_tuple (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) Z
  rw [e₁, e₂, e₃, eval_weighted_sum_identity S hT₁ one_point_weighted_sum_probabilistic_independence_bounds, eval_weighted_sum_identity S hT₁ one_point_weighted_sum_probabilistic_independence_bounds, eval_weighted_sum_identity S hT₃ one_point_weighted_sum_probabilistic_independence_bounds, weighted_sum_coeval, weighted_sum_coeval]
  have hs := sum_complement_fin_identity r
  have hinv : (ϖ : ℝ)⁻¹ * (ϖ : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hϖ.ne')
  simp only [NNReal.coe_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    ← Finset.mul_sum]
  linear_combination (5 * additive_combinatorics_sieve.Cone.top_val p n (of_submodule f)) * hs +
    (10 * (∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ)) * additive_combinatorics_sieve.Cone.top_val p n (of_submodule f)) * hinv

theorem equivariance_of_truncation (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : bounded_support_function p n ϖ f) :
    Eqv (weighted_average_moment_function S n ϖ m k f) := by
  intro g E hE
  have hT₁ := scalar_mul_preserves_scalar_mul_cone_evaluation_3 hf (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := scalar_mul_preserves_scalar_mul_cone_evaluation_3 hf (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold weighted_average_moment_function
  rw [smul_comm g ϖ⁻¹, sum_map_equivariance]
  refine congrArg (fun z => ϖ⁻¹ • fibonacci_map_zmod_p p (three_point_finset p) z (option_int_type.mk_word p (some 0))) (funext fun v => ?_)
  unfold three_branch_moment_function
  split_ifs
  · exact eval_scalar_commute S hT₃ g hE _
  · exact eval_scalar_commute S hT₁ g hE _
  · exact eval_scalar_commute S hT₁ g hE _

theorem bounded_by_scaled_cone (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : bounded_support_function p n ϖ f) :
    approx_pair_shift_probabilistic_independence_bounds_2 0 (weighted_average_moment_function S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W Z := by
  classical
  intro E E' hE
  have hT₁ := scalar_mul_preserves_scalar_mul_cone_evaluation_3 hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := scalar_mul_preserves_scalar_mul_cone_evaluation_3 hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ open_interval_one_to_p p, (ϖ • scaled_indicator_tuple (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((3 * r : ℕ) : ℝ≥0) := fun i μ _ => scalar_mul_component_bound _ _ (fun i => by omega) ϖ i μ
  have hd3 : ∀ i, ∀ μ ∈ open_interval_one_to_p p, (ϖ • scaled_indicator_tuple (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => scalar_mul_component_bound _ _ (fun i => by omega) ϖ i μ
  have hS : uniform_random_variable (shifted_pair (fun ω => E ω + E' ω) E') := convex_finset_sum_and_digit_independence.pairwise_indep_sum hE
  have hT : uniform_random_variable E' := independent_family_measure.pair_independent_snd hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (sc_butterfly_convolution.joint_valid_implies_independent hS).symm
  have hi₀ : Indep E' E := (sc_butterfly_convolution.joint_valid_implies_independent hE).symm
  have hu₁ : uniform_random_variable fun ω => E ω + E' ω := independent_family_measure.indep_fst hS
  have h_u0_le_u : uniform_random_variable E := independent_family_measure.indep_fst hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := onepoint_elements_distinct (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = option_int_type.mk_word p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((3 * r : ℕ) : ℝ≥0)
  let L := three_branch_moment_function S n (ϖ • scaled_indicator_tuple (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • scaled_indicator_tuple (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • scaled_indicator_tuple (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f)
  have almost_every : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • kernel_quotient_path_construction W E' = L E v ⊞₂ c v • kernel_quotient_path_construction W E' := by
    intro v
    dsimp only [L, c]
    unfold three_branch_moment_function
    split_ifs
    · exact eval_addition_invariance S hT₃ hd3 hE _
    · exact eval_addition_invariance S hT₁ hb₁ hE _
    · exact eval_addition_invariance S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ three_point_finset p, c v = ϖ * ((10 * r : ℕ) : ℝ≥0) := by
    rw [onepoint_sum_expansion]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := onepoint_sum_shift_independent hT hi₁ (three_point_finset p) (L fun ω => E ω + E' ω)
    (fun v _ => three_param_eval_independence S hT₁ hT₁ hT₃ hu₁ v) c (option_int_type.mk_word p (some 0))
  have k₀ := onepoint_sum_shift_independent hT hi₀ (three_point_finset p) (L E) (fun v _ => three_param_eval_independence S hT₁ hT₁ hT₃ h_u0_le_u v) c
    (option_int_type.mk_word p (some 0))
  rw [hsum] at k₁ k₀
  have key : fibonacci_map_zmod_p p (three_point_finset p) (L fun ω => E ω + E' ω) (option_int_type.mk_word p (some 0)) ⊞₂
      (ϖ * ((10 * r : ℕ) : ℝ≥0)) • kernel_quotient_path_construction W E' =
      fibonacci_map_zmod_p p (three_point_finset p) (L E) (option_int_type.mk_word p (some 0)) ⊞₂ (ϖ * ((10 * r : ℕ) : ℝ≥0)) • kernel_quotient_path_construction W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => fibonacci_map_zmod_p p (three_point_finset p) z (option_int_type.mk_word p (some 0))) (funext almost_every)
  have hF : ((10 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W E' = ϖ⁻¹ • ((ϖ * ((10 * r : ℕ) : ℝ≥0)) • kernel_quotient_path_construction W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • fibonacci_map_zmod_p p (three_point_finset p) (L fun ω => E ω + E' ω) (option_int_type.mk_word p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W E') (ϖ⁻¹ • fibonacci_map_zmod_p p (three_point_finset p) (L E) (option_int_type.mk_word p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W E') ≤ 0
  rw [hF, ← smul_dist_add, ← smul_dist_add, key, dist_self]

end spectral_character_approximation.truncation_cone_approximation.scalar_mul_cone_evaluation
