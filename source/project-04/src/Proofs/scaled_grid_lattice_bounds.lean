module

public import Proofs.filtration_height_invariance
public import Proofs.zmod_coeff_map
import Proofs.module_support_reindex

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}
variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

namespace scaled_grid_lattice
omit [W.IsDense] in
theorem sum_le_total {M : finite_strict_complete_distance.{0} (alg_closure p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, inner_product_form (z v) u ≤ inner_product_form (map_fiber_function p C z s) u := by
  refine le_trans (le_of_eq ?_) (sum_eval_le_agg_eval p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (quotient_set_of_family p).injective v]

omit [W.IsDense] in
theorem single_pair_nonvanishing (v : OnePoint (ZMod p)) : one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := exists_g_spanning_equivalence (j := 0) v
  rw [← phi_j_single_formula (j := 0), ← hg]
  exact eval_coeff_nonzero g 0

omit [W.IsDense] in
theorem norm_squared_formula_scaled_grid_lattice {M : finite_strict_complete_distance.{0} (alg_closure p)} (B : admissible_data_probabilistic_independence_bounds p M) (c : ℝ≥0) : B.scaled_norm_sq_fourier_mellin_transform_2 c = norm_from_origin (map_fiber_function p Finset.univ
    (fun v => B.F (c • 1) (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
  simp only [B.F_nnreal_smul one c (single_pair_nonvanishing _), admissible_data_probabilistic_independence_bounds.scaled_norm_sq_fourier_mellin_transform_2]

omit [W.IsDense] in
theorem lattice_condition_holds : uniform_random_variable (shifted_pair (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p j))) :=
  (independent_family_from_embedding_probabilistic_independence_bounds_2 (1 : transfer_structure_congruence p j) (Fin.valEmbedding (n := 2))).comp (equiv_preserves_independence_probabilistic_independence_bounds (piFinTwoEquiv fun _ => _))

theorem smul_second_arg (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    sup_value D η l j c (c • γ) L = c • sup_value D η l j 1 γ L := by
  have e : piecewise_gamma_weight η l j c (c • γ) = c • piecewise_gamma_weight η l j 1 γ := by
    funext i μ
    simp only [piecewise_gamma_weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [sup_value, e]
  have invariant_extends_to_all_levels := trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (weighted_measure_linearity invariant_extends_to_all_levels invariant_extends_to_all_levels c hL).2.1

def map_to_w_mf (G : reduction_structure_residue_map_module_structure W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  approximation_step_frobenius_approximation_convergence (fun L => c • lift_one_plus G L) (fun L => c • G.up (j + 1) L) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 1))

omit [W.IsDense] in
theorem scaled_grid_pointwise_formula (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    map_to_w_mf G c v = c • lift_one_plus G (lift_to_zmod_p_pow (morphism_phi_j j v)) ⊞₂ c • G.up (j + 1) (lift_to_zmod_p_pow (morphism_psi_j j v)) := by
  rw [phi_j_compatibility, psi_j_compatibility]
  rfl

variable (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG

theorem matroid_distance_bounds (c : ℝ≥0) : norm_from_origin (map_fiber_function p Finset.univ (map_to_w_mf G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * eval_option_pl_u η) + (D.B even_embedding).scaled_norm_sq_fourier_mellin_transform_2 c := by
  have one : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
  have eqv : ∀ {x : reduction_structure_residue_map_module_structure W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have of_target : ∀ {Ξ x y : W.M.F}, witt_congruence_pair Ξ x y → witt_congruence_pair Ξ (c • x) (c • y) := fun hn => by
    rw [witt_congruence_pair, seminorm_homogeneous, hn, mul_zero]
  have zero : ∀ L, uniform_random_variable L → sup_value D η l j c 0 L = c • sup_value D η l j 1 0 L := fun L hL => by
    rw [← smul_second_arg (γ := 0) c (measurable_bdd_above_condition.const 0) hL, _root_.smul_zero]
  have := (main_variance_bound_with_integral (D := D) h (one.smul c) (eqv (hG.lifted_G_satisfies_condition h).eqv) (eqv (S_G_is h hG).eqv)
    (fun L hL => smul_second_arg (D := D) c one hL ▸ of_target (hG.W_truncation_structural_identities h hL).1)
    (fun L hL => zero L hL ▸ of_target (hG.W_truncation_structural_identities h hL).2)
    lattice_condition_holds Finset.univ OnePoint.infty).1
  rwa [norm_squared_formula_scaled_grid_lattice, (variance_integral_representation _).choose_spec.2.2 _ _ _ _ (single_linear_independent zero_ne_one) _ (one.smul c), D.commutator_identity_algebraic_group_decomposition,
    D.D_measure_eq_canonical (by linarith [h.prime_bound])]

theorem single_finsupp_relation (g : transfer_structure_congruence p j) (i : ℕ) (c : ℝ≥0) : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i c) (c • lift_one_plus G (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) ∧
    eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i c) (c • G.up (j + 1) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i))) := by
  have eqv : ∀ {x : reduction_structure_residue_map_module_structure W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨single_index_box_relation h hG g i (eqv (hG.lifted_G_satisfies_condition h).eqv) ((hG.lifted_G_le_W h).smul c) fun L hL => ?_,
    single_index_box_relation h hG g i (eqv (S_G_is h hG).eqv) ((hG.G_up_n_properties h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [bregman_smul_left, (hG.lifted_G_and_up_inner_products h hL).1]
  · rw [bregman_smul_left, dist_self_eq_norm_sq, reduction_structure_residue_map_module_structure.up, hG.rep_norm_squared h (hL.comp (lift_map_is_injective j.le_succ))]

theorem two_single_finsupp_relation (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    eventually_approximation_probabilistic_independence_bounds G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (map_to_w_mf G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := exists_g_spanning_equivalence (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [scaled_grid_pointwise_formula, ← h₀, ← h₁]
  exact ((single_finsupp_relation h hG g 0 c).1.box h hG (single_finsupp_relation h hG g 1 c).2).congr h hG
    (span_equal_implies_map_equal h hG g 1 _ _ span c _ _ β β)
end scaled_grid_lattice

namespace valuation_lift_structure
variable (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
open scaled_grid_lattice
include h hG

omit h hG [W.IsDense] in
def scaled_pair_of_spectral_projections (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (morphism_psi_j j v) ⊞₂ O.G' (morphism_phi_j j v))

theorem scaled_pair_properties (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.is_invariant (O.scaled_pair_of_spectral_projections c v) ∧ O.A_is_normal (map_to_w_mf G c v) =
    O.Z.F (c • 1) (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.scaled_pair_of_spectral_projections c v := by
  obtain ⟨g, h₀, h₁, -⟩ := exists_g_spanning_equivalence (j := j) v
  have one : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
  have k₀ := O.nonzero_elem_has_nonzero_measure h hG (eval_coeff_nonzero g 0)
  have k₁ := O.nonzero_elem_has_nonzero_measure h hG (eval_coeff_nonzero g 1)
  have cone := O.Z.invariant_set_is_open.cone
  rw [O.Z.F_nnreal_smul one c (single_pair_nonvanishing v), ← phi_j_single_formula (j := j), scaled_pair_of_spectral_projections, scaled_grid_pointwise_formula, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := zmodq_module_extension (eval_coeff_nonzero g 0)
  have H_dominates_image := O.Z.H_dominates_image one hφ hd
  rw [A_is_normal, (map_preserves_dist_and_structure h hG O.T (subset_closure ⟨_, (single_finsupp_relation h hG g 0 c).1⟩)
    (subset_closure ⟨_, (single_finsupp_relation h hG g 1 c).2⟩)).2.1, O.T.limit_map_preserves_smul, O.T.limit_map_preserves_smul, ← smul_sup_x, ← smul_sup_x]
  congr 1
  rw [add2_comm, add2_comm (O.Z.F _ _),
    sieve_parameter_conditions.shift_assoc H_dominates_image ((H_dominates_image.step_decomposition_iff _).1 (k₁ _ φ hφ hd)) ((H_dominates_image.step_decomposition_iff _).1 (k₀ _ φ hφ hd)),
    ← O.decomposition_of_mapped_elem h hG (eval_coeff_nonzero g 0)]

theorem sum_of_values_squared_lower_bound (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * eval_option_pl_u η) ≤ norm_from_origin (map_fiber_function p C (O.scaled_pair_of_spectral_projections c) s) ^ 2 := by
  have h_product_ne_bot : norm_from_origin (O.A_is_normal (mf_truncation G 2)) ^ 2 = 2 * (j * eval_option_pl_u η) := by
    rw [O.operator_preserves_norm, ← dist_self_eq_norm_sq, inner_product_self_eq_n_times_j_eta h hG, Nat.cast_ofNat]
  have eval_bound : ∀ a : localization_at_prime_derivation_existence_localization p j, reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0 → a.support ⊆ Finset.range 2 → j * eval_option_pl_u η ≤ inner_product_form (O.A_is_normal (mf_truncation G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.operator_distance_non_decreasing _ _)
      rw [← bot_eq_x h hG, single_vector_formula h hG bot_le ha ha']
  have approximation_step_frobenius_approximation_convergence : ∀ v, c * norm_from_origin (O.A_is_normal (mf_truncation G 2)) ^ 2 ≤ inner_product_form (O.scaled_pair_of_spectral_projections c v) (O.A_is_normal (mf_truncation G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := exists_g_spanning_equivalence (j := j) v
    have := inner_add_le_right (O.A_is_normal (mf_truncation G 2)) (O.G' (morphism_psi_j j v)) (O.G' (morphism_phi_j j v))
    have := eval_bound _ (h₀ ▸ eval_coeff_nonzero g 0) (phi_psi_support_bounded v).1
    have := eval_bound _ (h₁ ▸ eval_coeff_nonzero g 1) (phi_psi_support_bounded v).2
    rw [scaled_pair_of_spectral_projections, bregman_smul_left, dist_symm_normed_cone_structure, h_product_ne_bot]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => approximation_step_frobenius_approximation_convergence v).trans ((sum_le_total C _ s _).trans
    ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * eval_option_pl_u η), ← mul_assoc, mul_right_comm, ← h_product_ne_bot, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (norm_nonneg_normed_cone_structure_2 _)) ?_ 2
  rcases (norm_nonneg_normed_cone_structure_2 (O.A_is_normal (mf_truncation G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact norm_nonneg_normed_cone_structure_2 _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem z_bound_le_db_bound (c : ℝ≥0) : O.Z.scaled_norm_sq_fourier_mellin_transform_2 c ≤ (D.B even_embedding).scaled_norm_sq_fourier_mellin_transform_2 c := by
  have one : measurable_bdd_above_condition p 1 := measurable_bdd_above_condition.const 1
  have le := matroid_distance_bounds h hG c
  obtain ⟨split, greedy_orthogonal_outside⟩ := O.Z.split_over_sum (single_linear_independent zero_ne_one) (one.smul c) Finset.univ (O.scaled_pair_of_spectral_projections c)
    (fun v _ => (O.scaled_pair_properties h hG c v).1) OnePoint.infty
  rw [← O.operator_preserves_norm, A_is_normal, lift_finset_card_scaling h hG O.T _ fun v _ => two_single_finsupp_relation h hG c v, funext fun v => (O.scaled_pair_properties h hG c v).2, split,
    norm_add_sq_x, greedy_orthogonal_outside, ← norm_squared_formula_scaled_grid_lattice] at le
  linarith [O.sum_of_values_squared_lower_bound h hG c Finset.univ OnePoint.infty]

theorem C_measure_equals : O.Z.m = inverse_density_measure p := by
  rw [← D.D_measure_eq_canonical (by linarith [h.prime_bound]), ← D.commutator_identity_algebraic_group_decomposition even_embedding]
  refine O.Z.measure_determined_by_scaled_norms _ ?_ (O.z_bound_le_db_bound h hG)
  rw [← measureReal_eq_measureReal_iff, O.mass_equals_log_p h hG, D.commutator_identity_algebraic_group_decomposition, D.measure_properties_quadratic_form_energy_orthogonality_2.2.2]
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
