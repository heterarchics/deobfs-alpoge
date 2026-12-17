module

public import Proofs.cross_product_properties
public import Proofs.setoid_kernel_refinement

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem lift_mobius_action {Γ : Type} (Z : product_finite_type → Γ) : approximation_step_frobenius_approximation_convergence W l Z = l • algebraic_zeros_property W Z := rfl

omit [Field K] in
theorem additive_surjective_preserves_property {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : product_finite_type → Γ} (h : proper_analytic_action_data E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (mvpoly_eq_sum_monomials_from_support : Function.Surjective f) : proper_analytic_action_data fun ω => f (E ω) :=
  h.comp (surj_hom_preserves_independence (AddMonoidHom.mk' f add) mvpoly_eq_sum_monomials_from_support)

section height_data_structure_ultrafilter_limit_independence
variable {U V : product_finite_type → ZMod q}

theorem transform_squared_equals_log_q (h : proper_analytic_action_data U) : normed_smul_metric_space.hermitian_norm (approximation_step_frobenius_approximation_convergence W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [weight_squared_formula_measure_minkowski_constructions W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem pointwise_sum_is_sum_free (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 U V)) : proper_analytic_action_data (U + V) :=
  additive_surjective_preserves_property h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem transform_additive_on_pairs (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 U V)) : approximation_step_frobenius_approximation_convergence W l U ⊞₂ approximation_step_frobenius_approximation_convergence W l V = approximation_step_frobenius_approximation_convergence W l (computable_pair_computable_function_closure_5_2 U V) := by
  rw [lift_mobius_action, lift_mobius_action, lift_mobius_action, (independent_gaussian_additivity (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.2).1, smul_sup_2]

theorem transform_difference_sum_identity (ho : Odd q) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 U V)) :
    approximation_step_frobenius_approximation_convergence W l (U - V) ⊞₂ approximation_step_frobenius_approximation_convergence W l (U + V) = approximation_step_frobenius_approximation_convergence W l U ⊞₂ approximation_step_frobenius_approximation_convergence W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have bool_generator : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (U - V) (U + V)) := additive_surjective_preserves_property h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [transform_additive_on_pairs W l bool_generator, transform_additive_on_pairs W l h, lift_mobius_action, lift_mobius_action]
  exact congrArg _ (invariant_under_mutual_refinement (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem triple_transform_invariance {U' V' : product_finite_type → ZMod q} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 U V)) (h' : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 U' V')) :
    normed_smul_metric_space.hermitian_norm (triangular_map p (approximation_step_frobenius_approximation_convergence W l U') (approximation_step_frobenius_approximation_convergence W l (U' + V')) (approximation_step_frobenius_approximation_convergence W l V')) =
      normed_smul_metric_space.hermitian_norm (triangular_map p (approximation_step_frobenius_approximation_convergence W l U) (approximation_step_frobenius_approximation_convergence W l (U + V)) (approximation_step_frobenius_approximation_convergence W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : loc_rename g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : loc_rename g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  rw [← approximation_step_scaled_identity W g l hU.1, ← approximation_step_scaled_identity W g l hV.1, show loc_rename g U + loc_rename g V = loc_rename g (U + V) from rfl,
    ← approximation_step_scaled_identity W g l (pointwise_sum_is_sum_free h).1, ← cross_product_scalar_compatibility, normed_smul_metric_space.hermitian_norm, normed_smul_metric_space.hermitian_norm, ← _root_.dist_smul g (triangular_map p _ _ _), primrec_compose_zero]
end height_data_structure_ultrafilter_limit_independence

section auxiliary_structure_hensel_lift_main_2
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem transform_of_special_element (a : ℕ) : algebraic_zeros_property W (coeff_in_W_of_sum_mem q a) = W.F (path_2.F (submodule_family_from_aux {valuation_subring_not_mem_iff q a})) :=
  congrArg (fun Y => W.F (path_2.F Y)) (specific_block_is_configuration hq a)

theorem relation_transform_and_scaled_singleton (a : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (approximation_step_frobenius_approximation_convergence W l (coeff_in_W_of_sum_mem q a)) (l • indexed_module_construction W {valuation_subring_not_mem_iff q a}) := by
  rw [lift_mobius_action, transform_of_special_element hq]
  exact (W.basis_element_orthogonality _).smul l

theorem distinct_indices_separated {a b : ℕ} (h : a ≠ b) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (approximation_step_frobenius_approximation_convergence W l (coeff_in_W_of_sum_mem q a)) (l • indexed_module_construction W {valuation_subring_not_mem_iff q a}) (approximation_step_frobenius_approximation_convergence W l (coeff_in_W_of_sum_mem q b)) := by
  have hd : Disjoint ({valuation_subring_not_mem_iff q a} : Finset pair_index_type_entropy_decomposition_determinant) {valuation_subring_not_mem_iff q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have lift_preserves := W.add_orthogonality_decomposition path_2.is_mono (path_2.F_preserves_support (Y := submodule_family_from_aux {valuation_subring_not_mem_iff q b}) le_rfl) hd
  rw [path_2.add_comm', path_2.add_zero_right] at lift_preserves
  rw [lift_mobius_action, lift_mobius_action, transform_of_special_element hq, transform_of_special_element hq]
  exact (W.basis_element_orthogonality _).mirror_smul_pair ((W.basis_element_orthogonality _).mirror_smul_x lift_preserves l) l
end auxiliary_structure_hensel_lift_main_2

def eval_2 (X Y Z : product_finite_type → ZMod q) : Fin 4 → Fin 4 → product_finite_type → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem pairwise_distance_matrix_symmetric (X Y Z : product_finite_type → ZMod q) (i j : Fin 4) : eval_2 X Y Z i j = eval_2 X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem capset_energy_bound (hq : 2 ≤ q) (ho : Odd q) {U V : product_finite_type → ZMod q} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 U V)) :
    normed_smul_metric_space.hermitian_norm (triangular_map 2 (approximation_step_frobenius_approximation_convergence W l U) (approximation_step_frobenius_approximation_convergence W l (U + V)) (approximation_step_frobenius_approximation_convergence W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have bool_generator : proper_analytic_action_data fun ω (α : Fin 3) => coeff_in_W_of_sum_mem q α ω := well_behaved_via_embedding hq Fin.valEmbedding
  set X := coeff_in_W_of_sum_mem q 0
  set Y := coeff_in_W_of_sum_mem q 1
  set Z := coeff_in_W_of_sum_mem q 2
  have p₀ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (X - Z) (Y - X)) := additive_surjective_preserves_property bool_generator (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (X - Z) (Y + Z)) := additive_surjective_preserves_property bool_generator (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (Y - Z) (X + Z)) := additive_surjective_preserves_property bool_generator (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (Y - X) (X + Z)) := additive_surjective_preserves_property bool_generator (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have shifted_pair_proper : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 X Z) := additive_surjective_preserves_property bool_generator (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have h_proper_analytic_5 : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 Y Z) := additive_surjective_preserves_property bool_generator (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have h_proper_analytic_action_2 : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 Y X) := additive_surjective_preserves_property bool_generator (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := triple_transform_invariance W l 2 h p₀
  have t₁ := triple_transform_invariance W l 2 h p₁
  have t₂ := triple_transform_invariance W l 2 h p₂
  have t₃ := triple_transform_invariance W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : product_finite_type → ZMod q}, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A B) → normed_smul_metric_space.hermitian_norm (approximation_step_frobenius_approximation_convergence W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => transform_squared_equals_log_q W l (indep_pair_iff_probabilistic_independence_bounds_2.1 h).1
  have snd : ∀ {A B : product_finite_type → ZMod q}, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A B) → normed_smul_metric_space.hermitian_norm (approximation_step_frobenius_approximation_convergence W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => transform_squared_equals_log_q W l (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.1
  have greedy_orthogonal_outside : ∀ {A B : product_finite_type → ZMod q}, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A B) → normed_smul_metric_space.inner_product_def (approximation_step_frobenius_approximation_convergence W l A) (approximation_step_frobenius_approximation_convergence W l B) = 0 := fun h => by
    rw [lift_mobius_action, lift_mobius_action, smul_distance_invariant, (independent_gaussian_additivity (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.2).2, mul_zero]
  have h₀ := cross_product_norm_squared_orthogonal 2 (relation_transform_and_scaled_singleton (W := W) l hq 0) (relation_transform_and_scaled_singleton l hq 1) (relation_transform_and_scaled_singleton l hq 2)
    (distinct_indices_separated l hq (by decide)) (distinct_indices_separated l hq (by decide)) (distinct_indices_separated l hq (by decide))
    ((normed_smul_metric_space.dist_symm_normed_cone_structure _ _).trans (greedy_orthogonal_outside h_proper_analytic_action_2)) ((normed_smul_metric_space.dist_symm_normed_cone_structure _ _).trans (greedy_orthogonal_outside shifted_pair_proper))
    ((normed_smul_metric_space.dist_symm_normed_cone_structure _ _).trans (greedy_orthogonal_outside h_proper_analytic_5))
  have count := quadratic_form_inequality_char2 W.mass (fun i j => approximation_step_frobenius_approximation_convergence W l (eval_2 X Y Z i j)) fun i j => by rw [pairwise_distance_matrix_symmetric]
  simp only [eval_2, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, transform_difference_sum_identity W l ho shifted_pair_proper, transform_difference_sum_identity W l ho h_proper_analytic_5, transform_difference_sum_identity W l ho h_proper_analytic_action_2,
    add2_comm (approximation_step_frobenius_approximation_convergence W l Y) (approximation_step_frobenius_approximation_convergence W l X), h₀, norm_add_sq_2, norm_add_sq_2, norm_add_sq_2, greedy_orthogonal_outside shifted_pair_proper, greedy_orthogonal_outside h_proper_analytic_5,
    normed_smul_metric_space.dist_symm_normed_cone_structure, greedy_orthogonal_outside h_proper_analytic_action_2, fst shifted_pair_proper, fst h_proper_analytic_5, snd shifted_pair_proper, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    transform_squared_equals_log_q W l (pointwise_sum_is_sum_free h_proper_analytic_action_2)] at count
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.scaled_sum_independence
