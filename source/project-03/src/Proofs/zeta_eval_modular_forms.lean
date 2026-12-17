module

public import Proofs.triple_index_construction
import Proofs.zeta_local_admissibility
import Proofs.finset_measure_support

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space equidistribution_zeta_properties

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta_eval_triple (ζ : greedy_basis_inductive W n) (E : Fin 2 → product_finite_type → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def zeta_eval_pair (ζ : greedy_basis_inductive W n) (E : Fin 2 → product_finite_type → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem zeta_eval_triple_expansion (E : Fin 2 → product_finite_type → ZMod (p ^ n)) :
    zeta_eval_triple ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem zeta_eval_pair_expansion (E : Fin 2 → product_finite_type → ZMod (p ^ n)) : zeta_eval_pair ζ E = ζ E (conjunction_x n ![2, 1]) := rfl
private theorem zeta_eval_pair_squared_identity (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) :
    normed_smul_metric_space.norm_from_origin (zeta_eval_pair ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← dist_self_eq_norm_sq, zeta_eval_pair_expansion, zeta_inner_product_formula h hE]
  norm_num

theorem truncated_theorem (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) :
    let hP := mackey_prime_characteristic p (projective_three_points _) (zeta_eval_triple ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (zeta_eval_pair ζ E) ^ 2 ≤ 5 * (n * κ) - normed_smul_metric_space.norm_from_origin hP ^ 2 := by
  intro hP
  have three := triangle_inequality_let W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : zeta_eval_pair ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
    rw [zeta_pair_shift_identity h hE, ← zeta_single_eq_zeta h hE, ← h.add E _ _ hE, ← extend_additive, zeta_eval_pair_expansion]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zeta_sum_shift_identity h (pair_independent.1 hE), ← zeta_eval_triple_expansion] at three
  have weighted_summable_submodule := inner_add_le_right hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← split, dist_symm_normed_cone_structure hP (zeta ζ _), dist_symm_normed_cone_structure hP (_ ⊞₂ _)] at weighted_summable_submodule
  rw [dist_sq_formula_geodesic_square_embedding, zeta_eval_pair_squared_identity h hE]
  linarith

section h_section_39
variable (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂)))

private def shift_vector_triple_construction (q l₁ l₂ : ℕ) : Fin 3 → product_finite_type → ℕ := ![index_map_apply q l₁, fun ω => index_map_apply q l₁ ω + index_map_apply q l₂ ω, index_map_apply q l₂]
private theorem shift_vector_triple_property (v : Fin 3) : probabilistic_independence_bounds.measurable_wrt (shift_vector_triple_construction q l₁ l₂ v) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [shift_vector_triple_construction, e₁, e₂]
private def shift (E : Fin 2 → product_finite_type → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : product_finite_type) : ZMod (p ^ n) :=
  E α ω + ![(index_map_apply q l₁ ω : ZMod (p ^ n)), index_map_apply q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem shift_distance_bound (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ approximation_step_frobenius_approximation_convergence W l (shift_vector_triple_construction q l₁ l₂ v)) (z v ⊞₂ triple_index_construction W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => index_map_apply q l₁ ω + index_map_apply q l₂ ω := hi.2.1.pair_is_dependent (shift_vector_triple_property 1)
  have carry : dist (probabilistic_independence_bounds.kernel_quotient_path_construction W fun ω => index_map_apply q l₁ ω + index_map_apply q l₂ ω) (probabilistic_independence_bounds.kernel_quotient_path_construction W fun ω => (index_map_apply q l₁ ω + index_map_apply q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((probabilistic_independence_bounds.dist_sq_eq_entropy_diff loc fun _ _ e => congrArg (· % q) e).trans_le (entropy_mod_reduction_bound_equidistribution_zeta_properties_2 loc ?_))
    intro ω
    linarith [digit_lt_base hq l₁ ω, digit_lt_base hq l₂ ω]
  have one := shift_isometry (z 1) (approximation_step_frobenius_approximation_convergence W l (shift_vector_triple_construction q l₁ l₂ 1)) (z 1) (triple_index_construction W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show triple_index_construction W l q l₁ l₂ 0 = approximation_step_frobenius_approximation_convergence W l (shift_vector_triple_construction q l₁ l₂ 0) from rfl,
    show triple_index_construction W l q l₁ l₂ 2 = approximation_step_frobenius_approximation_convergence W l (shift_vector_triple_construction q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem shift_fixed_point {g : exists_renaming_subgroup} (hg : ∀ α, loc_rename g (E α) = shift E q l₁ l₂ α)
    (hW : loc_rename g (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂)) = probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂)) (v : Fin 3) :
    g • (zeta_eval_triple ζ E v ⊞₂ approximation_step_frobenius_approximation_convergence W l (shift_vector_triple_construction q l₁ l₂ v)) = zeta_eval_triple ζ E v ⊞₂ approximation_step_frobenius_approximation_convergence W l (shift_vector_triple_construction q l₁ l₂ v) := by
  obtain ⟨u₀, u₁, -⟩ := probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 (pair_independent.1 hE)
  have u : ∀ v, uniform_random_variable (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free (pair_independent.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (shift_vector_triple_construction q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (shift_vector_triple_property v)
  have move : loc_rename g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + shift_vector_triple_construction q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [shift_vector_triple_construction, h₀, h₁, add_add_add_comm]
  rw [probabilistic_independence_bounds.smul_add_2, (local_zeta_property l ind.2.1).2.mono (shift_vector_triple_property v) g hW]
  exact (congrArg (· ⊞₂ _) ((zeta_group_action_equivariance h (u v) g).trans (congrArg _ move))).trans (zeta_shift_invariance h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem shift_independence : (uniform_random_variable fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂)) :=
  hi.eval_succ_poly hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
private theorem shift_distance_triangle_measure_minkowski_constructions {δ : ℝ}
    (hδ : dist (mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ triple_index_construction W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ δ) :
    dist (zeta_eval_pair ζ (shift E q l₁ l₂) ⊞₂ combined_index_element W l q l₁ l₂) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := probabilistic_independence_bounds.fiberwise_renaming hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, loc_rename g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ approximation_step_frobenius_approximation_convergence W l (shift_vector_triple_construction q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, scalar_mul_commutes_measure_minkowski_constructions_2 p W g injective_of_embedding]
    simp only [shift_fixed_point h hE hi hg' hW]
  have move : g • (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) = zeta_eval_pair ζ (shift E q l₁ l₂) ⊞₂ combined_index_element W l q l₁ l₂ := by
    rw [probabilistic_independence_bounds.smul_add_2, combined_index_element, (local_zeta_property _ hi.2.1).2 g hW, zeta_eval_pair_expansion, h.r_equivariance_under_sl2z E _ g hE, funext hg', zeta_eval_pair_expansion]
  have of_target : dist h₀ (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((dist_and_weight_bound W.mass p injective_of_embedding _ _ _).1.trans (shift_distance_bound hq hi _)) hδ)
  have valuation_inequality_via_constant_substitution : dist h₀ (g • (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)) = dist h₀ (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) := by
    rw [← _root_.dist_smul g h₀ (_ ⊞₂ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) h₀]

include h hE hi in
private theorem zeta_shift_base_case_equality : normed_smul_metric_space.inner_product_form (zeta ζ (E 0)) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) = 2 * (n * κ) := by
  have := inner_product_add_decomposition h hE hi (zeta_zero_property _) (local_zeta_property (3 / 2 * l) hi.2.1) (conjunction_x n (Pi.single 0 1)) (conjunction_x n ![2, 1])
  rw [infop_zero_right, zeta_inner_product_formula h hE, zeta_single_eq_zeta h hE] at this
  simpa using! this

include h hE in
private theorem zeta_independent_upper_bound {Δ : Type} {A : product_finite_type → ZMod (p ^ n)} {Z : product_finite_type → Δ} (hA : uniform_random_variable A) (h_free_eval : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 A Z)) (c : ℝ≥0) :
    normed_smul_metric_space.inner_product_form (zeta ζ fun ω => A ω + E 0 ω) (zeta_eval_pair ζ E ⊞₂ approximation_step_frobenius_approximation_convergence W c (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 A Z)) ≤ c * (n * κ₁) := by
  have u₀ : uniform_random_variable (E 0) := (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 (pair_independent.1 hE)).1
  have u : uniform_random_variable (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 A (E 0)) := probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have spec_inclusion_localization : probabilistic_independence_bounds.admissible_pair_probabilistic_independence_bounds W (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 A Z) (zeta ζ A) := zeta_satisfies_condition h hA fun _ _ e => congrArg Prod.fst e
  have fL : probabilistic_independence_bounds.admissible_pair_probabilistic_independence_bounds W (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 A Z) (approximation_step_frobenius_approximation_convergence W c (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 A Z)) := local_zeta_property c hi.2.1
  have realized_L_lipschitz := shift_isometry (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (zeta_eval_pair ζ E ⊞₂ approximation_step_frobenius_approximation_convergence W c (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 A Z)) (zeta ζ (E 0))
  rw [dist_self, add_zero, zeta_sum_shift_identity h u, add2_comm (zeta ζ A), ← zeta_single_eq_zeta h hE, zeta_eval_pair_expansion, zeta_add_shift_commute h hE hi fL] at realized_L_lipschitz
  have sq := pow_le_pow_left₀ dist_nonneg realized_L_lipschitz 2
  rw [h.prod E _ _ _ _ _ hE hi spec_inclusion_localization fL, h.add E _ _ hE, add2_comm (ζ E _), dist_self_add_eq_norm, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding,
    inner_product_zeta_with_lift h hA h_free_eval, norm_squared_quadratic_form h hA, norm_squared_quadratic_form h (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free u)).1,
    ← dist_self_eq_norm_sq (_ ⊞₂ _), inner_product_add_decomposition h hE hi fL fL, dist_self_eq_norm_sq, dist_self_eq_norm_sq] at sq
  rw [zeta_eval_pair_expansion]
  linarith

include h hE hq hi in
private theorem zeta_shift_separated_upper_bound (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    normed_smul_metric_space.inner_product_form (zeta ζ (shift E q l₁ l₂ 0)) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have p_adic_torus_element_property_idempotent_eigenvalue_bounds : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, frobenius_power_eq, hA, h_free_eval, hY, of_target⟩ := main_classification (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace of_target := of_target.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have mutual_info_fano_bound_fintype : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((entropy_log_bound_convolution_scaling_entropy_bounds h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : probabilistic_independence_bounds.measurable_wrt (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Y (index_map_apply q l₂))
      (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (fun ω => (Y ω : ZMod (p ^ n))) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (fun ω => Y ω / p ^ n) (index_map_apply q l₂))) := fun ω ω' e => by
    simp only [probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have sieve_transfer_to_X : probabilistic_independence_bounds.measurable_wrt (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (fun ω => (Y ω : ZMod (p ^ n))) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (fun ω => Y ω / p ^ n) (index_map_apply q l₂)))
      (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Y (index_map_apply q l₂)) := fun ω ω' e => by
    simp only [probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := zeta_independent_upper_bound h hE hA h_free_eval (hY.mono (fun _ _ e => e) sieve_transfer_to_X) (3 / 2 * l)
  rw [show approximation_step_frobenius_approximation_convergence W _ _ = approximation_step_frobenius_approximation_convergence W _ (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Y (index_map_apply q l₂)) from congrArg (_ • ·) (probabilistic_independence_bounds.invariant_under_mutual_refinement sieve_transfer_to_X back)] at exact
  have coordinate_condition_implies_unit_variable : uniform_random_variable (shift E q l₁ l₂ 0) := (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 (pair_independent.1 (shift_independence hE hi).1)).1
  have h_proper_analytic_data_2 : uniform_random_variable fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.2
    ⟨hA, (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 (pair_independent.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (sieve_transfer_to_X _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have standard_derivative_on_ratfunc : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (zeta_lipschitz_bound_equidistribution_zeta_properties h coordinate_condition_implies_unit_variable h_proper_analytic_data_2).trans (mul_le_mul_of_nonneg_left (mutual_info_fano_bound_fintype
      (probabilistic_independence_bounds.entropy_bound_by_disagreement ((coordinate_condition_implies_unit_variable.1.computable_pair_computable_function_closure_5_2 h_proper_analytic_data_2.1).comp fun x => x.1 - x.2) 0) (density_nonneg_equidistribution_zeta_properties_2 _)
      ((prob_mono_modular_update_probability fun ω hω e => hω ?_).trans of_target) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have lower_bound_on_true_count : ∀ {Z : product_finite_type → ℕ}, (∀ ω, Z ω < q) → (Set.range (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Z (index_map_apply q l₂))).ncard ≤ q ^ 2 := fun morphism_evaluation_at_points => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [morphism_evaluation_at_points ω, digit_lt_base hq]
  have log_squared_bound_by_power_polynomial_vanishing_cardinality_boun : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have relation_monotone_zero_level : dist (combined_index_element W l q l₁ l₂) (approximation_step_frobenius_approximation_convergence W (3 / 2 * l) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Y (index_map_apply q l₂))) ≤ 3 * l * η := by
    have h₁ := mutual_info_fano_bound_fintype (probabilistic_independence_bounds.entropy_joint_bound_disagreement hi.2.1 hY.2.1 (lower_bound_on_true_count (digit_lt_base hq l₁))) (density_nonneg_equidistribution_zeta_properties_2 _)
      ((prob_mono_modular_update_probability fun ω hω e => hω (Prod.ext e rfl)).trans of_target) (Real.log_natCast_nonneg _) log_squared_bound_by_power_polynomial_vanishing_cardinality_boun
    have h₂ := mutual_info_fano_bound_fintype (probabilistic_independence_bounds.entropy_joint_bound_disagreement hY.2.1 hi.2.1 (lower_bound_on_true_count frobenius_power_eq)) (density_nonneg_equidistribution_zeta_properties_2 _)
      ((prob_mono_modular_update_probability fun ω hω e => hω (Prod.ext e.symm rfl)).trans of_target) (Real.log_natCast_nonneg _) log_squared_bound_by_power_polynomial_vanishing_cardinality_boun
    have swap := probabilistic_independence_bounds.entropy_monotone_deterministic_map (hY.2.1.computable_pair_computable_function_closure_5_2 hi.2.1) (Z' := probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂)) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Y (index_map_apply q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (dist_scaled_configurations_bound W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have p_is_nonunit : normed_smul_metric_space.norm_from_origin (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have h_nonneg_n_kappa : 0 ≤ n * κ := norm_squared_quadratic_form h coordinate_condition_implies_unit_variable ▸ sq_nonneg _
    have h₁ : normed_smul_metric_space.norm_from_origin (zeta_eval_pair ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [zeta_eval_pair_squared_identity h hE, mul_pow, Real.sq_sqrt h_nonneg_n_kappa]; linarith) (by positivity) |>.2
    have h₂ : normed_smul_metric_space.norm_from_origin (combined_index_element W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(norm_and_inner_product_identities W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt p_adic_torus_element_property_idempotent_eigenvalue_bounds]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) p_adic_torus_element_property_idempotent_eigenvalue_bounds]) (by positivity) |>.2
    have h₃ := shift_isometry (zeta_eval_pair ζ E) (combined_index_element W l q l₁ l₂) 0 0
    rw [infop_zero_right] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := bregman_one_sided_lipschitz (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := bregman_one_sided_lipschitz (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)
    (zeta_eval_pair ζ E ⊞₂ approximation_step_frobenius_approximation_convergence W (3 / 2 * l) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Y (index_map_apply q l₂)))
  have dp := shift_isometry (zeta_eval_pair ζ E) (combined_index_element W l q l₁ l₂) (zeta_eval_pair ζ E) (approximation_step_frobenius_approximation_convergence W (3 / 2 * l) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 Y (index_map_apply q l₂)))
  rw [dist_self, zero_add] at dp
  rw [dist_symm_normed_cone_structure (_ ⊞₂ _), dist_symm_normed_cone_structure (_ ⊞₂ _)] at c₁
  rw [zeta_norm_eq_sqrt_n_kappa h h_proper_analytic_data_2] at c₂
  replace c₁ := c₁.trans (mul_le_mul p_is_nonunit standard_derivative_on_ratfunc dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans relation_monotone_zero_level) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end h_section_39

theorem main_lower_bound_on_zeta (h : minkowski_functional_axioms ζ κ κ₁ l) {E : Fin 2 → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply q l₁) (index_map_apply q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (mackey_prime_characteristic p (projective_three_points _) (fun v => zeta_eval_triple ζ E v ⊞₂ triple_index_construction W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨h_k_exists_2, hi'⟩ := shift_independence hE hi
  have realized_L_lipschitz := bregman_one_sided_lipschitz (zeta ζ (shift E q l₁ l₂ 0)) (zeta_eval_pair ζ (shift E q l₁ l₂) ⊞₂ combined_index_element W l q l₁ l₂)
    (zeta_eval_pair ζ E ⊞₂ combined_index_element W l q l₁ l₂)
  rw [zeta_shift_base_case_equality h h_k_exists_2 hi', zeta_norm_eq_sqrt_n_kappa h (probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.1 (pair_independent.1 h_k_exists_2)).1] at realized_L_lipschitz
  linarith [zeta_shift_separated_upper_bound h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (shift_distance_triangle_measure_minkowski_constructions h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end entropy_decomposition_determinant.measure_minkowski_constructions
