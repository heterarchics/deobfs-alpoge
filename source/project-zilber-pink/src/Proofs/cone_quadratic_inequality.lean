module
public import Proofs.truncated_cone_measure_bounds
public import Proofs.gauss_sum_filtration
public import Proofs.equidistribution_independence
import Proofs.independence_factorization
import Proofs.inner_product_shift_invariance

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}


private theorem cone_pairwise_distance_bound {E E' : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E E')) :
    proper_analytic_action_data (pair_height_add (fun ω => E ω + E' ω) E') ∧ proper_analytic_action_data (pair_height_add E fun ω => -(E ω + E' ω)) := by
  refine ⟨modular_pair_constructions.pairwise_indep_sum hE, ?_⟩
  have hf : Function.Involutive (fun x : ZMod (p ^ n) × ZMod (p ^ n) => (x.1, -(x.1 + x.2))) := by
    intro x
    ext <;> simp
  have h := modular_pair_constructions.bijective_map_preserves_independent hE hf.bijective
  convert h using 1
  funext ω
  rfl

private theorem cone_min_truncation (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) : decreasing_truncated_sequence_prop n (fun i μ => min (a i μ) θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem cone_subtraction (ha : decreasing_truncated_sequence_prop n a) (θ : ℝ≥0) : decreasing_truncated_sequence_prop n (fun i μ => a i μ - θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem cone_min_plus_sub_decomposition (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    ((fun i μ => min (a i μ) θ) + fun i μ => a i μ - θ) = a := by
  funext i μ
  simp only [Pi.add_apply]
  rcases le_total (a i μ) θ with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem cone_pairing_min_sub_scaling (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    inner_product_of_Z_up p n (fun i μ => min (a i μ) θ) (fun i μ => a i μ - θ) =
      (θ : ℝ) * lift_sum_formula p n (fun i μ => a i μ - θ) := by
  simp only [inner_product_of_Z_up, lift_sum_formula, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller, entropy_decomposition_determinant.module_map_teichmuller.integral_single]
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator]
  split_ifs
  · rcases le_total (a i μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · simp [min_eq_right h]
  · simp

omit [W.IsDense] in
private theorem cone_weight_negation_identity (E E' : saturation_set → ZMod (p ^ n)) :
    gamma_condition W (fun ω => E ω + -(E ω + E' ω)) = gamma_condition W E' := by
  have h : (fun ω => E ω + -(E ω + E' ω)) = fun ω => -E' ω := funext fun ω => by abel
  rw [h]
  exact W_eq_of_mutual_equiv (fun ω ω' hω => by simp [hω]) (fun ω ω' hω => by simpa using hω)

private theorem cone_quadratic_inequality {A B C p_adic_valuation_bound_spectral_decomposition_core H_satisfies_conditions gy max_bound_bounded_arithmetic_instances_3_2 my f f' t u : ℝ} (h1 : A + t * (max_bound_bounded_arithmetic_instances_3_2 + t * f) ≤ B)
    (h2 : H_satisfies_conditions + t * max_bound_bounded_arithmetic_instances_3_2 + (u ^ 2 * f' + u * my) + C ≤ A) (h3 : u * my + p_adic_valuation_bound_spectral_decomposition_core ≤ C) (h4 : gy ≤ p_adic_valuation_bound_spectral_decomposition_core) :
    H_satisfies_conditions + t ^ 2 * f + 2 * t * max_bound_bounded_arithmetic_instances_3_2 + (gy + u ^ 2 * f' + 2 * u * my) ≤ B := by
  nlinarith

private theorem cone_contradiction_d_nonpositive {l r d : ℝ} (_hd : 0 ≤ d) (h1 : l ≤ r) (h2 : r ≤ (l + r - d ^ 2) / 2) : d ≤ 0 := by
  nlinarith

private theorem cone_orthogonal_decomposition_existence {τ : Type} [Fintype τ] [DecidableEq τ] {G : saturation_set → τ → ZMod (p ^ n)} (hG : proper_analytic_action_data G) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ α x, Cone (S.def_dense_subspace_set n (fun ω => G ω α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring G x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.def_dense_subspace_set n (fun ω => G ω α)) x → Cone (S.def_dense_subspace_set n (fun ω => G ω α')) x' →
        fin_sum_inclusion x x' = 0 :=
  S.existence_orthogonal_cone_family (E := fun α ω => G ω α) hG

omit [W.IsDense] in
private theorem cone_slice_preserves_relation {τ : Type} [Fintype τ] [DecidableEq τ] {G : saturation_set → τ → ZMod (p ^ n)} (hG : proper_analytic_action_data G)
    (α : τ) : proper_analytic_action_data fun ω => G ω α :=
  ((indep_pi_iff (E := fun α ω => G ω α)).1 hG).1 α

private def sum_arrow_equiv_prod_arrow_manual_cone_evaluation_decomposition_3 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def pairwise_basis_sum_hom : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private def cone_pair_equiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [W.IsDense] in
private theorem cone_pair_pointwise_preserves_relation {E E' : saturation_set → σ → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add E E')) (α : σ) :
    proper_analytic_action_data (pair_height_add (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

theorem interleave_map (ha : decreasing_truncated_sequence_prop n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ support_interval p, a 0 μ ≤ T) {E' : saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data (pair_height_add E E')) :
    (mollifier_function_construction S n a (fun ω => E ω + E' ω) ⊞₂ θ • gamma_condition W E') ⊞₂ T • gamma_condition W E =
      (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂
        (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E') := by
  obtain ⟨hpX, h_prime_contains⟩ := cone_pairwise_distance_bound hE
  have h_cone_truncation := cone_min_truncation ha θ
  have h_cone_subtraction := cone_subtraction ha θ
  have sub_zero_one : proper_analytic_action_data E := hE.prod_fst_x
  have h_indep_surj : proper_analytic_action_data E' := hE.snd
  have prob_indep_bound : proper_analytic_action_data (fun ω => E ω + E' ω) := hpX.prod_fst_x
  have h_indep_18 : Indep E E' := hE.indep_2
  have h_indep_pair_21 : Indep (fun ω => E ω + E' ω) E' := hpX.indep_2
  have h_finite_place_log : is_nonpositive_on_special_set (gamma_condition W E) := loc_implies_of_construction sub_zero_one.1
  have main_upper_bound_expression : stabilizer_of_coloring E (gamma_condition W E) := W_Z_satisfies_predicate sub_zero_one.1
  have h_norm_sq_bound : is_nonpositive_on_special_set (gamma_condition W E') := loc_implies_of_construction h_indep_surj.1
  have h_prob_indep_6 : stabilizer_of_coloring E' (gamma_condition W E') := W_Z_satisfies_predicate h_indep_surj.1
  have variable_in_iterated_poly_has_degree_one := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (fun ω => E ω + E' ω)
  have c_i_in_E := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) E
  have h_pi_form_sum := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) E'
  have h_stabilizer_fixed_point_2 : stabilizer_of_coloring E (T • gamma_condition W E) := c_i_in_E.1.smul T _ main_upper_bound_expression
  have h_stabilizer_closed_2 : stabilizer_of_coloring E' (θ • gamma_condition W E') := h_pi_form_sum.1.smul θ _ h_prob_indep_6
  have hxE := And.intro ((cone_construction_is_cone S h_cone_truncation).valid_implies_well_formed E sub_zero_one) ((cone_construction_is_cone S h_cone_truncation).eqv.span_implies sub_zero_one)
  have x_eq_phi_zero := And.intro ((cone_construction_is_cone S h_cone_truncation).valid_implies_well_formed _ prob_indep_bound) ((cone_construction_is_cone S h_cone_truncation).eqv.span_implies prob_indep_bound)
  have h_dist := And.intro ((cone_construction_is_cone S h_cone_subtraction).valid_implies_well_formed _ prob_indep_bound) ((cone_construction_is_cone S h_cone_subtraction).eqv.span_implies prob_indep_bound)
  have truncated_gauge_approx := And.intro ((cone_construction_is_cone S h_cone_subtraction).valid_implies_well_formed E' h_indep_surj) ((cone_construction_is_cone S h_cone_subtraction).eqv.span_implies h_indep_surj)
  have coeff_abs_le_x : is_nonpositive_on_special_set (mollifier_function_construction S n a fun ω => E ω + E' ω) := (cone_construction_is_cone S ha).valid_implies_well_formed _ prob_indep_bound
  have isomorphism_property_F : entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E) (gamma_condition W E) := entropy_decomposition_determinant.module_map_teichmuller.Cone.gen (Or.inr (Or.inr rfl))
  have cone_instance : entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E') (gamma_condition W E') := entropy_decomposition_determinant.module_map_teichmuller.Cone.gen (Or.inr (Or.inr rfl))
  have h_cone_nonempty_3 := (S.cone_nonempty_and_members_in_E sub_zero_one).2 _ (entropy_decomposition_determinant.module_map_teichmuller.Cone.box (cone_construction_forms_cone S h_cone_truncation) (entropy_decomposition_determinant.module_map_teichmuller.Cone.smul T isomorphism_property_F))
  have h_cone_nonempty_2 := (S.cone_nonempty_and_members_in_E sub_zero_one).2 _
    (entropy_decomposition_determinant.module_map_teichmuller.Cone.box (entropy_decomposition_determinant.module_map_teichmuller.Cone.box (cone_construction_forms_cone S h_cone_truncation) (entropy_decomposition_determinant.module_map_teichmuller.Cone.smul T isomorphism_property_F)) (cone_construction_forms_cone S h_cone_truncation))
  have cone_properties := (S.cone_nonempty_and_members_in_E h_indep_surj).2 _
    (entropy_decomposition_determinant.module_map_teichmuller.Cone.box (cone_construction_forms_cone S h_cone_subtraction (E := E')) (entropy_decomposition_determinant.module_map_teichmuller.Cone.smul θ cone_instance))
  have solve_linear_system : mollifier_function_construction S n a (fun ω => E ω + E' ω) =
      mollifier_function_construction S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂
        mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := P_additive_on_kernel S h_cone_truncation h_cone_subtraction prob_indep_bound
    rwa [cone_min_plus_sub_decomposition] at h
  have zmod_two : mollifier_function_construction S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂ θ • gamma_condition W E' =
      mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E' :=
    cone_independent_shift_invariance S id h_cone_truncation (fun μ _ => min_le_right _ _) sub_zero_one h_indep_18
  have uniform_scaling_bound : mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • gamma_condition W E =
      mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ T • gamma_condition W E := by
    have h := cone_independent_shift_invariance S id h_cone_subtraction (ϱ := T) (fun μ hμ => tsub_le_self.trans (hT μ hμ)) h_indep_surj h_indep_18.symm
    have hX : (fun ω => E' ω + id (E ω)) = fun ω => E ω + E' ω := funext fun ω => add_comm _ _
    rwa [hX] at h
  have surjectivity_from_section : preserves_truncation E (mollifier_function_construction S n a (fun ω => E ω + E' ω) ⊞₂ θ • gamma_condition W E') =
      mollifier_function_construction S n (fun i μ => min (a i μ) θ) E := by
    have h := equiv_map_expansion (W := W) (cone_construction_is_cone S ha).eqv θ h_prime_contains
    rw [truncated_set_equality S ha θ sub_zero_one, cone_negation_invariance S ha prob_indep_bound, cone_weight_negation_identity] at h
    exact h.symm
  have compactness_and_coefficient_bounds : fin_sum_inclusion (mollifier_function_construction S n a (fun ω => E ω + E' ω) ⊞₂ θ • gamma_condition W E') (gamma_condition W E) ≤
      fin_sum_inclusion (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) (gamma_condition W E) := by
    rw [← surjectivity_from_section]
    exact (projection_properties_probabilistic_independence_bounds_3 c_i_in_E.1 c_i_in_E.2 _).2.2.1 _ main_upper_bound_expression
  have Hp : mollifier_function_construction S n a (fun ω => E ω + E' ω) ⊞₂ θ • gamma_condition W E' =
      (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ⊞₂
        mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := (pythagorean_indep_families h_indep_pair_21 x_eq_phi_zero.1 h_dist.1 (by rw [← solve_linear_system]; exact coeff_abs_le_x) x_eq_phi_zero.2 h_dist.2 h_stabilizer_closed_2 h_pi_form_sum.1.zero).2.2
    rw [op_zero_right, op_zero_right] at h
    rw [solve_linear_system, ← h, zmod_two]
  have group_local_satisfiability : (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂
        (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E') =
      (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ⊞₂
        (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • gamma_condition W E) := by
    have h := (pythagorean_indep_families h_indep_18 hxE.1 (h_finite_place_log.smul T) h_cone_nonempty_3.1 hxE.2 h_stabilizer_fixed_point_2 h_stabilizer_closed_2 truncated_gauge_approx.2).2.2
    rw [op_commutativity (mollifier_function_construction S n (fun i μ => a i μ - θ) E'), ← h, op_commutativity (T • gamma_condition W E), uniform_scaling_bound]

  have h_cone_nonempty_4 := (S.cone_nonempty_and_members_in_E sub_zero_one).1
  have cone_nonempty_x := (S.cone_nonempty_and_members_in_E h_indep_surj).1
  have mollifier_in_cone : mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E) z} := cone_construction_forms_cone S h_cone_truncation
  have h_cone_smul : T • gamma_condition W E ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E) z} := entropy_decomposition_determinant.module_map_teichmuller.Cone.smul T isomorphism_property_F
  have mF : gamma_condition W E ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E) z} := isomorphism_property_F
  have mollifier_in_cone_2 : mollifier_function_construction S n (fun i μ => a i μ - θ) E' ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E') z} := cone_construction_forms_cone S h_cone_subtraction (E := E')
  have h_cone_mem : θ • gamma_condition W E' ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E') z} := entropy_decomposition_determinant.module_map_teichmuller.Cone.smul θ cone_instance
  have e1 : p_adic_norm_formula (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) ^ 2 = inner_product_of_Z_up p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) := by rw [← norm_sq_eq_sq_norm, cone_inner_product_formula S h_cone_truncation h_cone_truncation sub_zero_one]
  have e2 : p_adic_norm_formula (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = inner_product_of_Z_up p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← norm_sq_eq_sq_norm, cone_inner_product_formula S h_cone_subtraction h_cone_subtraction prob_indep_bound]
  have finrank_dual_sum : p_adic_norm_formula (mollifier_function_construction S n (fun i μ => a i μ - θ) E') ^ 2 = inner_product_of_Z_up p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← norm_sq_eq_sq_norm, cone_inner_product_formula S h_cone_subtraction h_cone_subtraction h_indep_surj]
  have g_inverse_lipschitz : fin_sum_inclusion (gamma_condition W E) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) = lift_sum_formula p n (fun i μ => min (a i μ) θ) := cone_inner_product_with_W S h_cone_truncation sub_zero_one
  have eventually_property_c_at_top : fin_sum_inclusion (gamma_condition W E') (mollifier_function_construction S n (fun i μ => a i μ - θ) E') = lift_sum_formula p n (fun i μ => a i μ - θ) := cone_inner_product_with_W S h_cone_subtraction h_indep_surj
  have bounded_height_and_index_main_implication : fin_sum_inclusion (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) (gamma_condition W E') = 0 := by
    simpa using modular_pair_constructions.indep_add_left_cancels h_indep_18 hxE.1 hxE.2 h_pi_form_sum.1.zero h_prob_indep_6
  have nonzero_weight_existence_main_implication_chains_2 : fin_sum_inclusion (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) = (θ : ℝ) * lift_sum_formula p n (fun i μ => a i μ - θ) := by
    rw [← zmod_two, op_commutativity, modular_pair_constructions.indep_add_left_cancels h_indep_pair_21.symm (h_norm_sq_bound.smul θ) h_stabilizer_closed_2 x_eq_phi_zero.2 h_dist.2, cone_inner_product_formula S h_cone_truncation h_cone_subtraction prob_indep_bound,
      cone_pairing_min_sub_scaling]
  have h_weight_2 : fin_sum_inclusion (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E') = 0 := by
    simpa using modular_pair_constructions.indep_add_left_cancels h_indep_18 h_cone_nonempty_3.1 h_cone_nonempty_3.2 h_pi_form_sum.1.zero cone_properties.2
  have opaque_ten_hypothesis_implication_chain : fin_sum_inclusion ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') = fin_sum_inclusion (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) + fin_sum_inclusion (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E') (θ • gamma_condition W E') :=
    (pythagorean_indep_families h_indep_18 h_cone_nonempty_3.1 hxE.1 h_cone_nonempty_2.1 h_cone_nonempty_3.2 hxE.2 cone_properties.2 h_stabilizer_closed_2).2.1
  have bilinear_vanishing_main_implication : fin_sum_inclusion (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) = inner_product_of_Z_up p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) * lift_sum_formula p n (fun i μ => min (a i μ) θ) := by
    rw [hermitian_trace_form_symmetric, h_cone_nonempty_4.add _ mollifier_in_cone _ h_cone_smul _ mollifier_in_cone, norm_sq_eq_sq_norm, e1, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric, g_inverse_lipschitz]
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : fin_sum_inclusion (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E') (θ • gamma_condition W E') = (θ : ℝ) ^ 2 * p_adic_norm_formula (gamma_condition W E') ^ 2 + (θ : ℝ) * lift_sum_formula p n (fun i μ => a i μ - θ) := by
    rw [hermitian_trace_form_symmetric, cone_nonempty_x.add _ mollifier_in_cone_2 _ h_cone_mem _ h_cone_mem, inner_smul_left_nnreal, eventually_property_c_at_top, bracket_group_invariant, norm_sq_eq_sq_norm]
    ring
  have h_block_one : inner_product_of_Z_up p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) ≤ fin_sum_inclusion (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • gamma_condition W E) := by
    have h1 := additive_pairing (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • gamma_condition W E)
    have h2 : 0 ≤ fin_sum_inclusion (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • gamma_condition W E) := by
      rw [inner_smul_right_normed_cone_structure]
      exact mul_nonneg T.2 (cone_inner_product_nonneg S h_cone_subtraction prob_indep_bound (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer main_upper_bound_expression sub_zero_one.1))
    rw [norm_sq_eq_sq_norm, e2] at h1
    linarith
  have h_off_diag_zero : fin_sum_inclusion ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) (gamma_condition W E) = lift_sum_formula p n (fun i μ => min (a i μ) θ) + (T : ℝ) * p_adic_norm_formula (gamma_condition W E) ^ 2 := by
    rw [op_commutativity, modular_pair_constructions.indep_add_left_cancels h_indep_18.symm cone_properties.1 cone_properties.2 h_cone_nonempty_3.2 main_upper_bound_expression, hermitian_trace_form_symmetric, h_cone_nonempty_4.add _ mollifier_in_cone _ h_cone_smul _ mF, g_inverse_lipschitz,
      inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm]
  have n1 : p_adic_norm_formula (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ^ 2 = inner_product_of_Z_up p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * p_adic_norm_formula (gamma_condition W E) ^ 2 + 2 * (T : ℝ) * lift_sum_formula p n (fun i μ => min (a i μ) θ) := by
    rw [norm_sq_expansion, e1, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric, g_inverse_lipschitz]
    ring
  have shift_two : p_adic_norm_formula (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E') ^ 2 = inner_product_of_Z_up p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * p_adic_norm_formula (gamma_condition W E') ^ 2 + 2 * (θ : ℝ) * lift_sum_formula p n (fun i μ => a i μ - θ) := by
    rw [norm_sq_expansion, finrank_dual_sum, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric, eventually_property_c_at_top]
    ring
  have nR : p_adic_norm_formula ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) ^ 2 = inner_product_of_Z_up p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * p_adic_norm_formula (gamma_condition W E) ^ 2 + 2 * (T : ℝ) * lift_sum_formula p n (fun i μ => min (a i μ) θ) +
      (inner_product_of_Z_up p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * p_adic_norm_formula (gamma_condition W E') ^ 2 + 2 * (θ : ℝ) * lift_sum_formula p n (fun i μ => a i μ - θ)) := by
    rw [norm_sq_expansion, n1, shift_two, h_weight_2]
    ring
  have square_cubic_bound : p_adic_norm_formula (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ^ 2 = inner_product_of_Z_up p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * p_adic_norm_formula (gamma_condition W E') ^ 2 := by
    rw [norm_sq_expansion, e1, norm_smul_nnreal, inner_smul_right_normed_cone_structure, bounded_height_and_index_main_implication]
    ring
  have degree_triple : p_adic_norm_formula ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = inner_product_of_Z_up p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * p_adic_norm_formula (gamma_condition W E') ^ 2 + inner_product_of_Z_up p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + 2 * ((θ : ℝ) * lift_sum_formula p n (fun i μ => a i μ - θ)) := by
    rw [norm_sq_expansion, square_cubic_bound, e2, nonzero_weight_existence_main_implication_chains_2]
  have h_inner_product_bound : fin_sum_inclusion ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (gamma_condition W E) ≤ lift_sum_formula p n (fun i μ => min (a i μ) θ) := by
    rw [← Hp]
    exact compactness_and_coefficient_bounds.trans (by rw [hermitian_trace_form_symmetric, g_inverse_lipschitz])
  have place_ideal : p_adic_norm_formula (((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • gamma_condition W E) ^ 2 ≤ p_adic_norm_formula ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) ^ 2 := by
    rw [norm_sq_expansion, degree_triple, norm_smul_nnreal, inner_smul_right_normed_cone_structure, nR]
    nlinarith [mul_le_mul_of_nonneg_left h_inner_product_bound T.2]
  have norm_sq_bound : p_adic_norm_formula ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) ^ 2 ≤ fin_sum_inclusion (((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • gamma_condition W E) ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) := by
    have h1 := additive_pairing ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • gamma_condition W E)
    have h2 := additive_pairing ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))
    have h3 := additive_pairing (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • gamma_condition W E)
    rw [← group_local_satisfiability] at h3
    rw [inner_smul_right_normed_cone_structure, h_off_diag_zero] at h1
    rw [opaque_ten_hypothesis_implication_chain, bilinear_vanishing_main_implication, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant] at h2
    rw [hermitian_trace_form_symmetric (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E'), nonzero_weight_existence_main_implication_chains_2] at h3
    rw [hermitian_trace_form_symmetric (((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • gamma_condition W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • gamma_condition W E), nR]
    rw [hermitian_trace_form_symmetric ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • gamma_condition W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • gamma_condition W E')) (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))] at h2
    exact cone_quadratic_inequality h1 h2 h3 h_block_one
  rw [Hp]
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  unfold fin_sum_inclusion at norm_sq_bound
  exact cone_contradiction_d_nonpositive dist_nonneg place_ideal norm_sq_bound

theorem cone_decomposition_family (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ support_interval p, A α 0 μ ≤ T)
    {F F' : saturation_set → σ → ZMod (p ^ n)} (hF : proper_analytic_action_data (pair_height_add F F')) :
    (cone_module_from_family S n A (fun ω => F ω + F' ω) ⊞₂ θ • gamma_condition W F') ⊞₂ T • gamma_condition W F =
      (cone_module_from_family S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • gamma_condition W F) ⊞₂
        (cone_module_from_family S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • gamma_condition W F') := by
  classical
  have block_determinant_construction : proper_analytic_action_data F := hF.comp (surjective_add_hom_is_measurable (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(x, 0), rfl⟩)
  have h_proper_action_6 : proper_analytic_action_data F' := hF.comp (surjective_add_hom_is_measurable (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(0, x), rfl⟩)
  have mem_g_inr : proper_analytic_action_data fun ω => sum_arrow_equiv_prod_arrow_manual_cone_evaluation_decomposition_3 (F ω, F' ω) := hF.comp (equiv_is_measurable sum_arrow_equiv_prod_arrow_manual_cone_evaluation_decomposition_3)
  have proper_analytic_action_5 : proper_analytic_action_data fun ω => pairwise_basis_sum_hom (F ω, F' ω) := hF.comp (equiv_is_measurable pairwise_basis_sum_hom)
  have twisted_action : proper_analytic_action_data fun ω => cone_pair_equiv (F ω, F' ω) := hF.comp (equiv_is_measurable cone_pair_equiv)
  have h_ae_linear : mutually_independent (fun α ω => (F ω α, F' ω α)) :=
    ((indep_pi_iff (E := fun α ω => (F ω α, F' ω α))).1 twisted_action).2
  obtain ⟨ℒ, convex_set_exists, hmem, hN, -⟩ := cone_orthogonal_decomposition_existence S mem_g_inr
  obtain ⟨ℒ', cone_decomp, tau_maps_into_o, hN', -⟩ := cone_orthogonal_decomposition_existence S proper_analytic_action_5
  have prob_indep_bound : ∀ α, proper_analytic_action_data fun ω => F ω α + F' ω α := fun α => cone_slice_preserves_relation mem_g_inr (Sum.inl α)
  have h_proper_analytic_action_5 : ∀ α, proper_analytic_action_data fun ω => F ω α := fun α => cone_slice_preserves_relation block_determinant_construction α
  have analytic_action : ∀ α, proper_analytic_action_data fun ω => F' ω α := fun α => cone_slice_preserves_relation h_proper_action_6 α
  have h_kernel_bound_4 : gamma_condition W F = span_of_finset_pairwise Finset.univ fun α => gamma_condition W fun ω => F ω α :=
    indep_conditional_expectation_factorization (e := fun α ω => F ω α) block_determinant_construction Finset.univ fun ω ω' => by simp [funext_iff]
  have w_kernel_quotient : gamma_condition W F' = span_of_finset_pairwise Finset.univ fun α => gamma_condition W fun ω => F' ω α :=
    indep_conditional_expectation_factorization (e := fun α ω => F' ω α) h_proper_action_6 Finset.univ fun ω ω' => by simp [funext_iff]
  have extended_sum_with_sigma : ∀ α, mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ∈ ℒ := fun α =>
    hmem (Sum.inl α) _ (cone_construction_forms_cone S (hA α))
  have h_aeval : ∀ α, θ • gamma_condition W (fun ω => F' ω α) ∈ ℒ := fun α =>
    convex_set_exists.smul θ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have map_ofReal_formula : ∀ α, mollifier_function_construction S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ∈ ℒ' := fun α =>
    tau_maps_into_o (Sum.inl α) _ (cone_construction_forms_cone S (cone_min_truncation (hA α) θ))
  have image_in_domain : ∀ α, T • gamma_condition W (fun ω => F ω α) ∈ ℒ' := fun α =>
    cone_decomp.smul T _ (tau_maps_into_o (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have weight_div_mul_left : ∀ α, mollifier_function_construction S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ∈ ℒ' := fun α =>
    tau_maps_into_o (Sum.inr α) _ (cone_construction_forms_cone S (cone_subtraction (hA α) θ))
  have h_scaled_in_l_prime : ∀ α, θ • gamma_condition W (fun ω => F' ω α) ∈ ℒ' := fun α =>
    cone_decomp.smul θ _ (tau_maps_into_o (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hL : ∀ α, (mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • gamma_condition W (fun ω => F' ω α)) ⊞₂
        T • gamma_condition W (fun ω => F ω α) =
      (mollifier_function_construction S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • gamma_condition W (fun ω => F ω α)) ⊞₂
        (mollifier_function_construction S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • gamma_condition W (fun ω => F' ω α)) := fun α =>
    interleave_map S (E := fun ω => F ω α) (E' := fun ω => F' ω α) (hA α) (hT α) (cone_pair_pointwise_preserves_relation hF α)
  have measurable_wrt_proof : ∀ α, measurable_wrt (fun ω => F ω α + F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ (· + ·) h.1 h.2
  have measurable_wrt_pair : ∀ α, measurable_wrt (fun ω => F ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1
  have h_measurable_pair : ∀ α, measurable_wrt (fun ω => F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hx : ∀ α, is_nonpositive_on_special_set (mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • gamma_condition W (fun ω => F' ω α)) ∧
      stabilizer_of_coloring (fun ω => (F ω α, F' ω α))
        (mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • gamma_condition W (fun ω => F' ω α)) := fun α =>
    ⟨(hN _ (convex_set_exists.box _ (extended_sum_with_sigma α) _ (h_aeval α))).1,
      (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.box _
        (stabilizer_of_coloring.mono ((cone_construction_is_cone S (hA α)).eqv.span_implies (prob_indep_bound α)) (measurable_wrt_proof α)) _
        ((fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul θ _
          (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (analytic_action α).1) (h_measurable_pair α)))⟩
  have hV : ∀ α, is_nonpositive_on_special_set (T • gamma_condition W (fun ω => F ω α)) ∧ stabilizer_of_coloring (fun ω => (F ω α, F' ω α)) (T • gamma_condition W (fun ω => F ω α)) :=
    fun α => ⟨(loc_implies_of_construction (h_proper_analytic_action_5 α).1).smul T,
      (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul T _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (h_proper_analytic_action_5 α).1) (measurable_wrt_pair α))⟩
  have hs : ∀ α, is_nonpositive_on_special_set ((mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • gamma_condition W (fun ω => F' ω α)) ⊞₂
      T • gamma_condition W (fun ω => F ω α)) := fun α => by
    rw [hL α]
    exact (hN' _ (cone_decomp.box _ (cone_decomp.box _ (map_ofReal_formula α) _ (image_in_domain α)) _ (cone_decomp.box _ (weight_div_mul_left α) _ (h_scaled_in_l_prime α)))).1
  have zero_t := sum_smul_distrib h_ae_linear hx hV hs 1
  simp only [one_smul] at zero_t
  have h_computable_exp : (cone_module_from_family S n A (fun ω => F ω + F' ω) ⊞₂ θ • gamma_condition W F') ⊞₂ T • gamma_condition W F =
      span_of_finset_pairwise Finset.univ fun α => (mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • gamma_condition W (fun ω => F' ω α)) ⊞₂
        T • gamma_condition W (fun ω => F ω α) := by
    rw [← zero_t, h_kernel_bound_4, w_kernel_quotient, scalar_mul_diameter, scalar_mul_diameter]
    congr 1
    exact (convex_set_exists.finset_sum_distributes_over_binary_op (u := fun α => mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α))
      (v := fun α => θ • gamma_condition W (fun ω => F' ω α)) (fun α _ => extended_sum_with_sigma α) (fun α _ => h_aeval α)).symm
  have h_computable_2 : (cone_module_from_family S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • gamma_condition W F) ⊞₂
        (cone_module_from_family S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • gamma_condition W F') =
      span_of_finset_pairwise Finset.univ fun α =>
        (mollifier_function_construction S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • gamma_condition W (fun ω => F ω α)) ⊞₂
          (mollifier_function_construction S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • gamma_condition W (fun ω => F' ω α)) := by
    rw [h_kernel_bound_4, w_kernel_quotient, scalar_mul_diameter, scalar_mul_diameter]
    simp only [cone_module_from_family]
    rw [← cone_decomp.finset_sum_distributes_over_binary_op (u := fun α => mollifier_function_construction S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α))
        (v := fun α => T • gamma_condition W (fun ω => F ω α)) (fun α _ => map_ofReal_formula α) (fun α _ => image_in_domain α),
      ← cone_decomp.finset_sum_distributes_over_binary_op (u := fun α => mollifier_function_construction S n (fun i μ => A α i μ - θ) (fun ω => F' ω α))
        (v := fun α => θ • gamma_condition W (fun ω => F' ω α)) (fun α _ => weight_div_mul_left α) (fun α _ => h_scaled_in_l_prime α),
      ← cone_decomp.finset_sum_distributes_over_binary_op (fun α _ => cone_decomp.box _ (map_ofReal_formula α) _ (image_in_domain α)) (fun α _ => cone_decomp.box _ (weight_div_mul_left α) _ (h_scaled_in_l_prime α))]
  rw [h_computable_exp, h_computable_2]
  exact finite_sum_congruence_scaled_grid_lattice_3 fun α _ => hL α

end additive_combinatorics_sieve.Cone
