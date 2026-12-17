module
public import Proofs.truncated_set_measure
public import Proofs.digit_expansion_filter
public import Proofs.equidistribution_independence
import Proofs.independence_factorization
import Proofs.inner_product_sum_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : product_finite_type → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}


private theorem cone_pairwise_distance_bound {E E' : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E E')) :
    uniform_random_variable (shifted_pair (fun ω => E ω + E' ω) E') ∧ uniform_random_variable (shifted_pair E fun ω => -(E ω + E' ω)) := by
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
    cross_sum_p_adic p n (fun i μ => min (a i μ) θ) (fun i μ => a i μ - θ) =
      (θ : ℝ) * top_val p n (fun i μ => a i μ - θ) := by
  simp only [cross_sum_p_adic, top_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller, entropy_decomposition_determinant.module_map_teichmuller.integral_single]
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator]
  split_ifs
  · rcases le_total (a i μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · simp [min_eq_right h]
  · simp

omit [W.IsDense] in
private theorem cone_weight_negation_identity (E E' : product_finite_type → ZMod (p ^ n)) :
    kernel_quotient_path_construction W (fun ω => E ω + -(E ω + E' ω)) = kernel_quotient_path_construction W E' := by
  have h : (fun ω => E ω + -(E ω + E' ω)) = fun ω => -E' ω := funext fun ω => by abel
  rw [h]
  exact W_eq_of_mutual_equiv (fun ω ω' hω => by simp [hω]) (fun ω ω' hω => by simpa using hω)

private theorem sum_constant_over_fintype {A B C derivation_structure_standard_etale_charts nested_aeval_evaluation_map gy height_max_height_cardinality_instances my f f' t u : ℝ} (h1 : A + t * (height_max_height_cardinality_instances + t * f) ≤ B)
    (h2 : nested_aeval_evaluation_map + t * height_max_height_cardinality_instances + (u ^ 2 * f' + u * my) + C ≤ A) (h3 : u * my + derivation_structure_standard_etale_charts ≤ C) (h4 : gy ≤ derivation_structure_standard_etale_charts) :
    nested_aeval_evaluation_map + t ^ 2 * f + 2 * t * height_max_height_cardinality_instances + (gy + u ^ 2 * f' + 2 * u * my) ≤ B := by
  nlinarith

private theorem cone_contradiction_d_nonpositive {l r d : ℝ} (_hd : 0 ≤ d) (h1 : l ≤ r) (h2 : r ≤ (l + r - d ^ 2) / 2) : d ≤ 0 := by
  nlinarith

private theorem cone_orthogonal_decomposition_existence {τ : Type} [Fintype τ] [DecidableEq τ] {G : product_finite_type → τ → ZMod (p ^ n)} (hG : uniform_random_variable G) :
    ∃ ℒ : Set W.M.F, convex_hull_like_set ℒ ∧ (∀ α x, Cone (S.def_dense_subspace_set n (fun ω => G ω α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, is_nonpositive_on_special_set x ∧ stabilizer_of_coloring G x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.def_dense_subspace_set n (fun ω => G ω α)) x → Cone (S.def_dense_subspace_set n (fun ω => G ω α')) x' →
        inner_product_form x x' = 0 :=
  S.existence_orthogonal_cone_family (E := fun α ω => G ω α) hG

omit [W.IsDense] in
private theorem independent_projection_outer_measure_and_shift_bounds {τ : Type} [Fintype τ] [DecidableEq τ] {G : product_finite_type → τ → ZMod (p ^ n)} (hG : uniform_random_variable G)
    (α : τ) : uniform_random_variable fun ω => G ω α :=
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
private theorem cone_pair_pointwise_preserves_relation {E E' : product_finite_type → σ → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair E E')) (α : σ) :
    uniform_random_variable (shifted_pair (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

theorem cone_decomposition_fixed (ha : decreasing_truncated_sequence_prop n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ open_interval_one_to_p p, a 0 μ ≤ T) {E' : product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable (shifted_pair E E')) :
    (mollifier_function_construction S n a (fun ω => E ω + E' ω) ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂ T • kernel_quotient_path_construction W E =
      (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂
        (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E') := by
  obtain ⟨hpX, h_prime_contains⟩ := cone_pairwise_distance_bound hE
  have h_cone_truncation := cone_min_truncation ha θ
  have h_cone_subtraction := cone_subtraction ha θ
  have sub_zero_one : uniform_random_variable E := hE.fst_2
  have h_indep_surj : uniform_random_variable E' := hE.snd
  have prob_indep_bound_2 : uniform_random_variable (fun ω => E ω + E' ω) := hpX.fst_2
  have h_indep_31 : Indep E E' := hE.indep_2
  have h_indep_pair_30 : Indep (fun ω => E ω + E' ω) E' := hpX.indep_2
  have h_finite_place_log : is_nonpositive_on_special_set (kernel_quotient_path_construction W E) := loc_implies_of_construction sub_zero_one.1
  have main_upper_bound_expression : stabilizer_of_coloring E (kernel_quotient_path_construction W E) := W_Z_satisfies_predicate sub_zero_one.1
  have h_norm_sq_bound_2 : is_nonpositive_on_special_set (kernel_quotient_path_construction W E') := loc_implies_of_construction h_indep_surj.1
  have h_prob_indep_6 : stabilizer_of_coloring E' (kernel_quotient_path_construction W E') := W_Z_satisfies_predicate h_indep_surj.1
  have variable_in_iterated_poly_has_degree_one := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (fun ω => E ω + E' ω)
  have pi_form_sum := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) E
  have h_pi_form_sum_2 := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) E'
  have h_stabilizer_fixed_point_3 : stabilizer_of_coloring E (T • kernel_quotient_path_construction W E) := pi_form_sum.1.smul T _ main_upper_bound_expression
  have h_stabilizer_closed_2 : stabilizer_of_coloring E' (θ • kernel_quotient_path_construction W E') := h_pi_form_sum_2.1.smul θ _ h_prob_indep_6
  have hxE := And.intro ((cone_construction_is_cone S h_cone_truncation).apply_satisfies E sub_zero_one) ((cone_construction_is_cone S h_cone_truncation).eqv.span_implies sub_zero_one)
  have x_eq_phi_zero := And.intro ((cone_construction_is_cone S h_cone_truncation).apply_satisfies _ prob_indep_bound_2) ((cone_construction_is_cone S h_cone_truncation).eqv.span_implies prob_indep_bound_2)
  have h_dist := And.intro ((cone_construction_is_cone S h_cone_subtraction).apply_satisfies _ prob_indep_bound_2) ((cone_construction_is_cone S h_cone_subtraction).eqv.span_implies prob_indep_bound_2)
  have truncated_gauge_approx := And.intro ((cone_construction_is_cone S h_cone_subtraction).apply_satisfies E' h_indep_surj) ((cone_construction_is_cone S h_cone_subtraction).eqv.span_implies h_indep_surj)
  have coeff_abs_le_x : is_nonpositive_on_special_set (mollifier_function_construction S n a fun ω => E ω + E' ω) := (cone_construction_is_cone S ha).apply_satisfies _ prob_indep_bound_2
  have monomial_basis_function : entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E) (kernel_quotient_path_construction W E) := entropy_decomposition_determinant.module_map_teichmuller.Cone.gen (Or.inr (Or.inr rfl))
  have cone_instance : entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E') (kernel_quotient_path_construction W E') := entropy_decomposition_determinant.module_map_teichmuller.Cone.gen (Or.inr (Or.inr rfl))
  have h_cone_nonempty_3 := (S.cone_nonempty_and_members_in_E sub_zero_one).2 _ (entropy_decomposition_determinant.module_map_teichmuller.Cone.box (cone_construction_forms_cone S h_cone_truncation) (entropy_decomposition_determinant.module_map_teichmuller.Cone.smul T monomial_basis_function))
  have h_cone_nonempty_2 := (S.cone_nonempty_and_members_in_E sub_zero_one).2 _
    (entropy_decomposition_determinant.module_map_teichmuller.Cone.box (entropy_decomposition_determinant.module_map_teichmuller.Cone.box (cone_construction_forms_cone S h_cone_truncation) (entropy_decomposition_determinant.module_map_teichmuller.Cone.smul T monomial_basis_function)) (cone_construction_forms_cone S h_cone_truncation))
  have cone_properties := (S.cone_nonempty_and_members_in_E h_indep_surj).2 _
    (entropy_decomposition_determinant.module_map_teichmuller.Cone.box (cone_construction_forms_cone S h_cone_subtraction (E := E')) (entropy_decomposition_determinant.module_map_teichmuller.Cone.smul θ cone_instance))
  have product_term_definition : mollifier_function_construction S n a (fun ω => E ω + E' ω) =
      mollifier_function_construction S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂
        mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := cone_construction_additive S h_cone_truncation h_cone_subtraction prob_indep_bound_2
    rwa [cone_min_plus_sub_decomposition] at h
  have zmod_two : mollifier_function_construction S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂ θ • kernel_quotient_path_construction W E' =
      mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E' :=
    cone_independent_shift_invariance S id h_cone_truncation (fun μ _ => min_le_right _ _) sub_zero_one h_indep_31
  have parameter_bundle_sections : mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • kernel_quotient_path_construction W E =
      mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ T • kernel_quotient_path_construction W E := by
    have h := cone_independent_shift_invariance S id h_cone_subtraction (ϱ := T) (fun μ hμ => tsub_le_self.trans (hT μ hμ)) h_indep_surj h_indep_31.symm
    have hX : (fun ω => E' ω + id (E ω)) = fun ω => E ω + E' ω := funext fun ω => add_comm _ _
    rwa [hX] at h
  have coordinate_projection_convergence : preserves_truncation E (mollifier_function_construction S n a (fun ω => E ω + E' ω) ⊞₂ θ • kernel_quotient_path_construction W E') =
      mollifier_function_construction S n (fun i μ => min (a i μ) θ) E := by
    have h := equiv_map_expansion (W := W) (cone_construction_is_cone S ha).eqv θ h_prime_contains
    rw [truncated_set_equality S ha θ sub_zero_one, cone_negation_invariance S ha prob_indep_bound_2, cone_weight_negation_identity] at h
    exact h.symm
  have compactness_and_coefficient_bounds : inner_product_form (mollifier_function_construction S n a (fun ω => E ω + E' ω) ⊞₂ θ • kernel_quotient_path_construction W E') (kernel_quotient_path_construction W E) ≤
      inner_product_form (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) (kernel_quotient_path_construction W E) := by
    rw [← coordinate_projection_convergence]
    exact (projection_properties_probabilistic_independence_bounds_3 pi_form_sum.1 pi_form_sum.2 _).2.2.1 _ main_upper_bound_expression
  have Hp : mollifier_function_construction S n a (fun ω => E ω + E' ω) ⊞₂ θ • kernel_quotient_path_construction W E' =
      (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂
        mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := (pythagorean_indep_families h_indep_pair_30 x_eq_phi_zero.1 h_dist.1 (by rw [← product_term_definition]; exact coeff_abs_le_x) x_eq_phi_zero.2 h_dist.2 h_stabilizer_closed_2 h_pi_form_sum_2.1.zero).2.2
    rw [op_zero_right, op_zero_right] at h
    rw [product_term_definition, ← h, zmod_two]
  have group_local_satisfiability : (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂
        (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E') =
      (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂
        (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • kernel_quotient_path_construction W E) := by
    have h := (pythagorean_indep_families h_indep_31 hxE.1 (h_finite_place_log.smul T) h_cone_nonempty_3.1 hxE.2 h_stabilizer_fixed_point_3 h_stabilizer_closed_2 truncated_gauge_approx.2).2.2
    rw [op_commutativity (mollifier_function_construction S n (fun i μ => a i μ - θ) E'), ← h, op_commutativity (T • kernel_quotient_path_construction W E), parameter_bundle_sections]

  have h_cone_nonempty_4 := (S.cone_nonempty_and_members_in_E sub_zero_one).1
  have cone_nonempty_x := (S.cone_nonempty_and_members_in_E h_indep_surj).1
  have mollifier_in_cone : mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E) z} := cone_construction_forms_cone S h_cone_truncation
  have h_cone_smul : T • kernel_quotient_path_construction W E ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E) z} := entropy_decomposition_determinant.module_map_teichmuller.Cone.smul T monomial_basis_function
  have mF : kernel_quotient_path_construction W E ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E) z} := monomial_basis_function
  have mollifier_in_cone_2 : mollifier_function_construction S n (fun i μ => a i μ - θ) E' ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E') z} := cone_construction_forms_cone S h_cone_subtraction (E := E')
  have h_cone_mem : θ • kernel_quotient_path_construction W E' ∈ {z | entropy_decomposition_determinant.module_map_teichmuller.Cone (S.def_dense_subspace_set n E') z} := entropy_decomposition_determinant.module_map_teichmuller.Cone.smul θ cone_instance
  have e1 : norm_from_origin (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) ^ 2 = cross_sum_p_adic p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) := by rw [← norm_sq_eq_sq_norm, cone_inner_product_formula S h_cone_truncation h_cone_truncation sub_zero_one]
  have e2 : norm_from_origin (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = cross_sum_p_adic p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← norm_sq_eq_sq_norm, cone_inner_product_formula S h_cone_subtraction h_cone_subtraction prob_indep_bound_2]
  have finrank_dual_sum : norm_from_origin (mollifier_function_construction S n (fun i μ => a i μ - θ) E') ^ 2 = cross_sum_p_adic p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← norm_sq_eq_sq_norm, cone_inner_product_formula S h_cone_subtraction h_cone_subtraction h_indep_surj]
  have eval_rename_sum_inr_eq_aeval_map : inner_product_form (kernel_quotient_path_construction W E) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) = top_val p n (fun i μ => min (a i μ) θ) := cone_inner_product_with_W S h_cone_truncation sub_zero_one
  have bounded_rational_projection_from_linear_map : inner_product_form (kernel_quotient_path_construction W E') (mollifier_function_construction S n (fun i μ => a i μ - θ) E') = top_val p n (fun i μ => a i μ - θ) := cone_inner_product_with_W S h_cone_subtraction h_indep_surj
  have bounded_height_and_index_main_implication : inner_product_form (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) (kernel_quotient_path_construction W E') = 0 := by
    simpa using modular_pair_constructions.indep_add_left_cancels h_indep_31 hxE.1 hxE.2 h_pi_form_sum_2.1.zero h_prob_indep_6
  have nonzero_weight_existence_main_implication_chains_2 : inner_product_form (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) = (θ : ℝ) * top_val p n (fun i μ => a i μ - θ) := by
    rw [← zmod_two, op_commutativity, modular_pair_constructions.indep_add_left_cancels h_indep_pair_30.symm (h_norm_sq_bound_2.smul θ) h_stabilizer_closed_2 x_eq_phi_zero.2 h_dist.2, cone_inner_product_formula S h_cone_truncation h_cone_subtraction prob_indep_bound_2,
      cone_pairing_min_sub_scaling]
  have h_weight : inner_product_form (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E') = 0 := by
    simpa using modular_pair_constructions.indep_add_left_cancels h_indep_31 h_cone_nonempty_3.1 h_cone_nonempty_3.2 h_pi_form_sum_2.1.zero cone_properties.2
  have opaque_ten_hypothesis_implication_chain : inner_product_form ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') = inner_product_form (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) + inner_product_form (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E') (θ • kernel_quotient_path_construction W E') :=
    (pythagorean_indep_families h_indep_31 h_cone_nonempty_3.1 hxE.1 h_cone_nonempty_2.1 h_cone_nonempty_3.2 hxE.2 cone_properties.2 h_stabilizer_closed_2).2.1
  have bilinear_vanishing_main_implication : inner_product_form (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E) = cross_sum_p_adic p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) * top_val p n (fun i μ => min (a i μ) θ) := by
    rw [inner_symm_normed_cone_structure, h_cone_nonempty_4.add _ mollifier_in_cone _ h_cone_smul _ mollifier_in_cone, norm_sq_eq_sq_norm, e1, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure, eval_rename_sum_inr_eq_aeval_map]
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : inner_product_form (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E') (θ • kernel_quotient_path_construction W E') = (θ : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E') ^ 2 + (θ : ℝ) * top_val p n (fun i μ => a i μ - θ) := by
    rw [inner_symm_normed_cone_structure, cone_nonempty_x.add _ mollifier_in_cone_2 _ h_cone_mem _ h_cone_mem, inner_smul_left_nnreal, bounded_rational_projection_from_linear_map, smul_invariant_dist, norm_sq_eq_sq_norm]
    ring
  have h_block_one : cross_sum_p_adic p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) ≤ inner_product_form (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • kernel_quotient_path_construction W E) := by
    have h1 := additive_pairing (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • kernel_quotient_path_construction W E)
    have h2 : 0 ≤ inner_product_form (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • kernel_quotient_path_construction W E) := by
      rw [inner_smul_right_normed_cone_structure]
      exact mul_nonneg T.2 (S_P_pos S h_cone_subtraction prob_indep_bound_2 (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer main_upper_bound_expression sub_zero_one.1))
    rw [norm_sq_eq_sq_norm, e2] at h1
    linarith
  have h_off_diag_zero_2 : inner_product_form ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) (kernel_quotient_path_construction W E) = top_val p n (fun i μ => min (a i μ) θ) + (T : ℝ) * norm_from_origin (kernel_quotient_path_construction W E) ^ 2 := by
    rw [op_commutativity, modular_pair_constructions.indep_add_left_cancels h_indep_31.symm cone_properties.1 cone_properties.2 h_cone_nonempty_3.2 main_upper_bound_expression, inner_symm_normed_cone_structure, h_cone_nonempty_4.add _ mollifier_in_cone _ h_cone_smul _ mF, eval_rename_sum_inr_eq_aeval_map,
      inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm]
  have n1 : norm_from_origin (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ^ 2 = cross_sum_p_adic p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E) ^ 2 + 2 * (T : ℝ) * top_val p n (fun i μ => min (a i μ) θ) := by
    rw [norm_sq_expansion, e1, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure, eval_rename_sum_inr_eq_aeval_map]
    ring
  have composite_ceil : norm_from_origin (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E') ^ 2 = cross_sum_p_adic p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E') ^ 2 + 2 * (θ : ℝ) * top_val p n (fun i μ => a i μ - θ) := by
    rw [norm_sq_expansion, finrank_dual_sum, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure, bounded_rational_projection_from_linear_map]
    ring
  have nR : norm_from_origin ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) ^ 2 = cross_sum_p_adic p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E) ^ 2 + 2 * (T : ℝ) * top_val p n (fun i μ => min (a i μ) θ) +
      (cross_sum_p_adic p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E') ^ 2 + 2 * (θ : ℝ) * top_val p n (fun i μ => a i μ - θ)) := by
    rw [norm_sq_expansion, n1, composite_ceil, h_weight]
    ring
  have square_cubic_bound : norm_from_origin (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ^ 2 = cross_sum_p_adic p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E') ^ 2 := by
    rw [norm_sq_expansion, e1, norm_smul_nnreal, inner_smul_right_normed_cone_structure, bounded_height_and_index_main_implication]
    ring
  have degree_triple : norm_from_origin ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = cross_sum_p_adic p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction W E') ^ 2 + cross_sum_p_adic p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + 2 * ((θ : ℝ) * top_val p n (fun i μ => a i μ - θ)) := by
    rw [norm_sq_expansion, square_cubic_bound, e2, nonzero_weight_existence_main_implication_chains_2]
  have h_inner_product_bound_5 : inner_product_form ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (kernel_quotient_path_construction W E) ≤ top_val p n (fun i μ => min (a i μ) θ) := by
    rw [← Hp]
    exact compactness_and_coefficient_bounds.trans (by rw [inner_symm_normed_cone_structure, eval_rename_sum_inr_eq_aeval_map])
  have place_ideal : norm_from_origin (((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • kernel_quotient_path_construction W E) ^ 2 ≤ norm_from_origin ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) ^ 2 := by
    rw [norm_sq_expansion, degree_triple, norm_smul_nnreal, inner_smul_right_normed_cone_structure, nR]
    nlinarith [mul_le_mul_of_nonneg_left h_inner_product_bound_5 T.2]
  have norm_sq_bound : norm_from_origin ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) ^ 2 ≤ inner_product_form (((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • kernel_quotient_path_construction W E) ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) := by
    have h1 := additive_pairing ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • kernel_quotient_path_construction W E)
    have h2 := additive_pairing ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))
    have h3 := additive_pairing (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • kernel_quotient_path_construction W E)
    rw [← group_local_satisfiability] at h3
    rw [inner_smul_right_normed_cone_structure, h_off_diag_zero_2] at h1
    rw [opaque_ten_hypothesis_implication_chain, bilinear_vanishing_main_implication, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant] at h2
    rw [inner_symm_normed_cone_structure (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E'), nonzero_weight_existence_main_implication_chains_2] at h3
    rw [inner_symm_normed_cone_structure (((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • kernel_quotient_path_construction W E') ⊞₂ mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • kernel_quotient_path_construction W E), nR]
    rw [inner_symm_normed_cone_structure ((mollifier_function_construction S n (fun i μ => min (a i μ) θ) E ⊞₂ T • kernel_quotient_path_construction W E) ⊞₂ (mollifier_function_construction S n (fun i μ => a i μ - θ) E' ⊞₂ θ • kernel_quotient_path_construction W E')) (mollifier_function_construction S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))] at h2
    exact sum_constant_over_fintype h1 h2 h3 h_block_one
  rw [Hp]
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  unfold inner_product_form at norm_sq_bound
  exact cone_contradiction_d_nonpositive dist_nonneg place_ideal norm_sq_bound

theorem cone_decomposition_family (hA : ∀ α, decreasing_truncated_sequence_prop n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ open_interval_one_to_p p, A α 0 μ ≤ T)
    {F F' : product_finite_type → σ → ZMod (p ^ n)} (hF : uniform_random_variable (shifted_pair F F')) :
    (cone_module_from_family S n A (fun ω => F ω + F' ω) ⊞₂ θ • kernel_quotient_path_construction W F') ⊞₂ T • kernel_quotient_path_construction W F =
      (cone_module_from_family S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • kernel_quotient_path_construction W F) ⊞₂
        (cone_module_from_family S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • kernel_quotient_path_construction W F') := by
  classical
  have block_determinant_construction : uniform_random_variable F := hF.comp (surjective_add_hom_is_measurable (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(x, 0), rfl⟩)
  have h_proper_action_17 : uniform_random_variable F' := hF.comp (surjective_add_hom_is_measurable (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(0, x), rfl⟩)
  have mem_g_inr : uniform_random_variable fun ω => sum_arrow_equiv_prod_arrow_manual_cone_evaluation_decomposition_3 (F ω, F' ω) := hF.comp (equiv_is_valid sum_arrow_equiv_prod_arrow_manual_cone_evaluation_decomposition_3)
  have proper_analytic_action_10 : uniform_random_variable fun ω => pairwise_basis_sum_hom (F ω, F' ω) := hF.comp (equiv_is_valid pairwise_basis_sum_hom)
  have twisted_action : uniform_random_variable fun ω => cone_pair_equiv (F ω, F' ω) := hF.comp (equiv_is_valid cone_pair_equiv)
  have h_ae_linear : mutually_independent (fun α ω => (F ω α, F' ω α)) :=
    ((indep_pi_iff (E := fun α ω => (F ω α, F' ω α))).1 twisted_action).2
  obtain ⟨ℒ, convex_set_exists, hmem, hN, -⟩ := cone_orthogonal_decomposition_existence S mem_g_inr
  obtain ⟨ℒ', cone_decomp, tau_maps_into_o, hN', -⟩ := cone_orthogonal_decomposition_existence S proper_analytic_action_10
  have prob_indep_bound_2 : ∀ α, uniform_random_variable fun ω => F ω α + F' ω α := fun α => independent_projection_outer_measure_and_shift_bounds mem_g_inr (Sum.inl α)
  have h_proper_analytic_action_8 : ∀ α, uniform_random_variable fun ω => F ω α := fun α => independent_projection_outer_measure_and_shift_bounds block_determinant_construction α
  have analytic_action : ∀ α, uniform_random_variable fun ω => F' ω α := fun α => independent_projection_outer_measure_and_shift_bounds h_proper_action_17 α
  have h_kernel_bound_2 : kernel_quotient_path_construction W F = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction W fun ω => F ω α :=
    indep_conditional_expectation_factorization (e := fun α ω => F ω α) block_determinant_construction Finset.univ fun ω ω' => by simp [funext_iff]
  have w_kernel_quotient : kernel_quotient_path_construction W F' = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction W fun ω => F' ω α :=
    indep_conditional_expectation_factorization (e := fun α ω => F' ω α) h_proper_action_17 Finset.univ fun ω ω' => by simp [funext_iff]
  have extended_sum_with_sigma : ∀ α, mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ∈ ℒ := fun α =>
    hmem (Sum.inl α) _ (cone_construction_forms_cone S (hA α))
  have h_aeval : ∀ α, θ • kernel_quotient_path_construction W (fun ω => F' ω α) ∈ ℒ := fun α =>
    convex_set_exists.smul θ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have int_matrix_to_complex_matrix : ∀ α, mollifier_function_construction S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ∈ ℒ' := fun α =>
    tau_maps_into_o (Sum.inl α) _ (cone_construction_forms_cone S (cone_min_truncation (hA α) θ))
  have image_in_domain : ∀ α, T • kernel_quotient_path_construction W (fun ω => F ω α) ∈ ℒ' := fun α =>
    cone_decomp.smul T _ (tau_maps_into_o (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have convolution_shift_identity_witt_vector_measure : ∀ α, mollifier_function_construction S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ∈ ℒ' := fun α =>
    tau_maps_into_o (Sum.inr α) _ (cone_construction_forms_cone S (cone_subtraction (hA α) θ))
  have h_scaled_in_l_prime : ∀ α, θ • kernel_quotient_path_construction W (fun ω => F' ω α) ∈ ℒ' := fun α =>
    cone_decomp.smul θ _ (tau_maps_into_o (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hL : ∀ α, (mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • kernel_quotient_path_construction W (fun ω => F' ω α)) ⊞₂
        T • kernel_quotient_path_construction W (fun ω => F ω α) =
      (mollifier_function_construction S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • kernel_quotient_path_construction W (fun ω => F ω α)) ⊞₂
        (mollifier_function_construction S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • kernel_quotient_path_construction W (fun ω => F' ω α)) := fun α =>
    cone_decomposition_fixed S (E := fun ω => F ω α) (E' := fun ω => F' ω α) (hA α) (hT α) (cone_pair_pointwise_preserves_relation hF α)
  have measurable_wrt_proof : ∀ α, measurable_wrt (fun ω => F ω α + F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ (· + ·) h.1 h.2
  have measurable_wrt_pair : ∀ α, measurable_wrt (fun ω => F ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1
  have h_measurable_pair : ∀ α, measurable_wrt (fun ω => F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hx : ∀ α, is_nonpositive_on_special_set (mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • kernel_quotient_path_construction W (fun ω => F' ω α)) ∧
      stabilizer_of_coloring (fun ω => (F ω α, F' ω α))
        (mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • kernel_quotient_path_construction W (fun ω => F' ω α)) := fun α =>
    ⟨(hN _ (convex_set_exists.box _ (extended_sum_with_sigma α) _ (h_aeval α))).1,
      (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.box _
        (stabilizer_of_coloring.mono ((cone_construction_is_cone S (hA α)).eqv.span_implies (prob_indep_bound_2 α)) (measurable_wrt_proof α)) _
        ((fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul θ _
          (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (analytic_action α).1) (h_measurable_pair α)))⟩
  have hV : ∀ α, is_nonpositive_on_special_set (T • kernel_quotient_path_construction W (fun ω => F ω α)) ∧ stabilizer_of_coloring (fun ω => (F ω α, F' ω α)) (T • kernel_quotient_path_construction W (fun ω => F ω α)) :=
    fun α => ⟨(loc_implies_of_construction (h_proper_analytic_action_8 α).1).smul T,
      (fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul T _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (h_proper_analytic_action_8 α).1) (measurable_wrt_pair α))⟩
  have hs : ∀ α, is_nonpositive_on_special_set ((mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • kernel_quotient_path_construction W (fun ω => F' ω α)) ⊞₂
      T • kernel_quotient_path_construction W (fun ω => F ω α)) := fun α => by
    rw [hL α]
    exact (hN' _ (cone_decomp.box _ (cone_decomp.box _ (int_matrix_to_complex_matrix α) _ (image_in_domain α)) _ (cone_decomp.box _ (convolution_shift_identity_witt_vector_measure α) _ (h_scaled_in_l_prime α)))).1
  have upper_set := sum_smul_distrib h_ae_linear hx hV hs 1
  simp only [one_smul] at upper_set
  have h_computable_exp : (cone_module_from_family S n A (fun ω => F ω + F' ω) ⊞₂ θ • kernel_quotient_path_construction W F') ⊞₂ T • kernel_quotient_path_construction W F =
      span_of_finset_pairwise Finset.univ fun α => (mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • kernel_quotient_path_construction W (fun ω => F' ω α)) ⊞₂
        T • kernel_quotient_path_construction W (fun ω => F ω α) := by
    rw [← upper_set, h_kernel_bound_2, w_kernel_quotient, scalar_mul_sum_commutes, scalar_mul_sum_commutes]
    congr 1
    exact (convex_set_exists.finset_sum_distributes (u := fun α => mollifier_function_construction S n (A α) (fun ω => F ω α + F' ω α))
      (v := fun α => θ • kernel_quotient_path_construction W (fun ω => F' ω α)) (fun α _ => extended_sum_with_sigma α) (fun α _ => h_aeval α)).symm
  have h_computable : (cone_module_from_family S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • kernel_quotient_path_construction W F) ⊞₂
        (cone_module_from_family S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • kernel_quotient_path_construction W F') =
      span_of_finset_pairwise Finset.univ fun α =>
        (mollifier_function_construction S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • kernel_quotient_path_construction W (fun ω => F ω α)) ⊞₂
          (mollifier_function_construction S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • kernel_quotient_path_construction W (fun ω => F' ω α)) := by
    rw [h_kernel_bound_2, w_kernel_quotient, scalar_mul_sum_commutes, scalar_mul_sum_commutes]
    simp only [cone_module_from_family]
    rw [← cone_decomp.finset_sum_distributes (u := fun α => mollifier_function_construction S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α))
        (v := fun α => T • kernel_quotient_path_construction W (fun ω => F ω α)) (fun α _ => int_matrix_to_complex_matrix α) (fun α _ => image_in_domain α),
      ← cone_decomp.finset_sum_distributes (u := fun α => mollifier_function_construction S n (fun i μ => A α i μ - θ) (fun ω => F' ω α))
        (v := fun α => θ • kernel_quotient_path_construction W (fun ω => F' ω α)) (fun α _ => convolution_shift_identity_witt_vector_measure α) (fun α _ => h_scaled_in_l_prime α),
      ← cone_decomp.finset_sum_distributes (fun α _ => cone_decomp.box _ (int_matrix_to_complex_matrix α) _ (image_in_domain α)) (fun α _ => cone_decomp.box _ (convolution_shift_identity_witt_vector_measure α) _ (h_scaled_in_l_prime α))]
  rw [h_computable_exp, h_computable]
  exact finset_sum_congr_modular_pair_constructions fun α _ => hL α

end additive_combinatorics_sieve.Cone
