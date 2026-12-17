module

public import Proofs.inner_product_sum_bounds

public import Proofs.weighted_sum_relations

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

private theorem eval_nonzero_on_onepoint (v : OnePoint (ZMod p)) : one_point_linear_evaluation p (e p 0) (e p 1) v ≠ 0 := by
  intro h
  induction v using OnePoint.rec <;> simpa [one_point_linear_evaluation, e] using congrArg (fun f : finsupp_zmod_p p => (f 0, f 1)) h

private theorem equals_of (v : OnePoint (ZMod p)) : one_point_linear_combo (submodule_x p (.refl ℕ) (e p 0))
    (submodule_x p (.refl ℕ) (e p 1)) v = submodule_x p (.refl ℕ) (one_point_linear_evaluation p (e p 0) (e p 1) v) := by
  induction v using OnePoint.rec <;> funext ω <;> simp [one_point_linear_combo, one_point_linear_evaluation, binary_form_additive, eval_smul_probabilistic_independence_bounds_3]

omit [W.IsDense] in
private theorem exists_scalar_factor_for_D_evaluation (D : dense_data_structure W) {a b : product_finite_type → ZMod p} (h : uniform_random_variable (shifted_pair a b)) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, ∀ γ, measurable_bdd_above_on_Ico p γ → ∀ v, D.filter_set_def γ (one_point_linear_combo a b v) =
      g • (D.B (.refl ℕ)).F γ (one_point_linear_evaluation p (e p 0) (e p 1) v) := by
  have h0 := dense_module_embedding.indep_pair_uniform (ι := .refl ℕ) (dense_module_embedding.basis_elements_lin_indep (p := p))
  obtain ⟨g, ha, hb⟩ :=
    independent_family_measure.conj_pair_local h0.1 h.1 (independent_family_measure.independent_implies_2 h0 h)
  refine ⟨g, fun γ hγ v => ?_⟩
  rw [D.link _ _ _ hγ (eval_nonzero_on_onepoint v),
    D.eqv γ hγ g _ (dense_module_embedding.nonzero_embedded_is_nonzero (eval_nonzero_on_onepoint v)), ← equals_of v, ← ha, ← hb]
  induction v using OnePoint.rec <;> rfl

private theorem B_map_well_defined (D : dense_data_structure W) {u : W.M.F} (hu : global_stabilizer u) :
    (D.B (.refl ℕ)).is_orthogonal_to_span u := by
  refine (D.B _).nonneg_inner_product_implies_orthogonal (fun d hd => ?_) fun φ hφ => ?_
  · have hf := dense_module_embedding.nonzero_embedded_is_nonzero (ι := .refl ℕ) hd
    rw [D.link _ 1 d dense_module_embedding.one_is_unit_mod_p hd, inner_symm_normed_cone_structure, ((D.output_satisfies dense_module_embedding.one_is_unit_mod_p).apply_satisfies _ hf).inner_normed_atom_zero
      (((D.eqv 1 dense_module_embedding.one_is_unit_mod_p).span_implies hf).field_ext_property_implies hf.1) hu]
  · obtain ⟨n, hn⟩ := (dense_module_embedding.eventually_range hφ).exists
    rw [show (D.B _).H 1 φ = dense_module_embedding.build_module_element W (.refl ℕ) (Finset.range n) φ from
      D.support_truncation _ φ n (dense_module_embedding.vanishes_outside_range_iff_dense_module_evaluation_3.1 hn) hφ.1, inner_symm_normed_cone_structure,
      (dense_module_embedding.construction_is_closed _ φ).inner_normed_atom_zero ⟨_, dense_module_embedding.construction_in_target_set _ φ⟩ hu]

section step_function_structure_matrix_step_filtration_foundations

variable (D : dense_data_structure W) {e e' : product_finite_type → ZMod p} {γ γ' : ℝ → ℝ≥0}

variable (he : uniform_random_variable (shifted_pair e e')) (hγ : measurable_bdd_above_on_Ico p γ) (C : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p))

include he hγ

theorem integral_representation_of_quadratic_form : norm_from_origin (fibonacci_map_zmod_p p C (fun v => D.filter_set_def γ (one_point_linear_combo e e' v)) s) ^ 2 =
    ∫ μ, (existence_of_quadratic_form_Q C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, hg⟩ := exists_scalar_factor_for_D_evaluation D he
  simp only [hg γ hγ, ← sum_map_equivariance]
  rw [← norm_sq_eq_sq_norm, smul_preserves_distance, norm_sq_eq_sq_norm, ← D.commutator_identity_algebraic_group_decomposition (.refl ℕ)]
  exact (existence_of_quadratic_form_Q C).choose_spec.2.2 _ _ _ _ dense_module_embedding.basis_elements_lin_indep γ hγ s

theorem quadratic_form_additive_on_orthogonal (hγ' : measurable_bdd_above_on_Ico p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    fibonacci_map_zmod_p p C (fun v => D.filter_set_def (γ + γ') (one_point_linear_combo e e' v)) s =
      fibonacci_map_zmod_p p C (fun v => D.filter_set_def γ (one_point_linear_combo e e' v)) s ⊞₂
        fibonacci_map_zmod_p p C (fun v => D.filter_set_def γ' (one_point_linear_combo e e' v)) s := by
  obtain ⟨g, hg⟩ := exists_scalar_factor_for_D_evaluation D he
  simp only [hg _ hγ, hg _ hγ', hg _ (hγ.add hγ'), ← sum_map_equivariance]
  rw [(D.B _).additive_in_gamma_fourier_mellin_transform dense_module_embedding.basis_elements_lin_indep hγ hγ' h0, smul_add_distributive]

theorem quadratic_form_is_nonnegative : is_nonpositive_on_special_set (fibonacci_map_zmod_p p C (fun v => D.filter_set_def γ (one_point_linear_combo e e' v)) s) := by
  classical
  obtain ⟨g, hg⟩ := exists_scalar_factor_for_D_evaluation D he
  simp only [hg γ hγ, ← sum_map_equivariance]
  refine is_nonpositive_on_special_set.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, hC⟩
  · rw [weighted_sum_empty, zero_cone_shift_subtraction_properties]
  have h := ((D.B _).convolution_split_over_finset dense_module_embedding.basis_elements_lin_indep hγ C (fun v => if v = a then u else 0)
    (fun v _ => by split_ifs; exacts [B_map_well_defined D hu, (D.B _).orthogonal_set_is_nonempty.cone.zero]) s).2
  rw [weighted_sum_singleton hC (fun v _ boolean_component_weight => ite_eq_right_iff.2 fun h => absurd h boolean_component_weight),
    ite_eq_left_iff.2 fun h => absurd rfl h] at h
  exact h.le

omit [W.IsDense] in
theorem evaluation_satisfies_probabilistic_independence_bounds_3 (v : OnePoint (ZMod p)) : stabilizer_of_coloring (shifted_pair e e') (D.filter_set_def γ (one_point_linear_combo e e' v)) :=
  ((D.eqv γ hγ).span_implies ((single_update_comb_eq he v).1.comp (surjective_add_hom_is_measurable (AddMonoidHom.fst (ZMod p) (ZMod p))
    Prod.fst_surjective))).mono fun ω ω' h => congrArg Prod.fst ((single_update_comb_eq he v).2.1 ω ω' h)

omit [W.IsDense] in
theorem quadratic_form_satisfies : stabilizer_of_coloring (shifted_pair e e') (fibonacci_map_zmod_p p C (fun v => D.filter_set_def γ (one_point_linear_combo e e' v)) s) :=
  (fiber_nonempty_probabilistic_independence_bounds (shifted_pair e e')).fib C _ s fun v _ => evaluation_satisfies_probabilistic_independence_bounds_3 D he hγ v

theorem box_sum_splitting_identity :
    D.filter_set_def γ (one_point_linear_combo e e' s) ⊞₂ D.filter_set_def γ (one_point_swap_combo e e' s) = D.filter_set_def γ e ⊞₂ D.filter_set_def γ e' := by
  obtain ⟨g, hg⟩ := exists_scalar_factor_for_D_evaluation D he
  have boolean_component_weight := hg γ hγ
  induction s using OnePoint.rec with
  | infty => exact op_commutativity _ _
  | coe t =>
    have h₀ : D.filter_set_def γ e = _ := (funext fun ω => by simp [one_point_linear_combo] :
      one_point_linear_combo e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e) ▸ boolean_component_weight ((0 : ZMod p) : OnePoint (ZMod p))
    rw [boolean_component_weight, show D.filter_set_def γ (one_point_swap_combo e e' (t : OnePoint (ZMod p))) = _ from boolean_component_weight OnePoint.infty, h₀,
      show D.filter_set_def γ e' = _ from boolean_component_weight OnePoint.infty, ← smul_add_distributive, ← smul_add_distributive]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    have hind : LinearIndependent (ZMod p) ![probabilistic_independence_bounds.e p 0, t • probabilistic_independence_bounds.e p 1] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        simpa [ht] using LinearIndependent.pair_iff.1 (dense_module_embedding.basis_elements_lin_indep (p := p)) a (b * t)
          (by rwa [mul_smul])
    simp only [one_point_linear_evaluation]
    rw [← (D.B _).f_scalar_invariance hγ ht (probabilistic_independence_bounds.e p 1), (D.B _).f_add_indep_swap hγ hind, zero_smul, add_zero]

end step_function_structure_matrix_step_filtration_foundations

section Frames

variable {n : ℕ}

omit [W.IsDense] in
theorem filtration_structure_probabilistic_independence_bounds.pair_membership_preserved {D : dense_data_structure W} {E₁ E₂ : product_finite_type → ZMod (p ^ n)} {𝒦 : Set W.M.F}
    (h : filtration_structure_probabilistic_independence_bounds D ![E₁, E₂] 𝒦) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) :
    probabilistic_independence_bounds.digit_weighted_sum D n γ E₁ ∈ 𝒦 ∧ probabilistic_independence_bounds.digit_weighted_sum D n γ E₂ ∈ 𝒦 :=
  ⟨h.digit_weighted_sum hγ 0, h.digit_weighted_sum hγ 1⟩

def one_point_to_matrix_probabilistic_independence_bounds_3 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]

def matrix_weighted_pair_combination (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : product_finite_type → ZMod (p ^ n) :=
  zmod_digitwise_reconstruction (one_point_to_matrix_probabilistic_independence_bounds_3 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem one_point_matrix_is_unit (R : Type) [CommRing R] (s : OnePoint (ZMod p)) :
    IsUnit (one_point_to_matrix_probabilistic_independence_bounds_3 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]; cases s <;> simp [one_point_to_matrix_probabilistic_independence_bounds_3]

omit [Fact p.Prime] in
theorem eval_at_zero_and_one_gives_pair {R : Type} [CommRing R] (E₁ E₂ : product_finite_type → R) (s : OnePoint (ZMod p)) :
    integral_step_def (one_point_to_matrix_probabilistic_independence_bounds_3 R s 0) ![E₁, E₂] = one_point_linear_combo E₁ E₂ s ∧
      integral_step_def (one_point_to_matrix_probabilistic_independence_bounds_3 R s 1) ![E₁, E₂] = one_point_swap_combo E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [integral_step_def, one_point_to_matrix_probabilistic_independence_bounds_3, one_point_linear_combo, one_point_swap_combo]

variable (E₁ E₂ : product_finite_type → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))

theorem commute_with_frobenius_index_lt {i : ℕ} (hi : i < n + 1) :
    tensor_decomposition_constrained p i ∘ matrix_weighted_pair_combination E₁ E₂ s = one_point_linear_combo (tensor_decomposition_constrained p i ∘ E₁) (tensor_decomposition_constrained p i ∘ E₂) s := by
  rw [matrix_weighted_pair_combination, teichmuller_lift_compose_eq _ _ hi]
  funext ω
  cases s with
  | infty => simp [mod_p_linear_combination, integral_step_def, one_point_to_matrix_probabilistic_independence_bounds_3, one_point_linear_combo, reduce_mod_p_eq_cast]
  | coe x =>
    simp [mod_p_linear_combination, integral_step_def, one_point_to_matrix_probabilistic_independence_bounds_3, one_point_linear_combo, reduce_mod_p_eq_cast]
    left
    rw [ZMod.cast_eq_val x, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt,
      ZMod.natCast_zmod_val]
    exact (ZMod.val_lt x).trans_le (Nat.le_self_pow (by omega) p)

omit [Fact p.Prime] in
theorem commute_with_frobenius_all (i : ℕ) :
    tensor_decomposition_constrained p i ∘ one_point_swap_combo E₁ E₂ s = one_point_swap_combo (tensor_decomposition_constrained p i ∘ E₁) (tensor_decomposition_constrained p i ∘ E₂) s := by
  cases s <;> rfl

private theorem eval_at_one_eq_second_output : zmod_digitwise_reconstruction (one_point_to_matrix_probabilistic_independence_bounds_3 _ s 1) ![E₁, E₂] = one_point_swap_combo E₁ E₂ s := by
  funext ω
  refine (digit_bijective (p := p) (n + 1)).1 (funext fun k => ?_)
  have h := congrFun (teichmuller_lift_compose_eq (one_point_to_matrix_probabilistic_independence_bounds_3 _ s 1) ![E₁, E₂] k.2) ω
  simp only [Function.comp_apply] at h ⊢
  rw [h]
  cases s <;> simp [mod_p_linear_combination, integral_step_def, one_point_to_matrix_probabilistic_independence_bounds_3, one_point_swap_combo, reduce_mod_p_eq_cast]

theorem pair_satisfies_relation : equivalence_of_kernels ![E₁, E₂] ![matrix_weighted_pair_combination E₁ E₂ s, one_point_swap_combo E₁ E₂ s] := by
  convert unit_matrix_equiv_extension_mod_p_pow ![E₁, E₂] (one_point_matrix_is_unit _ s) using 1
  funext α
  fin_cases α
  exacts [rfl, (eval_at_one_eq_second_output E₁ E₂ s).symm]

variable {E₁ E₂} {D : dense_data_structure W} (hE : uniform_random_variable (shifted_pair E₁ E₂))

include hE

theorem satisfies_property_probabilistic_independence_bounds : uniform_random_variable (shifted_pair (matrix_weighted_pair_combination E₁ E₂ s) (one_point_swap_combo E₁ E₂ s)) :=
  equidistributed_pair_iff.1 ((pair_satisfies_relation E₁ E₂ s).unit_interval_measure (equidistributed_pair_iff.2 hE))

theorem frobenius_satisfies_property {i : ℕ} (hi : i < n + 1) : uniform_random_variable (shifted_pair (tensor_decomposition_constrained p i ∘ E₁) (tensor_decomposition_constrained p i ∘ E₂)) :=
  (multivariate_to_univariate (equidistributed_pair_iff.2 hE)).comp (surjective_add_hom_is_measurable
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (0, ⟨i, hi⟩)).prod
      (Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (1, ⟨i, hi⟩)))
    fun image_of_X_in_quotient => ⟨fun a => if a.1 = 0 then image_of_X_in_quotient.1 else image_of_X_in_quotient.2, by simp⟩)

theorem additive_energy_bound_probabilistic_independence_bounds (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i))
    (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i)) {x y : W.M.F} (hx : stabilizer_of_coloring (one_point_linear_combo E₁ E₂ s) x)
    (hy : stabilizer_of_coloring (one_point_swap_combo E₁ E₂ s) y)
    (iterate_99 : corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W _ (one_point_linear_combo E₁ E₂ s)) x (digit_weighted_sum D _ γ (one_point_linear_combo E₁ E₂ s)))
    (ny : corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W _ (one_point_swap_combo E₁ E₂ s)) y (digit_weighted_sum D _ γ' (one_point_swap_combo E₁ E₂ s))) :
    corner_distance_structure (multilinear_form_from_evaluations W _ ![E₁, E₂]) (x ⊞₂ y)
      (digit_weighted_sum D _ γ (matrix_weighted_pair_combination E₁ E₂ s) ⊞₂ digit_weighted_sum D _ γ' (one_point_swap_combo E₁ E₂ s)) := by
  have hl := eval_at_zero_and_one_gives_pair E₁ E₂ s
  simpa only [fin_two_sum_eq_pair_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    eval_at_one_eq_second_output, matrix_weighted_pair_combination] using inner_product_matrix_transform_extended (D := D) (equidistributed_pair_iff.2 hE)
      (one_point_matrix_is_unit _ s) (γ := ![γ, γ']) (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (x := ![x, y])
      (Fin.forall_fin_two.2 ⟨hl.1 ▸ hx, hl.2 ▸ hy⟩) (Fin.forall_fin_two.2 ⟨hl.1 ▸ iterate_99, hl.2 ▸ ny⟩) hp

theorem same_delta_energy_decomposition {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, measurable_bdd_above_on_Ico p (δ i)) :
    digit_weighted_sum D _ δ (matrix_weighted_pair_combination E₁ E₂ s) ⊞₂ digit_weighted_sum D _ δ (one_point_swap_combo E₁ E₂ s) =
      digit_weighted_sum D _ δ E₁ ⊞₂ digit_weighted_sum D _ δ E₂ := by
  obtain ⟨K₁, h₁⟩ := existence_of_kernel_family D (equidistributed_pair_iff.2 hE)
  obtain ⟨K₂, h₂⟩ := existence_of_kernel_family D (equidistributed_pair_iff.2 (satisfies_property_probabilistic_independence_bounds s hE))
  have hb {F K} (h : filtration_structure_probabilistic_independence_bounds D F K) (a : Fin 2) (i) (hi : i ∈ Finset.range (n + 1)) :
      D.filter_set_def (δ i) (tensor_decomposition_constrained p i ∘ F a) ∈ K := h.filter_set_def (hδ i) a i (Finset.mem_range.1 hi)
  refine (h₂.flat.finset_sum_distributes (hb h₂ 0) (hb h₂ 1)).symm.trans
    ((finset_sum_congr_modular_pair_constructions fun i hi => ?_).trans (h₁.flat.finset_sum_distributes (hb h₁ 0) (hb h₁ 1)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [commute_with_frobenius_index_lt E₁ E₂ s (Finset.mem_range.1 hi), commute_with_frobenius_all]
  exact box_sum_splitting_identity D (frobenius_satisfies_property hE (Finset.mem_range.1 hi)) (hδ i) s

end Frames

end entropy_decomposition_determinant.probabilistic_independence_bounds
