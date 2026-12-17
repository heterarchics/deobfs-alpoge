module
public import Proofs.effective_nullstellensatz_2
public import Proofs.graded_ideal_witt_constructions
public import Proofs.frobenius_lift_filtration

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.witt_vector_frobenius_jacobian

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section combinatorial_structure_probabilistic_independence_bounds_2

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]

def ghost_var_zero (l : ι) : tree_node_tree_pullback_submodule (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def ghost_var_one (l : ι) : tree_node_tree_pullback_submodule (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def ghost_poly_eval_hom : MvPolynomial ι ℤ →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) :=
  eval₂Hom (Int.castRingHom _) fun l => X (ghost_var_zero l)

def frobenius_correction_derivation_mod_p (l : ι) :
    Derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))
      (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :=
  pderiv (ghost_var_zero l) - (X (ghost_var_zero l) ^ (p - 1) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) •
    pderiv (ghost_var_one l)

theorem dependent_eqn_coeff_zero_hensel_witt_truncation (V : implicit_function_data_gaussian_theta_transformations ι) (i : V.dependent) :
    (V.kernel_eval_hom p i).coeff 0 = ghost_poly_eval_hom p (V.eqn i) := by
  have h : (WittVector.constantCoeff (p := p)
      (R := computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))).comp
      (aeval (teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).toRingHom = ghost_poly_eval_hom p := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [ghost_poly_eval_hom, ghost_var_zero, teichm_ller_lift]
  exact DFunLike.congr_fun h (V.eqn i)

omit [DecidableEq ι] in
theorem ghost_var_zero_injective {l m : ι} : ghost_var_zero m = ghost_var_zero l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => v.1.1) h
    simpa [ghost_var_zero] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem ghost_var_one_injective {l m : ι} : ghost_var_one m = ghost_var_one l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => v.1.1) h
    simpa [ghost_var_one] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem ghost_var_zero_ne_one (l m : ι) : ghost_var_one m ≠ ghost_var_zero l := by
  intro h
  have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => v.1.2) h
  simp [ghost_var_zero, ghost_var_one] at this

def frobenius_correction_derivation_int (l : ι) :
    Derivation ℤ (computable_with_exp_bound ℤ (fun _ : ι => 2)) (computable_with_exp_bound ℤ (fun _ : ι => 2)) :=
  pderiv (ghost_var_zero l) - (X (ghost_var_zero l) ^ (p - 1) : computable_with_exp_bound ℤ (fun _ : ι => 2)) • pderiv (ghost_var_one l)

omit [DecidableEq ι] in
theorem ghost_component_map_compat (l : ι) :
    teichm_ller_lift p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l =
      WittVector.map (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
        (teichm_ller_lift p (fun _ : ι => 2) ℤ l) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  unfold teichm_ller_lift
  rw [WittVector.coeff_mk, WittVector.coeff_mk]
  split_ifs
  · exact (map_X _ _).symm
  · exact (map_zero _).symm

theorem aeval_ring_hom_compat {σ R S : Type} [CommRing R] [CommRing S] (k : R →+* S)
    (x : σ → R) (f : MvPolynomial σ ℤ) : k (aeval x f) = aeval (fun s => k (x s)) f := by
  have := MvPolynomial.comp_aeval (R := ℤ) x k.toIntAlgHom
  exact DFunLike.congr_fun this f

theorem dependent_eqn_witt_map (V : implicit_function_data_gaussian_theta_transformations ι) (i : V.dependent) :
    V.kernel_eval_hom p i = WittVector.map (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
      (aeval (teichm_ller_lift p (fun _ : ι => 2) ℤ) (V.eqn i)) := by
  unfold implicit_function_data_gaussian_theta_transformations.kernel_eval_hom
  rw [aeval_ring_hom_compat]
  exact congrArg (fun x => aeval x (V.eqn i)) (funext (ghost_component_map_compat p))

theorem ghost_component_one_formula_witt_vector_frobenius_jacobian {R : Type} [CommRing R] (w : WittVector p R) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : R) * w.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp
  ring

omit [DecidableEq ι] [Fact p.Prime] in
theorem derivation_kills_frobenius_ghost (l m : ι) :
    frobenius_correction_derivation_int p l (X (ghost_var_zero m) ^ p + (p : computable_with_exp_bound ℤ (fun _ : ι => 2)) * X (ghost_var_one m)) = 0 := by
  classical
  by_cases h : m = l
  · subst h
    simp [frobenius_correction_derivation_int, Derivation.leibniz_pow, pderiv_X, ghost_var_zero_ne_one]
    ring
  · simp [frobenius_correction_derivation_int, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, ghost_var_zero_injective, h,
      ghost_var_zero_ne_one]
    intro hmn
    exact absurd (ghost_var_one_injective.1 hmn) h

omit [DecidableEq ι] [Fact p.Prime] in
theorem frobenius_annihilates_substituted_poly (l : ι) (f : MvPolynomial ι ℤ) :
    frobenius_correction_derivation_int p l (aeval (fun m => X (ghost_var_zero m) ^ p +
      (p : computable_with_exp_bound ℤ (fun _ : ι => 2)) * X (ghost_var_one m)) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f m hf =>
    rw [map_mul, Derivation.leibniz, hf, aeval_X, derivation_kills_frobenius_ghost]
    simp

omit [DecidableEq ι] in
theorem frobenius_coefficient_relation (l : ι) (f : MvPolynomial ι ℤ) :
    frobenius_correction_derivation_int p l ((aeval (teichm_ller_lift p (fun _ : ι => 2) ℤ) f).coeff 1) =
      -((aeval (teichm_ller_lift p (fun _ : ι => 2) ℤ) f).coeff 0 ^ (p - 1) *
        frobenius_correction_derivation_int p l ((aeval (teichm_ller_lift p (fun _ : ι => 2) ℤ) f).coeff 0)) := by
  set w := aeval (teichm_ller_lift p (fun _ : ι => 2) ℤ) f
  have hg : WittVector.ghostComponent 1 w = aeval (fun m => X (ghost_var_zero m) ^ p +
      (p : computable_with_exp_bound ℤ (fun _ : ι => 2)) * X (ghost_var_one m)) f := by
    rw [aeval_ring_hom_compat]
    refine congrArg (fun x => aeval x f) (funext fun m => ?_)
    rw [ghost_component_one_formula_witt_vector_frobenius_jacobian]
    unfold teichm_ller_lift
    rw [WittVector.coeff_mk]
    simp [ghost_var_zero, ghost_var_one]
  rw [ghost_component_one_formula_witt_vector_frobenius_jacobian] at hg
  have h0 := congrArg (frobenius_correction_derivation_int p l) hg
  rw [frobenius_annihilates_substituted_poly, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast] at h0
  have hp : (p : computable_with_exp_bound ℤ (fun _ : ι => 2)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : (p : computable_with_exp_bound ℤ (fun _ : ι => 2)) * (w.coeff 0 ^ (p - 1) * frobenius_correction_derivation_int p l (w.coeff 0) +
      frobenius_correction_derivation_int p l (w.coeff 1)) = 0 := by
    rw [← h0]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_left hp
  linear_combination h2

omit [DecidableEq ι] in
theorem frobenius_commutes_with_map_witt_vector_frobenius_jacobian (l : ι) (c : computable_with_exp_bound ℤ (fun _ : ι => 2)) :
    frobenius_correction_derivation_mod_p p l (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) c) =
      MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (frobenius_correction_derivation_int p l c) := by
  simp [frobenius_correction_derivation_mod_p, frobenius_correction_derivation_int, pderiv_map]

theorem frobenius_dependent_poly_coefficient (V : implicit_function_data_gaussian_theta_transformations ι) (i : V.dependent) (l : ι) :
    frobenius_correction_derivation_mod_p p l ((V.kernel_eval_hom p i).coeff 1) =
      -((V.kernel_eval_hom p i).coeff 0 ^ (p - 1) * frobenius_correction_derivation_mod_p p l ((V.kernel_eval_hom p i).coeff 0)) := by
  rw [dependent_eqn_witt_map, WittVector.map_coeff, WittVector.map_coeff, frobenius_commutes_with_map_witt_vector_frobenius_jacobian, frobenius_commutes_with_map_witt_vector_frobenius_jacobian,
    frobenius_coefficient_relation]
  simp

omit [DecidableEq ι] in
theorem cone_depth_inl_injective : Function.Injective (ghost_var_zero (ι := ι)) := by
  intro a b h
  simpa [ghost_var_zero] using congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => v.1.1) h

omit [DecidableEq ι] in
theorem frobenius_map_rename_decomposition (f : MvPolynomial ι ℤ) :
    ghost_poly_eval_hom p f = rename ghost_var_zero (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f) := by
  have h : (ghost_poly_eval_hom p : MvPolynomial ι ℤ →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) =
      (rename ghost_var_zero : MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p]
        computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)).toRingHom.comp
                                  (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ghost_poly_eval_hom]
    · intro i
      simp [ghost_poly_eval_hom]
  exact RingHom.congr_fun h f

omit [DecidableEq ι] in
theorem frobenius_commutes_with_partial_derivative (l : ι) (f : MvPolynomial ι ℤ) :
    frobenius_correction_derivation_mod_p p l (ghost_poly_eval_hom p f) = ghost_poly_eval_hom p (pderiv l f) := by
  classical
  rw [frobenius_map_rename_decomposition, frobenius_map_rename_decomposition]
  simp only [frobenius_correction_derivation_mod_p, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  rw [pderiv_rename cone_depth_inl_injective, pderiv_map]
  have h : pderiv (ghost_var_one l)
      (rename ghost_var_zero (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) f)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro boolean_component_weight
    obtain ⟨m, _, hm⟩ := Finset.mem_image.1 (vars_rename _ _ boolean_component_weight)
    have := congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : ι => 2) => v.1.2) hm
    simp [ghost_var_zero, ghost_var_one] at this
  rw [h, mul_zero, sub_zero]

theorem delta_frobenius_pth_power (V : implicit_function_data_gaussian_theta_transformations ι) : V.dependent_discriminant_mod_p p = ghost_poly_eval_hom p V.Δ ^ p := by
  have h : (map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      (frobenius (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) p).comp (ghost_poly_eval_hom p) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [ghost_poly_eval_hom, ghost_var_zero, map_stab, teichm_ller_lift, frobenius_def]
  exact DFunLike.congr_fun h V.Δ

omit [DecidableEq ι] in
theorem eval_map_on_variable (u : ι) :
    map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) = X (ghost_var_zero u) ^ p := by
  simp [map_stab, teichm_ller_lift, ghost_var_zero]

omit [DecidableEq ι] in
theorem frobenius_eval_compatibility (z : ι → ℤ) (f : MvPolynomial ι ℤ) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) (ghost_poly_eval_hom p f) =
      (eval z f : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
  have h : (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z)).toRingHom.comp
      (ghost_poly_eval_hom p) = (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).comp (MvPolynomial.eval z) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, ghost_poly_eval_hom, coe_eval₂Hom, eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, aeval_X, eval_X, eq_intCast]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (z l)
  exact DFunLike.congr_fun h f

omit [DecidableEq ι] in
theorem weight_of_reindexed_variable (l : ι) : monomial_weight p (ghost_var_zero l) = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, ghost_var_zero]
  field_simp
  ring

omit [DecidableEq ι] in
theorem weight_of_shifted_variable (l : ι) : monomial_weight p (ghost_var_one l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, ghost_var_one]
  field_simp

omit [DecidableEq ι] in
theorem frobenius_image_in_weighted_ball {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1)
    (f : MvPolynomial ι ℤ) :
    ghost_poly_eval_hom p f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (f.totalDegree / p) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [frobenius_map_rename_decomposition, mem_closed_sublevel_iff]
  intro a ha
  rw [support_rename_of_injective cone_depth_inl_injective] at ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
  have h_sum_bound_11 := le_totalDegree (support_map_subset _ _ hm)
  rw [field_extension_degree, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  calc (m.sum fun l c => c • (ω (ghost_var_zero l).1.1 * monomial_weight p (ghost_var_zero l)))
      ≤ m.sum fun _ c => (c : ℝ) / p := by
        unfold Finsupp.sum
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only
        rw [weight_of_reindexed_variable, nsmul_eq_mul]
        have h1 : ω (ghost_var_zero l).1.1 * (1 / (p : ℝ)) ≤ 1 / p :=
          mul_le_of_le_one_left (by positivity) (hω l).2
        calc (m l : ℝ) * (ω (ghost_var_zero l).1.1 * (1 / p)) ≤ (m l : ℝ) * (1 / p) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (m l : ℝ) / p := by ring
    _ = ((m.sum fun _ c => c : ℕ) : ℝ) / p := by
        unfold Finsupp.sum
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ f.totalDegree / p := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast h_sum_bound_11) hp.le

omit [DecidableEq ι] in
theorem ball_radius_monotone {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ')
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ) :
    F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hF a ha).trans h

omit [DecidableEq ι] in
theorem monomial_in_weighted_ball {ω : ι → ℝ} {γ : ℝ} (s : grid_index_type (fun _ : ι => 2))
    (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h : field_extension_degree p ω s ≤ γ) :
    monomial s c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact h

omit [DecidableEq ι] in
theorem variable_in_valuation_set {ω : ι → ℝ} (v : tree_node_tree_pullback_submodule (fun _ : ι => 2)) :
    (X v : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (ω v.1.1 * monomial_weight p v) :=
  monomial_in_weighted_ball p _ _ (by simp [field_extension_degree, Finsupp.weight_single])

omit [DecidableEq ι] in
theorem pderiv_weighted_degree_bound {ω : ι → ℝ} (v : tree_node_tree_pullback_submodule (fun _ : ι => 2))
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω d) :
    pderiv v F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (d - ω v.1.1 * monomial_weight p v) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases integrality_under_hasse_derivative_property : s v = 0
  · simp [integrality_under_hasse_derivative_property]
  · apply monomial_in_weighted_ball
    have h1 : Finsupp.single v 1 ≤ s := by
      simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 integrality_under_hasse_derivative_property
    have h2 := weighted_sum_additive_in_finsupp (p := p) ω (s - Finsupp.single v 1) (Finsupp.single v 1)
    rw [tsub_add_cancel_of_le h1] at h2
    have h3 : field_extension_degree p ω (Finsupp.single v 1) = ω v.1.1 * monomial_weight p v := by
      simp [field_extension_degree, Finsupp.weight_single]
    have h4 := mem_closed_sublevel_iff.1 hF s hs
    linarith

omit [DecidableEq ι] in
theorem frobenius_preserves_weighted_degree_witt_vector_frobenius_jacobian {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) (l : ι)
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω d) :
    frobenius_correction_derivation_mod_p p l F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω d := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp : (0 : ℝ) < p := by linarith
  simp only [frobenius_correction_derivation_mod_p, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.sub_mem _ ?_ ?_
  · refine ball_radius_monotone p ?_ (pderiv_weighted_degree_bound p (ghost_var_zero l) hF)
    have : 0 ≤ ω (ghost_var_zero l).1.1 * monomial_weight p (ghost_var_zero l) :=
      mul_nonneg (hω l) (weight_positive_graded_ideal_witt_constructions (p := p) _).le
    linarith
  · have h := norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_set p (ω := ω) (ghost_var_zero l)) (p - 1))
      (pderiv_weighted_degree_bound p (ghost_var_one l) hF)
    refine ball_radius_monotone p ?_ h
    rw [weight_of_reindexed_variable, weight_of_shifted_variable, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    have h0 : ω (ghost_var_zero l).1.1 = ω l := rfl
    have k_nonneg : ω (ghost_var_one l).1.1 = ω l := rfl
    rw [h0, k_nonneg]
    have e : ((p : ℝ) - 1) * (ω l * (1 / p)) = ω l - ω l / p := by
      field_simp
    have : 0 ≤ ω l / p := div_nonneg (hω l) hp.le
    rw [e]
    linarith

omit [DecidableEq ι] in
theorem power_of_variable_weighted_degree_witt_vector_frobenius_jacobian {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι)
    (a : ℕ) :
    (X (ghost_var_zero u) ^ p) ^ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ball_radius_monotone p ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_set p (ω := ω) (ghost_var_zero u)) p) a)
  rw [weight_of_reindexed_variable]
  have h0 : ω (ghost_var_zero u).1.1 = ω u := rfl
  rw [h0]
  have e : (p : ℝ) * (ω u * (1 / p)) = ω u := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hω u).2

end combinatorial_structure_probabilistic_independence_bounds_2

section cramer_rule_determinant

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : implicit_function_data_gaussian_theta_transformations ι)

def det_ratio_def : Matrix V.dependent V.dependent (MvPolynomial ι ℤ) :=
  Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)

def jacobian_determinant_witt_vector_frobenius_jacobian : MvPolynomial ι ℤ := Classical.choose V.det_divides_delta

def adjugate_cofactor (l i : V.dependent) : MvPolynomial ι ℤ :=
  jacobian_determinant_witt_vector_frobenius_jacobian V * (det_ratio_def V).adjugate l i

theorem adjugate_jacobian_identity (i j : V.dependent) :
    ∑ l, adjugate_cofactor V l i * pderiv (l : ι) (V.eqn j) = if i = j then V.Δ else 0 := by
  have hc := Classical.choose_spec V.det_divides_delta
  have hm : ∑ l, (det_ratio_def V).adjugate l i * det_ratio_def V j l =
      ((det_ratio_def V) * (det_ratio_def V).adjugate) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
  have hs : ∑ l, adjugate_cofactor V l i * pderiv (l : ι) (V.eqn j) =
      jacobian_determinant_witt_vector_frobenius_jacobian V * ∑ l, (det_ratio_def V).adjugate l i * det_ratio_def V j l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [adjugate_cofactor, det_ratio_def, mul_assoc]
  rw [hs, hm]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    rw [mul_comm]
    exact hc.symm
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

def jacobian_criterion_derivation [Fintype V.dependent] (i : V.dependent) :
    Derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))
      (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :=
  ∑ l, ghost_poly_eval_hom p (adjugate_cofactor V l i) • frobenius_correction_derivation_mod_p p (l : ι)

theorem sum_derivations_eval {s : Finset V.dependent}
    (f : V.dependent → Derivation (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))
      (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))) (x : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :
    (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem jacobian_derivation_on_constant_coeff [Fintype V.dependent] (i j : V.dependent) :
    jacobian_criterion_derivation p V i ((V.kernel_eval_hom p j).coeff 0) = if i = j then ghost_poly_eval_hom p V.Δ else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  rw [jacobian_criterion_derivation, sum_derivations_eval, dependent_eqn_coeff_zero_hensel_witt_truncation]
  simp_rw [Derivation.smul_apply, frobenius_commutes_with_partial_derivative, smul_eq_mul, ← map_mul, ← map_sum,
    adjugate_jacobian_identity, apply_ite (ghost_poly_eval_hom p), map_zero]

theorem jacobian_derivation_on_linear_coeff [Fintype V.dependent] (i j : V.dependent) :
    jacobian_criterion_derivation p V i ((V.kernel_eval_hom p j).coeff 1) =
      if i = j then -((V.kernel_eval_hom p j).coeff 0 ^ (p - 1) * ghost_poly_eval_hom p V.Δ) else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  have h0 := jacobian_derivation_on_constant_coeff p V i j
  rw [jacobian_criterion_derivation, sum_derivations_eval] at h0 ⊢
  simp_rw [Derivation.smul_apply, frobenius_dependent_poly_coefficient, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, mul_left_comm _ ((V.kernel_eval_hom p j).coeff 0 ^ (p - 1)),
    ← Finset.mul_sum]
  simp_rw [Derivation.smul_apply, smul_eq_mul] at h0
  rw [h0]
  split_ifs <;> simp

theorem jacobian_derivation_weighted_degree_bound [Fintype V.dependent] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) {e : ℕ}
    (he : ∀ l, (adjugate_cofactor V l i).totalDegree ≤ e) {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    {d : ℝ} (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω d) :
    jacobian_criterion_derivation p V i F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (d + e / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [jacobian_criterion_derivation, sum_derivations_eval]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  refine ball_radius_monotone p ?_ (norm_set_mul (frobenius_image_in_weighted_ball p hω (adjugate_cofactor V l i))
    (frobenius_preserves_weighted_degree_witt_vector_frobenius_jacobian p (fun l => (hω l).1) (l : ι) hF))
  have : ((adjugate_cofactor V l i).totalDegree : ℝ) / p ≤ e / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast he l) hp.le
  linarith

end cramer_rule_determinant

end bounded_height_framework.gaussian_theta_transformations.witt_vector_frobenius_jacobian
