import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F

namespace arg_directional_derivative_foundation

noncomputable section

open Filter Topology
open scoped ContDiff

theorem arg_map_analytic {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (fun y' : X N ℓ => π.arg m y') y := by
  unfold valid_params_probabilistic_independence_bounds.arg valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one exp_decay_factor
  have hypothesis_name : ∀ i : Fin ℓ, AnalyticAt ℂ (fun y' : X N ℓ => y'.2 i) y := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin N → ℂ) (Fin ℓ → ℂ))).analyticAt y
  refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_fst)
  refine analyticAt_const.mul (AnalyticAt.cexp' (analyticAt_const.mul ?_))
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hypothesis_name i)

theorem arg_function_differentiable {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (y : X N ℓ) :
    DifferentiableAt ℂ (fun y' : X N ℓ => π.arg m y') y :=
  (arg_map_analytic π m y).differentiableAt

def evaluated_family_in_kernel {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (w : π.W N) : ℂ :=
  fderiv ℂ Q w ((0 : Fin π.r → ℂ),
    (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1)

theorem arg_has_deriv_at_zero {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (y v : X N ℓ) :
    HasDerivAt (fun u : ℂ => π.arg m (y + u • v))
      (((0 : Fin π.r → ℂ), (fun j => π.nonunit_iff_valuation_lt_one m y.2 j *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1) : π.W N) 0 := by
  show HasDerivAt (fun u : ℂ => (π.lam m, π.nonunit_iff_valuation_lt_one m (y + u • v).2, (y + u • v).1)) _ 0
  refine (hasDerivAt_const (0 : ℂ) (π.lam m)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · rw [hasDerivAt_pi]
    intro j
    have h_linear_map : ∀ u : ℂ, π.nonunit_iff_valuation_lt_one m (y + u • v).2 j =
        π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l)
          + u * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)) := by
      intro u
      simp only [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, exp_decay_factor, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)).const_add
      (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l))).cexp).const_mul
      (π.c m j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall h_linear_map)
    simp [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, exp_decay_factor]
    ring
  · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v.1).const_add y.1

theorem fderiv_arg_composition_eq_explicit {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (m : ℕ) (Q : π.W N → ℂ) (y v : X N ℓ)
    (hQ : DifferentiableAt ℂ Q (π.arg m y)) :
    fderiv ℂ (fun y' => Q (π.arg m y')) y v = evaluated_family_in_kernel π Q v (π.arg m y) := by
  have hd : DifferentiableAt ℂ (fun y' => Q (π.arg m y')) y :=
    hQ.comp y (arg_function_differentiable π m y)
  have has_deriv_at_smul_single : HasDerivAt (fun u : ℂ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 has_deriv_at_smul_single (by simp)
  have h2 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (arg_has_deriv_at_zero π m y v) (by simp)
  exact h1.unique h2

theorem arg_deriv_zero_component_simplification {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (Q : π.W N → ℂ) (v1 : Fin N → ℂ) (w : π.W N) :
    evaluated_family_in_kernel π Q (v1, 0) w = fderiv ℂ Q w (0, 0, v1) := by
  unfold evaluated_family_in_kernel
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

theorem arg_directional_deriv_analytic {N ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (hQ : AnalyticAt ℂ Q 0) :
    AnalyticAt ℂ (evaluated_family_in_kernel π Q v) 0 := by
  have h1 : AnalyticAt ℂ (fderiv ℂ Q) 0 := hQ.fderiv
  have h2 : AnalyticAt ℂ (fun w : π.W N => ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1)) 0 := by
    refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin π.p => ℂ) j).comp
      ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin π.r → ℂ) ((Fin π.p → ℂ) × (Fin N → ℂ))))).analyticAt _).mul
        analyticAt_const
  have h3 := (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)).analyticAt_bilinear
    (fderiv ℂ Q 0, ((0 : Fin π.r → ℂ),
      (fun j => (0 : π.W N).2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))
  exact AnalyticAt.comp (f := fun w : π.W N => (fderiv ℂ Q w, ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))) h3 (h1.prod h2)

theorem arg_preimage_neighborhood_dense {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T good_element_structure_graded_factorization_step atTop) (S : finite_set_sequence_pair N ℓ) (π : valid_params_probabilistic_independence_bounds ℓ)
    (hB : Base T S) (hA : good_sequence_properties T π S) {U : Set (π.W N)} (hU : U ∈ 𝓝 (0 : π.W N)) :
    is_pull_family S (fun m x => π.arg m x ∈ U) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, h_eta_bound_2⟩ := hB
  have analytic_approx_3 : Tendsto (fun m => T m ^ (-η)) good_element_structure_graded_factorization_step (𝓝 0) := (tendsto_rpow_neg_atTop hη).comp hT
  have iterated_tower_bounds_3 : Tendsto (fun m => T m ^ (-(1 : ℝ))) good_element_structure_graded_factorization_step (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hT
  filter_upwards [h_eta_bound_2, hA 1, π.tendsto_lambda_real_valued (Metric.ball_mem_nhds 0 hε), analytic_approx_3 (Iio_mem_nhds hε),
    iterated_tower_bounds_3 (Iio_mem_nhds hε)] with m hm1 exponential_inverse_for_level_two m_ge_three exp_inv_level_two h_max_lt_chain x hx
  have h3 : ‖π.lam m‖ < ε := by simpa using m_ge_three
  have h4 : T m ^ (-η) < ε := exp_inv_level_two
  have h5 : T m ^ (-(1 : ℝ)) < ε := h_max_lt_chain
  apply hball
  rw [mem_ball_zero_iff]
  simp only [valid_params_probabilistic_independence_bounds.arg, Prod.norm_def]
  exact max_lt h3 (max_lt ((exponential_inverse_for_level_two x hx).trans_lt h5) ((hm1 x hx).trans_lt h4))

theorem fderiv_vanishes_on_invariant_subspace {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j k : ℕ) (hkj : k < j)
    (Q : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (not_indep_x : ∀ᶠ w' in 𝓝 w, Q w' = Q (w'.1, w'.2.1, A.symm (truncate_below j (A w'.2.2))))
    (hQ : DifferentiableAt ℂ Q w) :
    fderiv ℂ Q w (0, 0, A.symm (successor_index_selector N k)) = 0 := by
  set v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) := (0, 0, A.symm (successor_index_selector N k)) with boolean_component_weight
  have has_deriv_at_smul_single : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 has_deriv_at_smul_single (by simp)
  have v_le_bound_expr : ∀ u : ℂ, truncate_below j (A (w + u • v).2.2) = truncate_below j (A w.2.2) := by
    intro u
    funext i
    simp only [truncate_below, boolean_component_weight, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, successor_index_selector, smul_eq_mul]
    split_ifs with h1 h2 <;> first | rfl | omega | simp
  have hc : Tendsto (fun u : ℂ => w + u • v) (𝓝 0) (𝓝 w) := by
    simpa using has_deriv_at_smul_single.continuousAt.tendsto
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun u : ℂ => Q (w + u • v)) =ᶠ[𝓝 0] fun _ => Q w := by
    filter_upwards [hc.eventually not_indep_x] with u hu
    rw [hu, v_le_bound_expr u, not_indep_x.self_of_nhds]
    simp [boolean_component_weight]
  have h2 : HasDerivAt (fun u : ℂ => Q (w + u • v)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (Q w)).congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2
  exact h1.unique h2

theorem product_fderiv_invariant_factorization {N ℓ s : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hd : ∀ j, DifferentiableAt ℂ (P j) (π.arg m x))
    (not_indep_x : ∀ j : Fin s, ∀ᶠ w' in 𝓝 (π.arg m x),
      P j w' = P j (w'.1, w'.2.1, A.symm (truncate_below (j : ℕ) (A w'.2.2)))) :
    jacobian_determinant_analytic_properties_cover_refinement π A P m x = ∏ j, fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (successor_index_selector N j)) := by
  have h_p_divides : ∀ j k : Fin s, fderiv ℂ (compose_polynomial_with_arg π P m j) x (lift_basis_vector A k) =
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (successor_index_selector N k)) := by
    intro j k
    rw [show compose_polynomial_with_arg π P m j = fun y => P j (π.arg m y) from rfl, fderiv_arg_composition_eq_explicit π m (P j) x _ (hd j)]
    exact arg_deriv_zero_component_simplification π (P j) _ _
  unfold jacobian_determinant_analytic_properties_cover_refinement
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, h_p_divides]
  · intro j k hkj
    simp only [Matrix.of_apply, h_p_divides]
    exact fderiv_vanishes_on_invariant_subspace A j k (by simpa using hkj) (P j) _ (not_indep_x j) (hd j)

def linear_map_from_equivalence_to_reduced_coordinates {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) :
    X N ℓ →ₗ[ℂ] (reduced_index_type N s ℓ → ℂ) where
  toFun := reduced_coordinate_projection A s
  map_add' z z' := by funext i; cases i <;> simp [reduced_coordinate_projection]
  map_smul' c z := by funext i; cases i <;> simp [reduced_coordinate_projection]

theorem linear_map_coeq_arg_directional_derivative_foundation {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) :
    linear_map_from_equivalence_to_reduced_coordinates A s z = reduced_coordinate_projection A s z := rfl

theorem linear_map_sub_arg_directional_derivative_foundation {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z z' : X N ℓ) :
    reduced_coordinate_projection A s (z - z') = reduced_coordinate_projection A s z - reduced_coordinate_projection A s z' :=
  map_sub (linear_map_from_equivalence_to_reduced_coordinates A s) z z'

theorem linear_map_single_eq_one {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : reduced_index_type N s ℓ) :
    reduced_coordinate_projection A s (reduced_coordinate_embedding A s i) = Pi.single i 1 := by
  funext i'
  cases i with
  | inl k =>
    cases i' with
    | inl k' =>
      simp only [reduced_coordinate_projection, reduced_coordinate_embedding, Sum.elim_inl, LinearEquiv.apply_symm_apply, successor_index_selector, Pi.single_apply,
        Sum.inl.injEq]
      by_cases hk : k' = k
      · subst hk; simp
      · rw [if_neg hk, if_neg]
        intro h
        apply hk
        ext
        omega
    | inr l => simp [reduced_coordinate_projection, reduced_coordinate_embedding]
  | inr l =>
    cases i' with
    | inl k' => simp [reduced_coordinate_projection, reduced_coordinate_embedding]
    | inr l' => simp [reduced_coordinate_projection, reduced_coordinate_embedding, successor_index_selector, Pi.single_apply, Fin.ext_iff]

theorem kernel_span_decomposition {N ℓ s : ℕ} (hs : s ≤ N) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (d : X N ℓ)
    (hd : reduced_coordinate_projection A s d = 0) : ∃ c : Fin s → ℂ, d = ∑ k : Fin s, c k • lift_basis_vector (ℓ := ℓ) A k := by
  have h2 : d.2 = 0 := by funext l; exact congrFun hd (Sum.inr l)
  have h1 : ∀ i : Fin N, s ≤ (i : ℕ) → A d.1 i = 0 := by
    intro i hi
    have := congrFun hd (Sum.inl ⟨i - s, by omega⟩)
    simp only [reduced_coordinate_projection, Sum.elim_inl, Pi.zero_apply] at this
    convert this using 2
    ext
    simp only
    omega
  refine ⟨fun k => A d.1 ⟨k, by omega⟩, ?_⟩
  ext1
  · apply A.injective
    simp only [Prod.fst_sum, Prod.smul_fst, lift_basis_vector, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, successor_index_selector, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : (i : ℕ) < s
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (Fin.ext h.symm)
      · simp
    · rw [h1 i (by omega), Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      have := k.isLt
      omega
  · simp [h2, lift_basis_vector, Prod.snd_sum]

theorem determinant_extension_formula {V : Type} [AddCommGroup V] [Module ℂ V] {s : ℕ} (h : V →ₗ[ℂ] ℂ)
    (L : Fin s → V →ₗ[ℂ] ℂ) (u : Fin s → V) (v0 w : V) (c : Fin s → ℂ)
    (boolean_component_weight : v0 = w - ∑ k, c k • u k) (hw : ∀ j, L j w = 0) :
    (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)).det =
      h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
  classical
  let M₀ : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun a b => a.elim (h (b.elim w u)) fun j => L j (b.elim w u)
  let B : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun b' b => b.elim (b'.elim 1 fun k => -c k) fun k => if b' = some k then 1 else 0
  have hM : (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)) = M₀ * B := by
    ext a b
    simp only [Matrix.mul_apply, M₀, B, Matrix.of_apply, Fintype.sum_option]
    cases a <;> cases b <;>
      simp [boolean_component_weight, map_sum, map_smul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]
  have hB : B.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) B, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hsub : ((B.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix Fin.succ
        (Fin.succAbove 0)) = 1 := by
      ext i j
      simp [B, Matrix.one_apply]
    rw [hsub]
    simp [B]
  have h_continuous_bound : M₀.det = h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) M₀, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hsub : ((M₀.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix (Fin.succAbove 0)
        Fin.succ) = Matrix.of fun j k : Fin s => L j (u k) := by
      ext i j
      simp [M₀]
    rw [hsub]
    simp [M₀, hw]
  rw [hM, Matrix.det_mul, hB, mul_one, h_continuous_bound]

theorem implicit_function_construction_arg_directional_derivative_foundation {N ℓ s : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (hs : s ≤ N) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ j, P j (π.arg m x) = 0)
    (left_kernel_of_one_minus_eps : jacobian_determinant_analytic_properties_cover_refinement π A P m x ≠ 0) :
    ∃ Ψ : (reduced_index_type N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ definable_by_bounded_degree_polynomials π P m ∧ reduced_coordinate_projection A s (Ψ y) = reduced_coordinate_projection A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : reduced_index_type N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * jacobian_determinant_analytic_properties_cover_refinement π A P m (Ψ y) =
            bordered_determinant_analytic_properties_cover_refinement π A P h m i (Ψ y) := by
  classical
  have gauss_theta_witness : ∀ j, AnalyticAt ℂ (compose_polynomial_with_arg π P m j) x := fun j => (hP j).comp (arg_map_analytic π m x)
  let embed_left_real : X N ℓ →L[ℂ] (reduced_index_type N s ℓ → ℂ) := LinearMap.toContinuousLinearMap (linear_map_from_equivalence_to_reduced_coordinates A s)
  have h_base_param_eq : ∀ z, embed_left_real z = reduced_coordinate_projection A s z := fun z => rfl
  let F : X N ℓ → (Fin s → ℂ) × (reduced_index_type N s ℓ → ℂ) := fun z => (fun j => compose_polynomial_with_arg π P m j z, embed_left_real z)
  have h_theta_zero_linear : ∀ z, F z = (fun j => compose_polynomial_with_arg π P m j z, reduced_coordinate_projection A s z) := fun z => rfl
  have hFa : AnalyticAt ℂ F x := (AnalyticAt.pi gauss_theta_witness).prod (embed_left_real.analyticAt x)
  let F' : X N ℓ →L[ℂ] (Fin s → ℂ) × (reduced_index_type N s ℓ → ℂ) :=
    (ContinuousLinearMap.pi fun j => fderiv ℂ (compose_polynomial_with_arg π P m j) x).prod embed_left_real
  have hF' : HasFDerivAt F F' x :=
    (hasFDerivAt_pi.2 fun j => (gauss_theta_witness j).differentiableAt.hasFDerivAt).prodMk embed_left_real.hasFDerivAt
  have h_mat : ∀ v : X N ℓ, reduced_coordinate_projection A s v = 0 → (∀ j, fderiv ℂ (compose_polynomial_with_arg π P m j) x v = 0) → v = 0 := by
    intro v hb hj
    obtain ⟨c, hd⟩ := kernel_span_decomposition hs A v hb
    have alg_hom_result : Matrix.mulVec (Matrix.of fun j k : Fin s => fderiv ℂ (compose_polynomial_with_arg π P m j) x (lift_basis_vector A k)) c = 0 := by
      funext j
      have := hj j
      rw [hd] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero left_kernel_of_one_minus_eps alg_hom_result
    rw [hd, hc0]
    simp
  have hinj : Function.Injective (F' : X N ℓ →ₗ[ℂ] (Fin s → ℂ) × (reduced_index_type N s ℓ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v boolean_component_weight
    simp only [ContinuousLinearMap.coe_coe, F', ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at boolean_component_weight
    exact h_mat v boolean_component_weight.2 fun j => congrFun boolean_component_weight.1 j
  have hdim : Module.finrank ℂ (X N ℓ) =
      Module.finrank ℂ ((Fin s → ℂ) × (reduced_index_type N s ℓ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  let e : X N ℓ ≃L[ℂ] (Fin s → ℂ) × (reduced_index_type N s ℓ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he : (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (reduced_index_type N s ℓ → ℂ)) = F' := by
    exact ContinuousLinearMap.ext fun v => rfl
  have factorization_eq_2 : HasFDerivAt F (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (reduced_index_type N s ℓ → ℂ)) x := he ▸ hF'
  have hFc : ContDiffAt ℂ ω F x := hFa.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := hFc.localInverse factorization_eq_2 hn
  have w_analytic_at : AnalyticAt ℂ G (F x) := (hFc.to_localInverse factorization_eq_2 hn).analyticAt
  have scaled_denominator_result : G (F x) = x := hFc.localInverse_apply_image factorization_eq_2 hn
  have h_extra_48 : ∀ᶠ q in 𝓝 (F x), F (G q) = q :=
    (hFc.hasStrictFDerivAt' factorization_eq_2 hn).eventually_right_inverse
  let Ψ : (reduced_index_type N s ℓ → ℂ) → X N ℓ := fun y => G (F x + ((0 : Fin s → ℂ), y))
  have h_nonzero_9 : F x = ((0 : Fin s → ℂ), reduced_coordinate_projection A s x) := by
    rw [h_theta_zero_linear]
    congr 1
    funext j
    exact one_point_weighted_sum_probabilistic_independence_bounds j
  have h_separation_4 : Tendsto (fun y : reduced_index_type N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) (𝓝 0) (𝓝 (F x)) := by
    have : Continuous (fun y : reduced_index_type N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) := by fun_prop
    have h := this.tendsto 0
    rwa [Prod.mk_zero_zero, add_zero] at h
  have h_analytic_at_zero_5 : AnalyticAt ℂ Ψ 0 := by
    have hc : AnalyticAt ℂ (fun y : reduced_index_type N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) 0 :=
      analyticAt_const.add (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp_of_eq w_analytic_at hc (by simp)
  have has_fderiv_at : Ψ 0 = x := by
    show G (F x + ((0 : Fin s → ℂ), (0 : reduced_index_type N s ℓ → ℂ))) = x
    rw [Prod.mk_zero_zero, add_zero]
    exact scaled_denominator_result
  have h_eventually_f : ∀ᶠ y in 𝓝 (0 : reduced_index_type N s ℓ → ℂ), F (Ψ y) = ((0 : Fin s → ℂ), reduced_coordinate_projection A s x + y) := by
    filter_upwards [h_separation_4.eventually h_extra_48] with y hy
    show F (G (F x + ((0 : Fin s → ℂ), y))) = _
    rw [hy, h_nonzero_9]
    simp
  have h_analytic_nearby : ∀ᶠ z in 𝓝 x, ∀ j, AnalyticAt ℂ (compose_polynomial_with_arg π P m j) z :=
    eventually_all.2 fun j => (gauss_theta_witness j).eventually_analyticAt
  have h_tendsto_11 : Tendsto Ψ (𝓝 0) (𝓝 x) := by
    have := h_analytic_at_zero_5.continuousAt.tendsto
    rwa [has_fderiv_at] at this
  have homogeneous_poly_deriv_at_zero : ∀ᶠ y in 𝓝 (0 : reduced_index_type N s ℓ → ℂ), ∀ v, reduced_coordinate_projection A s (fderiv ℂ Ψ y v) = v ∧
      ∀ j, fderiv ℂ (compose_polynomial_with_arg π P m j) (Ψ y) (fderiv ℂ Ψ y v) = 0 := by
    filter_upwards [h_eventually_f.eventually_nhds, h_analytic_at_zero_5.eventually_analyticAt, h_tendsto_11.eventually h_analytic_nearby]
      with y hy hya primitive_recursive_primitive_recursive_approximation_3 v
    have h_directed := hya.differentiableAt
    constructor
    · have h1 : (fun y' => embed_left_real (Ψ y')) =ᶠ[𝓝 y] fun y' => reduced_coordinate_projection A s x + y' := by
        filter_upwards [hy] with y' hy'
        rw [h_theta_zero_linear] at hy'
        exact congrArg Prod.snd hy'
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => embed_left_real (Ψ y')) (embed_left_real.comp (fderiv ℂ Ψ y)) y :=
        embed_left_real.hasFDerivAt.comp y h_directed.hasFDerivAt
      rw [h3.fderiv, fderiv_const_add, fderiv_fun_id] at h2
      simpa [h_base_param_eq] using congrArg (fun L => L v) h2
    · intro j
      have h1 : (fun y' => compose_polynomial_with_arg π P m j (Ψ y')) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hy] with y' hy'
        rw [h_theta_zero_linear] at hy'
        exact congrFun (congrArg Prod.fst hy') j
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => compose_polynomial_with_arg π P m j (Ψ y'))
          ((fderiv ℂ (compose_polynomial_with_arg π P m j) (Ψ y)).comp (fderiv ℂ Ψ y)) y :=
        (primitive_recursive_primitive_recursive_approximation_3 j).differentiableAt.hasFDerivAt.comp y h_directed.hasFDerivAt
      rw [h3.fderiv, fderiv_const_apply] at h2
      simpa using congrArg (fun L => L v) h2
  refine ⟨Ψ, h_analytic_at_zero_5, has_fderiv_at, ?_, ?_, ?_⟩
  · intro v v' h_mul_self_sqrt
    have h1 := (homogeneous_poly_deriv_at_zero.self_of_nhds v).1
    have h2 := (homogeneous_poly_deriv_at_zero.self_of_nhds v').1
    rw [← h1, ← h2, h_mul_self_sqrt]
  · filter_upwards [h_eventually_f] with y hy
    rw [h_theta_zero_linear] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    exact ⟨fun j => congrFun h1 j, h2⟩
  · intro h i
    filter_upwards [homogeneous_poly_deriv_at_zero, h_analytic_at_zero_5.eventually_analyticAt] with y hy hya
    have hb := (hy (Pi.single i 1)).1
    have hP0 := (hy (Pi.single i 1)).2
    have hL : fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) = h (fderiv ℂ Ψ y (Pi.single i 1)) := by
      have h3 : HasFDerivAt (fun y' => h (Ψ y'))
          ((LinearMap.toContinuousLinearMap h).comp (fderiv ℂ Ψ y)) y :=
        (LinearMap.toContinuousLinearMap h).hasFDerivAt.comp y hya.differentiableAt.hasFDerivAt
      rw [h3.fderiv]
      rfl
    obtain ⟨c, hc⟩ := kernel_span_decomposition hs A (fderiv ℂ Ψ y (Pi.single i 1) - reduced_coordinate_embedding A s i)
      (by rw [linear_map_sub_arg_directional_derivative_foundation, hb, linear_map_single_eq_one, sub_self])
    rw [hL]
    exact (determinant_extension_formula h (fun j => (fderiv ℂ (compose_polynomial_with_arg π P m j) (Ψ y) : X N ℓ →ₗ[ℂ] ℂ))
      (fun k => lift_basis_vector A k) (reduced_coordinate_embedding A s i) (fderiv ℂ Ψ y (Pi.single i 1)) c
      (by rw [← hc, sub_sub_cancel]) hP0).symm

end

end arg_directional_derivative_foundation

open Filter Topology

theorem main_local_analytic_chart_result : local_analytic_chart_condition := by
  intro N ℓ s T hT S π A P hB height_bound_witness
  obtain ⟨hs, h_sieve_bound_4, hP⟩ := height_bound_witness
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w ∧ ∀ᶠ w' in 𝓝 w,
      P j w' = P j (w'.1, w'.2.1, A.symm (truncate_below (j : ℕ) (A w'.2.2)))} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j =>
      ((hP j).1.eventually_analyticAt).and (Filter.Eventually.eventually_nhds (hP j).2.1)
  have h_main_implication_6 := arg_directional_derivative_foundation.arg_preimage_neighborhood_dense T hT S π hB h_sieve_bound_4 hU
  have cumulative_implication_4 : is_pull_family S (fun m x => ∀ j, P j (π.arg m x) = 0 ∧
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (successor_index_selector N j)) ≠ 0) := by
    filter_upwards [eventually_all.2 fun j => (hP j).2.2.2] with m hm x hx j using hm j x hx
  filter_upwards [h_main_implication_6, cumulative_implication_4] with m hm1 exponential_inverse_for_level_two x hx
  have cone_satisfaction := hm1 x hx
  have left_kernel_of_one_minus_eps : jacobian_determinant_analytic_properties_cover_refinement π A P m x ≠ 0 := by
    rw [arg_directional_derivative_foundation.product_fderiv_invariant_factorization π A P m x (fun j => (cone_satisfaction j).1.differentiableAt) (fun j => (cone_satisfaction j).2)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (exponential_inverse_for_level_two x hx j).2
  exact ⟨left_kernel_of_one_minus_eps, arg_directional_derivative_foundation.implicit_function_construction_arg_directional_derivative_foundation π A P hs m x (fun j => (cone_satisfaction j).1) (fun j => (exponential_inverse_for_level_two x hx j).1) left_kernel_of_one_minus_eps⟩

namespace arg_directional_derivative_foundation

noncomputable section

def extend_partition_of_unity {ℓ : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (n : ℕ) (μ : ℕ → Fin n → ℂ) (hμ : Tendsto μ good_element_structure_graded_factorization_step (𝓝 0)) :
    valid_params_probabilistic_independence_bounds ℓ where
  r := π.r + n
  p := π.p
  lam m := Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  c_is_nonzero := π.c_is_nonzero
  tendsto_lambda_real_valued := by
    refine tendsto_pi_nhds.2 fun q => ?_
    induction q using Fin.addCases with
    | left q => simpa using tendsto_pi_nhds.1 π.tendsto_lambda_real_valued q
    | right q => simpa using tendsto_pi_nhds.1 hμ q

def basis_element_selector {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : reduced_index_type N s ℓ) (b : Option (Fin s)) :
    X N ℓ :=
  b.elim (reduced_coordinate_embedding A s i) fun k => lift_basis_vector A k

def determinant_with_perturbation {N ℓ s : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (i : reduced_index_type N s ℓ) (product_triple_homomorphism : Option (Fin s) → ℂ)
    (w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (w.1 (Fin.natAdd π.r ((finSuccEquiv s).symm b)) + product_triple_homomorphism b) fun j =>
      evaluated_family_in_kernel π (P j) (basis_element_selector A i b) ((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2)).det

theorem analytic_det_arg_directional_derivative_foundation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type}
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) (w_is_grade_zero : E)
    (hM : ∀ a b, AnalyticAt ℂ (fun w => M w a b) w_is_grade_zero) :
    AnalyticAt ℂ (fun w => (M w).det) w_is_grade_zero := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM _ _)

theorem analytic_perturbed_determinant {N ℓ s : ℕ} (π : valid_params_probabilistic_independence_bounds ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (i : reduced_index_type N s ℓ) (product_triple_homomorphism : Option (Fin s) → ℂ)
    (hP : ∀ j, AnalyticAt ℂ (P j) 0) : AnalyticAt ℂ (determinant_with_perturbation π A P i product_triple_homomorphism) 0 := by
  classical
  have h_vf_bound : AnalyticAt ℂ (fun w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ) =>
      (((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2) : π.W N)) 0 := by
    refine (AnalyticAt.pi fun q => ?_).prod (AnalyticAt.prod ?_ ?_)
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
        (Fin.castAdd (s + 1) q)).comp (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.snd ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
  unfold determinant_with_perturbation
  refine analytic_det_arg_directional_derivative_foundation _ 0 fun a b => ?_
  cases a with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
      (Fin.natAdd π.r ((finSuccEquiv s).symm b))).comp
        (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0).add analyticAt_const
  | some j =>
    simp only [Matrix.of_apply, Option.elim_some]
    exact AnalyticAt.comp_of_eq (arg_directional_deriv_analytic π (P j) (basis_element_selector A i b) (hP j)) h_vf_bound rfl

theorem bounded_sequence_converges {ι : Type} [Fintype ι] (ρ : ℕ → ι → ℂ) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ∃ product_triple_homomorphism, Tendsto ρ good_element_structure_graded_factorization_step (𝓝 product_triple_homomorphism) := by
  obtain ⟨product_triple_homomorphism, -, h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun m => by simpa using hρ m))
  refine ⟨product_triple_homomorphism, ?_⟩
  rw [Ultrafilter.coe_map] at h
  exact h

end

end arg_directional_derivative_foundation

theorem secondary_bordered_determinant_growth_result : bordered_determinant_growth_condition := by
  intro N ℓ s T hT S π A P hB height_bound_witness h i
  classical
  obtain ⟨hs, h_sieve_bound_4, hP⟩ := height_bound_witness
  obtain ⟨γ, h_diag_bound_2, ρ, hρ, num_den_bound⟩ : ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧ ∃ ρ : ℕ → Option (Fin s) → ℂ,
      (∀ m b, h m (arg_directional_derivative_foundation.basis_element_selector A i b) = γ m * ρ m b) ∧ ∀ m, ‖ρ m‖ ≤ 1 := by
    let a : ℕ → Option (Fin s) → ℂ := fun m b => h m (arg_directional_derivative_foundation.basis_element_selector A i b)
    have kernel_nonzero : ∀ m, (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ)) ≠ 0 := by
      intro m
      split_ifs with hz
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine ⟨fun m => if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ), kernel_nonzero,
      fun m => (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m, fun m b => ?_, fun m => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (kernel_nonzero m)]
    · by_cases hz : a m = 0
      · simp [hz]
      · show ‖(if a m = 0 then (1 : ℂ) else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m‖ ≤ 1
        rw [if_neg hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨product_triple_homomorphism, h_final_bound_4⟩ := arg_directional_derivative_foundation.bounded_sequence_converges ρ num_den_bound
  let μ : ℕ → Fin (s + 1) → ℂ := fun m q => ρ m (finSuccEquiv s q) - product_triple_homomorphism (finSuccEquiv s q)
  have hμ : Tendsto μ good_element_structure_graded_factorization_step (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have := (tendsto_pi_nhds.1 h_final_bound_4 (finSuccEquiv s q)).sub_const (product_triple_homomorphism (finSuccEquiv s q))
    simpa using this
  let h_pi_prop := arg_directional_derivative_foundation.extend_partition_of_unity π (s + 1) μ hμ
  refine ⟨h_pi_prop, arg_directional_derivative_foundation.determinant_with_perturbation π A P i product_triple_homomorphism, h_sieve_bound_4,
    arg_directional_derivative_foundation.analytic_perturbed_determinant π A P i product_triple_homomorphism (fun j => (hP j).1), γ, h_diag_bound_2, ?_⟩
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j => (hP j).1.eventually_analyticAt
  filter_upwards [arg_directional_derivative_foundation.arg_preimage_neighborhood_dense T hT S π hB h_sieve_bound_4 hU] with m hm x hx
  have hy : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (P j) (π.arg m y) :=
    (arg_directional_derivative_foundation.arg_map_analytic π m x).continuousAt.tendsto.eventually
      (eventually_all.2 fun j => (hm x hx j).eventually_analyticAt)
  filter_upwards [hy] with y hy'
  let matrix_def_2 : Matrix (Option (Fin s)) (Option (Fin s)) ℂ := Matrix.of fun a b =>
    a.elim (ρ m b) fun j => arg_directional_derivative_foundation.evaluated_family_in_kernel π (P j) (arg_directional_derivative_foundation.basis_element_selector A i b) (π.arg m y)
  have hΦ : arg_directional_derivative_foundation.determinant_with_perturbation π A P i product_triple_homomorphism (h_pi_prop.arg m y) = matrix_def_2.det := by
    rw [show h_pi_prop.arg m y = (Fin.append (π.lam m) (μ m), π.nonunit_iff_valuation_lt_one m y.2, y.1) from rfl]
    unfold arg_directional_derivative_foundation.determinant_with_perturbation
    congr 1
    ext a b
    cases a with
    | none => simp [matrix_def_2, μ]
    | some j => simp [matrix_def_2, valid_params_probabilistic_independence_bounds.arg]
  have hD : bordered_determinant_analytic_properties_cover_refinement π A P (h m) m i y = (matrix_def_2.updateRow none (γ m • matrix_def_2 none)).det := by
    unfold bordered_determinant_analytic_properties_cover_refinement
    congr 1
    ext a b
    cases a with
    | none =>
      simp only [Matrix.of_apply, Option.elim_none, Matrix.updateRow_self, Pi.smul_apply,
        smul_eq_mul, matrix_def_2]
      exact hρ m b
    | some j =>
      rw [Matrix.updateRow_ne (by simp)]
      simp only [Matrix.of_apply, Option.elim_some, matrix_def_2]
      exact arg_directional_derivative_foundation.fderiv_arg_composition_eq_explicit π m (P j) y (arg_directional_derivative_foundation.basis_element_selector A i b) (hy' j).differentiableAt
  rw [hD, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hΦ]

end ideal_geometry_conjectures.F
