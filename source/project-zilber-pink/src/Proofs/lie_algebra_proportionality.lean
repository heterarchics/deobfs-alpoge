import Proofs.germ_theta_series_lie_algebra

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

theorem proportional_ratios_equal_theta_series_lie_algebra {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (c k : κ) : y k / y c = x k / x c := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]
theorem nonzero_equivalence {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) {c : κ} (h0 : x c ≠ 0) : y c ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs h0
theorem proportional_ratios {A κ : Type} (θ : A → κ → ℂ) {c : κ} {a : A} (h0 : θ a c ≠ 0) : valid_params_probabilistic_independence_bounds (θ a) (F.proportional_entries_from θ c a) :=
  ⟨_, inv_ne_zero h0, is_rat_int_smul θ c a⟩
theorem is_bounded_degree_poly_eval.lift_zero_mem {ι : Type} {K : Subfield ℂ} {f : (ι → ℂ) → ℂ} (h : is_bounded_degree_poly_eval K f) {x : ι → ℂ} (hx : ∀ i, x i ∈ K) : f x ∈ K := by
  obtain ⟨P, o, e⟩ := h
  rw [e, eval_eq]
  exact sum_mem fun m _ => mul_mem (o m) (prod_mem fun i _ => pow_mem (hx i) _)
theorem entries_in_subfield_from_sigma_times_b_eq_a {n : Type} [Fintype n] [DecidableEq n] {E : Subfield ℂ} {σ A B : Matrix n n ℂ} (h : σ * B = A)
    (hd : B.det ≠ 0) (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) (i j : n) : σ i j ∈ E := by
  let A' : Matrix n n E := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix n n E := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have eA : E.subtype.mapMatrix A' = A := rfl
  have eB : E.subtype.mapMatrix B' = B := rfl
  have d' : B'.det ≠ 0 := fun e => hd (by rw [← eB, ← RingHom.map_det, e, map_zero])
  have e1 : B * E.subtype.mapMatrix B'⁻¹ = 1 := by rw [← eB, ← map_mul, mul_nonsing_inv _ (Ne.isUnit d'), map_one]
  have : σ = E.subtype.mapMatrix (A' * B'⁻¹) := by rw [map_mul, eA, ← h, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [this]; exact ((A' * B'⁻¹) i j).2
theorem bounded_degree_polynomial_evaluation {M n ω : ℕ} {𝒥 : local_chart_data_theta_series_lie_algebra g r M} (K : Subfield ℂ) (ε : Bool) (i j : Fin (g + r)) :
    is_bounded_degree_poly_eval K fun x : growth_param_conditions 𝒥 n ω → ℂ => linear_combination_of_evaluations x ε i j := (is_bounded_degree_poly_eval.projection_2 _).add (is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 _ fun _ => (is_bounded_degree_poly_eval.projection_2 _).mul (is_bounded_degree_poly_eval.projection_2 _))
theorem lie_algebra_meet_preserves_relation {G : ℕ} {α : matrix_over G ℚ} {𝔩 coset_elem 𝔨 h_finite_sub : Lie G} (h : compatible_data α 𝔩 coset_elem) (h' : compatible_data α 𝔨 h_finite_sub) : compatible_data α (𝔩 ⊓ 𝔨) (coset_elem ⊓ h_finite_sub) :=
  fun A => and_congr (h A) (h' A)

theorem existence_of_local_system (k : transcendence_rank_axioms_bundle) {M n ω : ℕ} {𝒥 : local_chart_data_theta_series_lie_algebra g r M} {x : growth_param_conditions 𝒥 n ω → ℂ}
    (tan : ∀ P, Over 𝒥.k₀ P → eval (fun k => x (inl k)) P = 0 → ∀ j,
      ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0)
    (inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0) :
    ∃ (jacobian_criterion_structure : Fin n → Derivation ℚ ℂ ℂ) (C : Subfield ℂ), (∀ t, t ∈ C ↔ ∀ j, jacobian_criterion_structure j t = 0) ∧ IsAlgClosed C ∧ 𝒥.k₀ ≤ C ∧
      (∀ j i, jacobian_criterion_structure j (x (inl (inl i))) = x (inr (inl (j, i)))) ∧ (∀ e, x (inl (inr e)) ∈ C) ∧
      LinearIndependent ℂ (fun j i => jacobian_criterion_structure j (x (inl (inl (inr (inl i)))))) ∧
      n ≤ algebraic_independence_degree C (fun i => x (inl (inl (inr (inl i))))) ∧
      ∀ (y : ℂ) (Q : MvPolynomial (Option (coefficient_sum_type g r M)) ℂ), Over F.algebraic_closure_Q_in_C Q →
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) Q = 0 → ∀ j,
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv none Q) * jacobian_criterion_structure j y +
          ∑ i, eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv (some i) Q) *
            x (inr (inl (j, inr (inl i)))) = 0 := by
  choose jacobian_criterion_structure d1 d2 using fun j => k.theta_log_deriv_alg.1 _ 𝒥.k₀ _ _ fun P o h => tan P o h j
  obtain ⟨C, c1, c2, abs_le_one_cases, main_result_step_three⟩ := k.theta_log_deriv_alg.2 n jacobian_criterion_structure
  have d3 : ∀ j i, jacobian_criterion_structure j (x (inl (inl i))) = x (inr (inl (j, i))) := fun j i => d2 j (inl i)
  have li : LinearIndependent ℂ (fun j i => jacobian_criterion_structure j (x (inl (inl (inr (inl i)))))) :=
    linear_independent_iff_dual_exists.2 ⟨fun j i => x (inr (inr (inr (j, i)))), fun j j' => by simp only [d3]; exact inv j j'⟩
  refine ⟨jacobian_criterion_structure, C, c1, c2, fun t ht => (c1 t).2 fun j => d1 j t ht, d3, fun e => (c1 _).2 fun j => d2 j (inr e), li,
    main_result_step_three _ _ li, fun y Q o h j => ?_⟩
  have := abs_le_one_cases _ Q (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (o.mono (algebraic_closure_le_intermediate C)) j
  rw [h, map_zero, Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some, d3] at this
  exact this.symm

set_option maxHeartbeats 800000 in
theorem ultrafilter_limit_induction_step_theta_series_lie_algebra_4 (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (finite_chart_cover_3 : finite_chart_cover) (inverse_p_power_tendsto_zero : chart_compatibility_condition_theta_series_lie_algebra) (gl_int_to_matrix_R : germ_existence_statement) : separation_implies_finiteness := by
  intro g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (b.base_data_prop g) (chain_threshold_structure.tower_le_prod (b.spectral_dim_formula g) (chain_threshold_structure.tower_le_prod (b.subgroup_lift g) (finite_chart_cover_3 g)))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, al, pr, as⟩ r 𝔲 D 𝔮 𝒰 p z hu z0 hp
  obtain ⟨𝒮, sieve_existence, h_cancel_3, matrix_mul_right_cancel⟩ := as r
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation, sl2_triple_structure_matrix_determinant_diophantine_approximation⟩ := exists_rational_basis_spanning_complex_subspace 𝔲
  have hs : D.Spec := (al r 𝔲 D).1
  have graded_alg_hom_iterated := b.ps_val_galois g r M c 𝒯 hg
  have weighted_matrix_sum := b.transc_rank_props g r M c 𝒯 hg
  obtain ⟨⟨hl_bound, hm⟩, hd⟩ := b.exists_reduction_family_2 g r M c 𝒯 hg
  have pl := fun p : ℕ → triplet_structure (g + r) => inverse_p_power_tendsto_zero g r M c 𝒯 hg F.algebraic_closure_Q_in_C 𝒰 p inferInstance le_rfl
  have dim_rank_eq : ∀ 𝔲 (D : cell_lifting_data g r M 𝔲), ∀ T ∈ extended_siegel_domain g r, D.height_of_evaluation T = rank_in_subset F.algebraic_closure_Q_in_C (D.θ T) := fun 𝔲 D T hT =>
    (((weighted_matrix_sum 𝔲 D).2.1 F.algebraic_closure_Q_in_C).2.2 T hT).2.2.1 inferInstance
  have pc : ∀ γ ∈ star_preserves_lie_bracket g r M, ∀ T ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (co M T) (co M (multiplicative_action_instance γ.1 T)) := fun γ h => ((graded_alg_hom_iterated.mem γ).1 h).2
  obtain ⟨𝒥, jacket_instance, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun 𝒥 m => ∃ ω ∈ Set.Iic (product_height 𝔮 (p 0)),
      ∃ T x, Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S T x) sieve_existence).1 (Eventually.of_forall fun m => by
    have := gl_int_to_matrix_R hg hs hu matrix_mul_right_cancel S1 sl2_triple_structure_matrix_determinant_diophantine_approximation (hp m).1
    rwa [(hp m).2, (hp 0).1.rank_formula_two_times_dim l (hp m).1] at this)
  obtain ⟨ω, -, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).1 ev
  obtain ⟨X, hT, log2_color_count⟩ := ultrafilter_choice (α := triplet_structure (g + r) × (growth_param_conditions 𝒥 (z + Module.finrank ℚ 𝔲) ω → ℂ)) (P := fun y => y.1 ∈ extended_siegel_domain g r)
    (Q := fun m y => Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S y.1 y.2) (ev.mono fun m ⟨T, x, h⟩ => ⟨(T, x), h.adm.1, h⟩)
  obtain ⟨T, x, rfl⟩ : ∃ (T : ℕ → _) (x : ℕ → _), X = fun m => (T m, x m) := ⟨fun m => (X m).1, fun m => (X m).2, rfl⟩
  simp only at hT log2_color_count
  clear ev
  have h_frame_k_eq := 𝒥.finsupp_of_tuple.2
  have a2_2 : ∀ᶠ m in (𝒰 : Filter ℕ), (fun i => x m (inl (inl (inr (inl i))))) = F.proportional_entries_from (co M) 𝒥.c₀ (T m) :=
    log2_color_count.mono fun m h => funext fun i => h.val _
  have lc : ∀ᶠ m in (𝒰 : Filter ℕ), D.unit_avoidance_subset F.algebraic_closure_Q_in_C (T m) = D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m) ∧
      rank_in_subset F.algebraic_closure_Q_in_C (co M (T m)) ≤ z + Module.finrank ℚ 𝔲 := (log2_color_count.and a2_2).mono fun m ⟨h, e⟩ => by
    obtain ⟨-, C, -, c2, -, -, -, -, main_classification_result, -⟩ := existence_of_local_system k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    rw [e] at main_classification_result
    have r1 := main_classification_result.trans (normalized_invariant_le_original k.hRK C n0)
    have r2 := ((k.hRK _ _ F.algebraic_closure_Q_in_C _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 C (algebraic_closure_le_intermediate C)).1
    have minimum_exponential_sum_implies_zero_derivative := (((weighted_matrix_sum 𝔲 D).2.1 F.algebraic_closure_Q_in_C).2.2 _ (hT m)).2.1
    have sub : D.unit_avoidance_subset F.algebraic_closure_Q_in_C (T m) ⊆ D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m) := trunc_sub_x (fiber_is_in_equivalence_class _ _ _ _) h.loc
    have fin24_to_fin4_integer_table : D.height_of_evaluation (T m) ≤ D.height_of_evaluation (p m) := D.degree_monotone_in_subset G sub
    have etale_lifting_2 := dim_rank_eq _ D _ (hT m)
    have invariant_poly_extension := (hp m).2
    refine ⟨?_, by omega⟩
    by_contra kernel_nonzero
    have lie_adjoint_and_bilinear_forms := (G.f.lie_adjoint_bilinear_forms _ _ _ D.θ D.𝒯 D.model).2 (weighted_matrix_sum 𝔲 D).1 F.algebraic_closure_Q_in_C inferInstance
    have : D.height_of_evaluation (T m) < D.height_of_evaluation (p m) := ((G.f.height_bound_implies_2 _ _ _ (D.bdd_above_implies G)).2.2.2.2 _ (lie_adjoint_and_bilinear_forms _ (hT m)).1).2 _ (lie_adjoint_and_bilinear_forms _ (hp m).1.1).1
      (sub.ssubset_of_ne kernel_nonzero)
    omega
  obtain ⟨⟨ξ, hξ⟩, padic_matrix_limit_exists⟩ := k.deg_preserving_emb _ 𝒥.k₀ 𝒰 x 𝒥.finsupp_of_tuple.1
  obtain ⟨jacobian_criterion_structure, C, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, main_result_final, -, secondary_classification_result⟩ := existence_of_local_system k (x := ξ) (fun P o h j =>
    ((is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 _ fun i => (is_bounded_degree_poly_eval.ev (o.over_partial_derivative i) fun _ => is_bounded_degree_poly_eval.projection_2 _).mul
      (f' := fun x => Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) i)
      (by cases i; exacts [is_bounded_degree_poly_eval.projection_2 _, is_bounded_degree_poly_eval.const (zero_mem _)])).ultralimit hξ).2
      ((log2_color_count.and (((is_bounded_degree_poly_eval.ev o fun _ => is_bounded_degree_poly_eval.projection_2 _).ultralimit hξ).1 h)).mono fun m y => y.1.tan P o y.2 j))
    fun j j' => (((is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 _ fun _ => (is_bounded_degree_poly_eval.projection_2 _).mul (is_bounded_degree_poly_eval.projection_2 _)).eq (is_bounded_degree_poly_eval.const (by
      split_ifs; exacts [one_mem _, zero_mem _])) hξ).2 (log2_color_count.mono fun m y => y.inv j j'))
  obtain ⟨T₁, m1, e1, 𝔫, n1, shift_two, degree_triple, ⟨T₀, w_is_grade_zero, t0⟩, triple_product_cubic_bound⟩ := h_cancel_3 𝒥 jacket_instance _ (fun i => ξ (inl (inl i))) jacobian_criterion_structure C c1 abs_le_one_cases (by omega)
    (fun P o hP j => by
      simp only [main_result_step_three]
      refine ((is_bounded_degree_poly_eval.ev o (e := fun x => Sum.elim (fun i => x (inl (inl i))) fun i => x (inr (inl (j, i))))
        fun i => by cases i <;> exact is_bounded_degree_poly_eval.projection_2 _).ultralimit hξ).2 (log2_color_count.mono fun m y => ?_)
      obtain ⟨Δ, one_le_y_x, y2⟩ := y.lattice_eigenvalue_bound j
      simp only [y.val, y2]
      exact hP _ y.mem Δ one_le_y_x) main_result_final
  obtain ⟨one_le_I_one, one_le_two_pow_nat, -⟩ := 𝒥.op _ m1
  have h_limit_point : limit_point_condition F.algebraic_closure_Q_in_C 𝒰 (fun m => F.proportional_entries_from (co M) 𝒥.c₀ (T m)) (F.proportional_entries_from (co M) 𝒥.c₀ T₁) := fun P o => by
    rw [e1, hξ.comp (fun i => inl (inl (inr (inl i)))) P (o.mono h_frame_k_eq)]
    exact eventually_congr (a2_2.mono fun m e => by simp only [e])
  have L1 := ((pl T hT).2 𝔲 D).1 T₁ one_le_I_one _ one_le_two_pow_nat h_limit_point
  have cS := cell_lifting_data.spec_gives_finite_vanishing G hs (⟨𝔮, p 0, (hp 0).1, hu, rfl⟩ : D.is_toric_image_set _)
  obtain ⟨γ, hγ, 𝔟, matrix_conjugate, le, val_in_ring_of_int⟩ := triple_product_cubic_bound 𝔮 (p 0) (hp 0).1 (trunc_sub_x (uniform_eqicontinuity_widen_family (algebraic_closure_le_intermediate C)
    ((((weighted_matrix_sum 𝔲 D).2.1 F.algebraic_closure_Q_in_C).2.1 _).1 cS).1) (L1.lift_zero_mem cS (log2_color_count.mono fun m y => element_in_closure _ ((hp 0).1.kernel_membership_iff_stability.2 y.adm))))
  have h_witness_54 := bounded_element_satisfies_condition l hγ
  obtain ⟨-, t1, t2⟩ := approx_trace_zero G l h_witness_54 matrix_conjugate
  obtain ⟨sum_bounded_by_next_growth, -, opaque_implication_3, implies_four_properties⟩ := t2 T₁ one_le_I_one
  choose Δ h_smooth_obj h_alg_2 using shift_two
  obtain ⟨Λ, l1, choice_q_H_pi_bound⟩ := existence_of_nondegenerate_linear_form b.hB1 graded_alg_hom_iterated one_le_I_one one_le_two_pow_nat
  have hp' : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have representation_data_extension : pair_well_formed g 𝔲 ≤ 𝔫 := fun A hA => by
    obtain ⟨Y, hY, rfl⟩ := ((l.seminorm_axioms_2 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, idempotent_commutes_with_a⟩ := extended_structure_polynomial_ring_hom_triangulation Y hY
    refine (l.orbit_topology g r 𝔫 T₁ n1).2.2.2.2 Y ?_
    rw [idempotent_commutes_with_a]
    change block_embedding_linear_map_theta_series_lie_algebra g r _ ∈ _
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    have witt_trunc_lift : (corner_pair g ((Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x (S i)))).IsSymm := by
      simpa using (add_symmetric_preserves_properties l one_le_I_one (S := (Real.pi * I : ℂ)⁻¹ • real_cast_bound_at_level (map_to_real_x (S i)))
        ((((D.symm _ (S1 i)).map _).map _).smul _)).1.1.sub one_le_I_one.1
    have := choice_q_H_pi_bound _ ((symmetric_element_from_lie_action l n1 (h_smooth_obj (Fin.natAdd z i))).sub witt_trunc_lift) (by
      rw [map_sub, ← l1, ← l1, h_alg_2, sub_eq_zero]
      ext j
      rw [f_evaluation_formula l b.hB1 one_le_I_one _ (D.symm _ (S1 i)), e1, main_result_step_three]
      exact ((is_bounded_degree_poly_eval.projection_2 _).eq ((is_bounded_degree_poly_eval.const (SubfieldClass.ratCast_mem _ _)).mul (is_bounded_degree_poly_eval.projection_2 _)) hξ).2 (log2_color_count.mono fun m y => y.matrix_block_embedding i j))
    have e : block_embedding_linear_map_theta_series_lie_algebra g r (a i • real_cast_bound_at_level (map_to_real_x (S i))) = (a i * (Real.pi * I)) • Δ (Fin.natAdd z i) := by
      rw [sub_eq_zero.1 this]
      change _ = _ • block_embedding_linear_map_theta_series_lie_algebra g r _
      rw [← map_smul, smul_smul, mul_inv_cancel_right₀ hp']
    rw [e]; exact Submodule.smul_mem _ _ (h_smooth_obj _)
  have tower_one_lower_bound : z + Module.finrank ℚ 𝔲 ≤ product_height 𝔫 T₁ := by
    have : LinearIndependent ℂ fun j => (⟨Δ j, h_smooth_obj j⟩ : idempotent_trace_decomposition 𝔫 T₁) :=
      LinearIndependent.of_comp (Λ ∘ₗ (idempotent_trace_decomposition 𝔫 T₁).subtype) (by
        convert main_result_final using 1
        exact funext fun j => (l1 _).symm.trans (h_alg_2 j))
    have := this.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  have ack_monotone_add : algebraic_independence_degree C (fun e : grid_pair (g + r) => ξ (inl (inl (inl e)))) ≤ ω :=
    invariant_le_cardinality k.hRK (t := fun s => ξ (inr (inr (inl s)))) fun E hE ht e => by
      have lm : ∀ ε i j, linear_combination_of_evaluations ξ ε i j ∈ E := fun ε i j =>
        add_mem (hE (linear_bound_coefficient _)) (sum_mem fun s _ => mul_mem (ht s) (hE (linear_bound_coefficient _)))
      refine entries_in_subfield_from_sigma_times_b_eq_a (σ := Matrix.of fun i j => ξ (inl (inl (inl (i, j))))) ?_
        (((is_bounded_degree_poly_eval.det (bounded_degree_polynomial_evaluation _ true)).spectrum_ncard hξ).2 (log2_color_count.mono fun m y => y.det)) (lm false) (lm true) e.1 e.2
      ext i j
      refine ((is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun a => (is_bounded_degree_poly_eval.projection_2 (inl (inl (inl (i, a))))).mul (bounded_degree_polynomial_evaluation _ true a j)).eq
        (bounded_degree_polynomial_evaluation _ false i j) hξ).2 (log2_color_count.mono fun m y => ?_)
      simp only [y.val]
      exact congrFun (congrFun y.rel i) j
  have of_symm_c := pc γ hγ T₁ one_le_I_one
  have w_of_EE_identity : multiplicative_action_instance γ.1 T₀ ∈ shifted_set 𝔟 (multiplicative_action_instance γ.1 T₁) := opaque_implication_3 ▸ Set.mem_image_of_mem _ w_is_grade_zero
  have nz_witness : ∀ c i, co M (multiplicative_action_instance γ.1 T₀) i / co M (multiplicative_action_instance γ.1 T₀) c ∈ C := fun c i => by
    rw [proportional_ratios_equal_theta_series_lie_algebra (pc γ hγ T₀ w_is_grade_zero.1)]; exact t0 c i
  have L2 := L1.theta_proportionality val_in_ring_of_int.1 (D.theta_equivariance G l hγ one_le_I_one)
  have nb := sum_bounded_by_next_growth n1
  generalize multiplicative_action_instance γ.1 T₀ = T₂ at w_of_EE_identity nz_witness
  generalize multiplicative_action_instance γ.1 T₁ = q at val_in_ring_of_int implies_four_properties of_symm_c w_of_EE_identity L2 nb
  have ub := t1 𝔲 representation_data_extension
  have h_weight_meets_normalizer := val_in_ring_of_int.weight_meets_normalizer l nb
  refine ⟨𝔟, q, ub, le, h_weight_meets_normalizer, L2.congr (lc.mono fun m y => ⟨by rw [y.1]; exact element_in_own_fiber _ _ (hp m).1.1,
    by rw [← y.1]; exact element_in_own_fiber _ _ (hT m)⟩), by omega, fun h_lie_subalgebra theta_series_sub D₁ s => ?_⟩
  obtain ⟨q', theta_power_homogeneous_poly, ex_witness_2, alg⟩ : ∃ q' ∈ shifted_set 𝔟 q, good_sequence_properties h_lie_subalgebra q' ∧ algebraic_dependence_over_subfield_theta_series_lie_algebra ⊥ (D₁.θ q') (co M q') := by
    obtain ⟨q₀, x1, c0_prime_bound, -⟩ := s.ex q h_weight_meets_normalizer
    obtain ⟨⟨𝒵, -, integer_matrix_one⟩, total_scale⟩ := b.local_analytic_stratification g r M c 𝒯 hg theta_series_sub D₁
    obtain ⟨Z, -, one_point_weighted_sum_probabilistic_independence_bounds⟩ := integer_matrix_one q₀ c0_prime_bound.1
    obtain ⟨s1, -, -, Sf, -, iterated_ack_right_bound⟩ := total_scale Z q₀ one_point_weighted_sum_probabilistic_independence_bounds
    obtain ⟨e6_weight_finset, e7_weight_finset⟩ := iterated_ack_right_bound.self_of_nhdsWithin c0_prime_bound.1
    have y : q₀ + corner_pair g (Matrix.of (Sf q₀)) ∈ shifted_set (pair_well_formed g theta_series_sub) q₀ := by
      rw [(((l.orbit_stabilizer_axioms_2 g r).2.2 _ c0_prime_bound.1).2.2.2.2.2 theta_series_sub D₁.symm).2.2.2]; exact ⟨_, e6_weight_finset, rfl⟩
    exact ⟨_, ((l.orbit_topology g r 𝔟 q nb).2.1 q₀ x1).2.1 ▸ lie_ideal_kernel_subset (s.le.2.2.2.trans inf_le_right) _ y,
      c0_prime_bound.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset (s.le.2.2.2.trans inf_le_left) _ y), (total_scale Z _ (s1 y)).2.2.1 e7_weight_finset⟩
  have chain : ∀ E : Subfield ℂ, IsAlgClosed E → ∀ a ∈ shifted_set 𝔟 q, ∀ c, co M a c ≠ 0 → (∀ i, co M a i / co M a c ∈ E) →
      (∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E) ∧ ∀ c i, co M q' i / co M q' c ∈ E := fun E hE a ha c h0 h => by
    have x1 := (pr r _ _ h_lie_subalgebra theta_series_sub a q' s (h_weight_meets_normalizer.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset s.le.1 _ ha))
      (((l.orbit_topology g r 𝔟 q nb).2.1 a ha).2.1.symm ▸ theta_power_homogeneous_poly) ex_witness_2).1 𝔲 D D₁ ub
    have c0_prime_bound : ∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E := fun i i' =>
      alg_elem_in_alg_closed_subfield (is_algebraic_monotone_subfield (ratio_field_extension_bound (algebraic_closure_le_intermediate E) (theta_ratio_in_subfield_theta_series_lie_algebra D h0 h)) (x1 i i'))
    exact ⟨c0_prime_bound, fun c i => alg_elem_in_alg_closed_subfield (is_algebraic_monotone_subfield (ratio_field_extension_bound bot_le c0_prime_bound) (alg c i))⟩
  obtain ⟨c₂, h₂⟩ := Function.ne_iff.1 (hm.ne T₂ w_of_EE_identity.1)
  obtain ⟨h_eval_c, h_chain_result⟩ := chain C c2 T₂ w_of_EE_identity c₂ h₂ (nz_witness c₂)
  have quadratic_inequality_bound_group_permutation_cost_bounds_3 : product_height 𝔟 q + D₁.height_of_evaluation q' + z ≤ ω + D.height_of_evaluation q := by
    have r1 := invariant_equality_under_relation C of_symm_c
    have r2 := (((weighted_matrix_sum 𝔲 D).2.1 C).2.2 q val_in_ring_of_int.1).2.1
    have minimum_exponential_sum_implies_zero_derivative := ((k.hRK _ _ (pair_action_identity F.algebraic_closure_Q_in_C (D₁.θ q')) _ _ (D.spectrum_ncard val_in_ring_of_int.1) (D.spectrum_ncard val_in_ring_of_int.1)).2.2.2 C (ratio_field_extension_bound (algebraic_closure_le_intermediate C) h_eval_c)).1
    obtain ⟨-, fin24_to_fin4_integer_table, etale_lifting_2, -⟩ := k.hRK _ _ F.algebraic_closure_Q_in_C _ _ (D.spectrum_ncard val_in_ring_of_int.1) (D₁.spectrum_ncard ex_witness_2.1)
    have invariant_poly_extension := etale_lifting_2.1 ((pr r _ _ h_lie_subalgebra theta_series_sub q q' s h_weight_meets_normalizer theta_power_homogeneous_poly ex_witness_2).1 𝔲 D D₁ ub)
    have valuation_growth_bound := dim_rank_eq _ D _ val_in_ring_of_int.1
    have jacobian_wronskian_descent := dim_rank_eq _ D₁ _ ex_witness_2.1
    have h_aux_result_5 : product_height 𝔫 T₁ + (z + Module.finrank ℚ 𝔲) ≤ ω + rank_in_subset C (co M T₁) := degree_triple.trans (Nat.add_le_add_right ack_monotone_add _)
    omega
  obtain ⟨c₁, h₁⟩ := Function.ne_iff.1 (hm.ne q' ex_witness_2.1)
  obtain ⟨U, hU, u0⟩ := hm.Z_F_family q' ex_witness_2.1
  have q0 := nonzero_equivalence of_symm_c one_le_two_pow_nat
  have root_group_element : ∀ i, co M q i / co M q 𝒥.c₀ = ξ (inl (inl (inr (inl i)))) := fun i =>
    (proportional_ratios_equal_theta_series_lie_algebra of_symm_c _ _).trans (congrFun e1 i)
  obtain ⟨y, hy⟩ := (padic_matrix_limit_exists ξ hξ).2 _ (F.proportional_entries_from (co M) c₁ q') fun i => mem_algebraicClosure_iff.1
    ((chain (algebraicClosure ↥(𝒥.k₀ ⊔ Subfield.closure (Set.range ξ)) ℂ).toSubfield
      (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed q (y_in _ val_in_ring_of_int.1) _ q0 fun i => by
        rw [root_group_element]
        exact mem_algebraicClosure_iff.2 (element_of_subfield_is_algebraic (SetLike.le_def.1 le_sup_right
          (Subfield.subset_closure ⟨_, rfl⟩)))).2 c₁ i)
  have equiv_extension_preserves_injectivity := ((k.deg_preserving_emb _ 𝒥.k₀ 𝒰 y 𝒥.finsupp_of_tuple.1).2 _ (hy.comp inr)).1
  obtain ⟨a'', admissible_from_relation, idempotent_commutes_with_a⟩ := ultrafilter_choice (𝒰 := 𝒰) (P := fun a => a ∈ extended_siegel_domain g r)
    (Q := fun m a => co M a c₁ ≠ 0 ∧ F.proportional_entries_from (co M) c₁ a = y m) (by
      filter_upwards [equiv_extension_preserves_injectivity, ((is_bounded_degree_poly_eval.projection_2 c₁).eq (is_bounded_degree_poly_eval.const (one_mem _)) (hy.comp inr)).1 (div_self h₁),
        ((is_bounded_degree_poly_eval.height_prod_le U fun i => is_bounded_degree_poly_eval.projection_2 i).spectrum_ncard (hy.comp inr)).1 (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 u0 i hi) h₁)] with m x1 c0_prime_bound n0_times_c0_cubed_bound
      exact existence_nonvanishing_coordinate hm hd c0_prime_bound ⟨U, hU, n0_times_c0_cubed_bound⟩ fun e P one_le_y_x y2 h_zero_set_cover => x1 P (y2.mono h_frame_k_eq) (by
        change eval (F.proportional_entries_from (co M) c₁ q') P = 0
        rw [is_rat_int_smul, hom_preserves_smul one_le_y_x, h_zero_set_cover _ ex_witness_2.1, mul_zero]))
  have pade_approximation_main := ((pl a'' admissible_from_relation).2 theta_series_sub D₁).1 q' ex_witness_2.1 c₁ h₁ fun P o =>
    (hy.comp inr P (o.mono h_frame_k_eq)).trans (eventually_congr (idempotent_commutes_with_a.mono fun m e => by simp only [e.2, Sum.elim_inr]))
  obtain ⟨-, 𝒬, bad_prime_condition, matrix_auxiliary_linear_relation_existence⟩ := pr r _ _ h_lie_subalgebra theta_series_sub q q' s h_weight_meets_normalizer theta_power_homogeneous_poly ex_witness_2
  have rel : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ P ∈ 𝒬, eval (fun e => x m (inl (inl (inr (inl e.1)))) * y m e.2) P = 0 :=
    (eventually_all_finset 𝒬).2 fun P hP => by
      obtain ⟨o, e, he⟩ := bad_prime_condition P hP
      refine ((is_bounded_degree_poly_eval.ev (Over.mono o h_frame_k_eq) (e := fun v e => v (inl (inl (inl (inr (inl e.1))))) * v (inr e.2))
        fun _ => (is_bounded_degree_poly_eval.projection_2 _).mul (is_bounded_degree_poly_eval.projection_2 _)).ultralimit hy).1 ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← root_group_element, F.proportional_entries_from]
      rw [eval_homogeneous_scaling_theta_series_lie_algebra_2 he, (matrix_auxiliary_linear_relation_existence q val_in_ring_of_int.1 q' ex_witness_2.1).2 ⟨1, one_mem _, 1, one_mem _, by rwa [gl_rep_one], by rwa [gl_rep_one],
        by rwa [gl_rep_one, gl_rep_one]⟩ P hP, mul_zero]
  choose Q q_bracket_bound pm_identity ev_negation_identity using fun i => exists_nonzero_pderivative_polynomial k.theta_log_deriv_alg (K := F.algebraic_closure_Q_in_C) (x := fun i => ξ (inl (inl (inr (inl i)))))
    (y := F.proportional_entries_from (co M) c₁ q' i) fun E hE _ hx => (chain E hE q (y_in _ val_in_ring_of_int.1) _ q0 fun i => (root_group_element i).symm ▸ hx i).2 c₁ i
  have perm_cond_apply : ∀ i {P : MvPolynomial (Option (coefficient_sum_type g r M)) ℂ}, Over F.algebraic_closure_Q_in_C P → is_bounded_degree_poly_eval 𝒥.k₀
      fun v : growth_param_conditions 𝒥 (z + Module.finrank ℚ 𝔲) ω ⊕ coefficient_sum_type g r M → ℂ =>
        eval (fun o => o.elim (v (inr i)) fun j => v (inl (inl (inl (inr (inl j)))))) P := fun i P o =>
    is_bounded_degree_poly_eval.ev (o.mono h_frame_k_eq) fun o => by cases o <;> exact is_bounded_degree_poly_eval.projection_2 _
  have finite_product : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, y m i ∈ F.algebraic_closure_Q_in_C := by
    filter_upwards [log2_color_count, a2_2, lc, idempotent_commutes_with_a, eventually_all.2 fun i => ((perm_cond_apply i (q_bracket_bound i)).ultralimit hy).1 (pm_identity i),
      eventually_all.2 fun i => ((perm_cond_apply i ((q_bracket_bound i).over_partial_derivative none)).spectrum_ncard hy).1 (ev_negation_identity i),
      eventually_all.2 fun i => eventually_all.2 fun j => ((is_bounded_degree_poly_eval.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun a => (perm_cond_apply i ((q_bracket_bound i).over_partial_derivative (some a))).mul
        (is_bounded_degree_poly_eval.projection_2 (inl (inr (inl (j, inr (inl a))))))).ultralimit hy).1 (by
          have := secondary_classification_result _ _ (q_bracket_bound i) (pm_identity i) j
          rwa [show jacobian_criterion_structure j (F.proportional_entries_from (co M) c₁ q' i) = 0 from (c1 _).1 (h_chain_result c₁ i) j, mul_zero, zero_add] at this)]
      with m h e x0 x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T
    obtain ⟨data_structure_height_bounds_and_theta_series_approximation, main_structure_valuation_subgroup_factorization, d1, d2, -, -, -, -, h_derivation_bound_2, h_d8⟩ := existence_of_local_system k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    have one_le_y_x : y m c₁ = 1 := by rw [← x1.2]; exact div_self x1.1
    have y0_in_domain_X : y m ≠ 0 := fun e => one_ne_zero (one_le_y_x.symm.trans (congrFun e c₁))
    have Y_function_t_eq_three : ∀ i, y m i ∈ main_structure_valuation_subgroup_factorization := fun i => (d1 _).2 fun j => by
      have := h_d8 (y m i) _ (q_bracket_bound i) (c0_prime_bound i) j
      have def_delta_weighted_term := delta_le_v0_times_two_pow_T i j
      simp only [Sum.elim_inl, Sum.elim_inr] at def_delta_weighted_term
      rw [def_delta_weighted_term, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (n0_times_c0_cubed_bound i)
    have def_delta_applied_term : ∀ i, IsAlgebraic (pair_action_identity F.algebraic_closure_Q_in_C (co M (T m))) (y m i) := fun i =>
      algebraic_from_polynomial_criterion k.theta_log_deriv_alg (x := fun i => x m (inl (inl (inr (inl i))))) (fun j => by
        rw [congrFun e j]; exact ratio_in_multiplicative_set _ _ _ _) ((q_bracket_bound i).mono le_sup_left) (c0_prime_bound i) (n0_times_c0_cubed_bound i)
    obtain ⟨-, fin24_to_fin4_integer_table, etale_lifting_2, -⟩ := k.hRK _ _ F.algebraic_closure_Q_in_C _ _ (hm.ne _ (hT m)) y0_in_domain_X
    have invariant_poly_extension := etale_lifting_2.1 fun c i => by rw [div_eq_mul_inv]; exact (def_delta_applied_term i).mul (def_delta_applied_term c).inv
    rw [e] at h_derivation_bound_2
    have r1 := h_derivation_bound_2.trans (normalized_invariant_le_original k.hRK main_structure_valuation_subgroup_factorization n0)
    have r2 := ((k.hRK _ _ (pair_action_identity F.algebraic_closure_Q_in_C (y m)) _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 main_structure_valuation_subgroup_factorization
      (ratio_field_extension_bound (algebraic_closure_le_intermediate main_structure_valuation_subgroup_factorization) fun c i => div_mem (Y_function_t_eq_three i) (Y_function_t_eq_three c))).1
    have minimum_exponential_sum_implies_zero_derivative := x0.2
    intro i
    simpa [one_le_y_x] using (valuation_zero_iff_ratios_in_subfield (K := F.algebraic_closure_Q_in_C) k.hRK y0_in_domain_X).1 (by omega) c₁ i
  have evaluation_norm_bound : ∀ T', good_sequence_properties h_lie_subalgebra T' → compatible_tau_lie 𝔟 T' := fun T' h =>
    (((l.orbit_stabilizer_axioms_2 g r).2.2 T' h.1).2.2.2.1 𝔟 nb.2.1).2 ((h.point_stabilizer_le_submodule l).trans (s.le.2.2.1.trans s.le.2.1))
  obtain ⟨A, -, hA⟩ := ultrafilter_choice (𝒰 := 𝒰) (α := triplet_structure (g + r) × triplet_structure (g + r)) (P := fun _ => True)
    (Q := fun m A => D₁.unit_avoidance_subset F.algebraic_closure_Q_in_C A.2 = D₁.unit_avoidance_subset F.algebraic_closure_Q_in_C (a'' m) ∧ D.unit_avoidance_subset F.algebraic_closure_Q_in_C A.1 = D.unit_avoidance_subset F.algebraic_closure_Q_in_C (p m) ∧ A.2 ∈ shifted_set 𝔟 A.1 ∧
      compatible_tau_lie 𝔟 A.1 ∧ good_sequence_properties h_lie_subalgebra A.2 ∧ D₁.height_of_evaluation A.2 = 0 ∧ product_height 𝔟 q + D₁.height_of_evaluation q' + z ≤ product_height (𝔟 ⊓ combined_lie_algebra 𝔲 A.1) A.1 + D.height_of_evaluation q) (by
      filter_upwards [log2_color_count, a2_2, lc, idempotent_commutes_with_a, rel, finite_product] with m h e x0 x1 c0_prime_bound n0_times_c0_cubed_bound
      obtain ⟨_, ⟨⟨δ, δ'⟩, ⟨one_le_y_x, y2, h_zero_set_cover⟩, rfl⟩, ⟨a, def_delta_weighted_term, h_self_of_nhds_2⟩, h_pred⟩ := h.min
        ((fun d : multiplicative_submultiplicative (g + r) × multiplicative_submultiplicative (g + r) => multiplicative_action_instance d.1.1 '' shifted_set 𝔟 (multiplicative_action_instance d.2.1 (a'' m))) ''
          {d | d.1 ∈ star_preserves_lie_bracket g r M ∧ d.2 ∈ star_preserves_lie_bracket g r M ∧ good_sequence_properties h_lie_subalgebra (multiplicative_action_instance d.2.1 (a'' m))}) ((Set.to_countable _).image _) (by
          rintro _ ⟨d, ⟨one_le_y_x, -, h_zero_set_cover⟩, rfl⟩
          obtain ⟨𝔩, equivariant_conjugate⟩ := exists_equivariant_conjugate G d.1 𝔟
          obtain ⟨integer_matrix_one, -, total_scale, -⟩ := (approx_trace_zero G l (bounded_element_satisfies_condition l one_le_y_x) equivariant_conjugate).2.2 _ h_zero_set_cover.1
          exact ⟨𝔩, _, integer_matrix_one (evaluation_norm_bound _ h_zero_set_cover), total_scale⟩) fun T' hT' n' hf => by
          obtain ⟨δ, one_le_y_x, δ', y2, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := (matrix_auxiliary_linear_relation_existence T' hT' _ (admissible_from_relation m)).1 fun P hP => by
            obtain ⟨o, d, hd⟩ := bad_prime_condition P hP
            have := hf _ (is_bounded_degree_poly_eval.ev (Over.mono o h_frame_k_eq) (e := fun v e => v e.1 * y m e.2)
              fun e => (is_bounded_degree_poly_eval.projection_2 _).mul (is_bounded_degree_poly_eval.const (h_frame_k_eq (n0_times_c0_cubed_bound _)))) (by rw [← e]; exact c0_prime_bound P hP)
            rw [← x1.2] at this
            exact (mul_eq_zero.1 ((eval_homogeneous_scaling_theta_series_lie_algebra_2 hd _ _ _ _).symm.trans this)).resolve_left
              (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n' x1.1)))
          refine ⟨_, ⟨(δ⁻¹, δ'), ⟨inv_mem one_le_y_x, y2, total_scale⟩, rfl⟩, multiplicative_action_instance δ.1 T', ⟨integer_matrix_one.1, ?_⟩, action_inv_right G l (bounded_element_satisfies_condition l one_le_y_x) hT'⟩
          simpa using neg_mem power_p_minus_one_in_closure.2
      simp only at one_le_y_x y2 h_zero_set_cover def_delta_weighted_term h_self_of_nhds_2 h_pred
      obtain ⟨integer_matrix_one, total_scale, -⟩ := (l.orbit_topology g r 𝔟 _ (evaluation_norm_bound _ h_zero_set_cover)).2.1 a def_delta_weighted_term
      obtain ⟨𝔩, equivariant_conjugate⟩ := exists_equivariant_conjugate G δ 𝔟
      obtain ⟨power_p_minus_one_in_closure, -, four_vector_interleave, -⟩ := (approx_trace_zero G l (bounded_element_satisfies_condition l one_le_y_x) equivariant_conjugate).2.2 _ def_delta_weighted_term.1
      have convexity_bound := ((approx_trace_zero G l (bounded_element_satisfies_condition l one_le_y_x) (lie_algebra_meet_preserves_relation equivariant_conjugate (subalgebra_action_compatibility G l (bounded_element_satisfies_condition l one_le_y_x) 𝔲 def_delta_weighted_term.1))).2.2 _ def_delta_weighted_term.1).2.2.2
      rw [h_self_of_nhds_2] at power_p_minus_one_in_closure four_vector_interleave convexity_bound
      have value_preservation := h_pred 𝔩 (power_p_minus_one_in_closure integer_matrix_one) (by rw [← total_scale, four_vector_interleave])
      have h_value_pres : D₁.unit_avoidance_subset F.algebraic_closure_Q_in_C (multiplicative_action_instance δ'.1 (a'' m)) = D₁.unit_avoidance_subset F.algebraic_closure_Q_in_C (a'' m) := equivalent_theta_same_fiber _ (D₁.theta_equivariance G l y2 (admissible_from_relation m))
      have iota_pow_eight : D.unit_avoidance_subset F.algebraic_closure_Q_in_C (T m) = D.unit_avoidance_subset F.algebraic_closure_Q_in_C a := by rw [← h_self_of_nhds_2]; exact equivalent_theta_same_fiber _ (D.theta_equivariance G l one_le_y_x def_delta_weighted_term.1)
      have h_adjoin_ext : D₁.height_of_evaluation (a'' m) = 0 := by
        rw [dim_rank_eq _ D₁ _ (admissible_from_relation m)]
        exact (valuation_zero_iff_ratios_in_subfield k.hRK (D₁.spectrum_ncard (admissible_from_relation m))).2 (theta_ratio_in_subfield_theta_series_lie_algebra D₁ x1.1 fun i => by
          have := n0_times_c0_cubed_bound i
          rw [← x1.2] at this
          exact this)
      refine ⟨(a, multiplicative_action_instance δ'.1 (a'' m)), trivial, h_value_pres, iota_pow_eight.symm.trans x0.1, total_scale.symm ▸ y_in _ h_zero_set_cover.1, integer_matrix_one, h_zero_set_cover, ?_, ?_⟩
      · rw [← h_adjoin_ext]; unfold cell_lifting_data.height_of_evaluation; simp only [h_value_pres]
      · simp only; omega)
  exact ⟨fun m => (A m).1, fun m => (A m).2, q', theta_power_homogeneous_poly, ex_witness_2, pade_approximation_main.congr (hA.mono fun m y =>
    ⟨by rw [← y.1]; exact element_in_own_fiber _ _ y.2.2.2.2.1.1, by rw [y.1]; exact element_in_own_fiber _ _ (admissible_from_relation m)⟩), hA.mono fun m y => y.2⟩
end theta_series_lie_algebra
