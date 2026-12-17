import Proofs.unitary_rep_lcssa_transfer
import Proofs.integral_matrix_powers
import Proofs.equiv_positive_definite
import Proofs.nilpotency_trace_criterion
import Proofs.ad_map_centralizer
import Proofs.special_matrix_group

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix Filter Topology almost_complex_lattice_automorphic.L Asymptotics
open NormedSpace (exp)
open W (height_growth_structure over_morphism_component_properties)
section
variable {𝔸 ι : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸)) {l : Filter ι} [l.NeBot] {r : ι → ℝ} {x : ι → 𝔸} {X Y : 𝔸}
include cl
theorem closure_implies_universe_membership (m : ∀ᶠ i in l, exp (x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) : exp X ∈ C := by
  have t := (tendsto_nat_floor_div_atTop.comp hr).smul h
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [m, hr.eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul]
  exact pow_mem a _
theorem holds_cone_pullback_descent (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r l atTop) (h : Tendsto (fun i => r i • x i) l (𝓝 X)) (t : ℝ) :
    exp (t • X) ∈ C := by
  rcases lt_trichotomy t 0 with n | rfl | p
  · exact closure_implies_universe_membership cl (.of_forall fun i => (m i).2) (hr.const_mul_atTop (neg_pos.2 n)) (by simpa [mul_smul] using h.const_smul t)
  · simpa using one_mem C
  · exact closure_implies_universe_membership cl (.of_forall fun i => (m i).1) (hr.const_mul_atTop p) (by simpa [mul_smul] using h.const_smul t)
theorem exp_add_closure (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have d : HasDerivAt (fun t : ℝ => exp (t • X) * exp (t • Y)) (X + Y) 0 := by
    simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const Y (0 : ℝ))
  have e : exp ((0 : ℝ) • X) * exp ((0 : ℝ) • Y) = exp 0 := by simp
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  exact closure_implies_universe_membership cl (((e ▸ d.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).eventually h.eventually_right_inverse |>.mono fun t a =>
    a.symm ▸ mul_mem (hX t) (hY t)) tendsto_inv_nhdsGT_zero k
end
section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {C : Submonoid (sq_matrix n ℝ)} (cl : IsClosed (C : Set (sq_matrix n ℝ))) {X Y : sq_matrix n ℝ}
include cl
theorem exp_smul_limit_nat {r : ℕ → ℝ} {x : ℕ → sq_matrix n ℝ} (m : ∀ i, exp (x i) ∈ C ∧ exp (-x i) ∈ C) (hr : Tendsto r atTop atTop)
    (h : Tendsto (fun i => r i • x i) atTop (𝓝 X)) (t : ℝ) : exp (t • X) ∈ C := holds_cone_pullback_descent cl m hr h t
theorem exp_add_closure_nat (hX : ∀ t : ℝ, exp (t • X) ∈ C) (hY : ∀ t : ℝ, exp (t • Y) ∈ C) : exp (X + Y) ∈ C := exp_add_closure cl hX hY
end

theorem finite_order_element_power_converges {D : data_bundle_almost_complex_lattice_automorphic} {g g' : sq_matrix D.n ℝ} (a : parabolic_automorphism_structure D.L g) (i : g * g' = 1) {x} (hx : x ∈ D.X) (f : g *ᵥ x = x) :
    ∃ N : ℕ → ℕ, Tendsto (fun k => g ^ (N k + 1)) atTop (𝓝 1) := by
  obtain ⟨K, -, hK⟩ := group_action_analytic_chart_data.rho_structure.matrix_eq_entrywise D
  have b : ∀ {g g' : sq_matrix D.n ℝ}, parabolic_automorphism_structure D.L g → g * g' = 1 → g *ᵥ x = x → ∀ k : ℕ, g ^ k ∈ Set.univ.pi fun _ => Set.univ.pi fun _ =>
      Set.Icc (-(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (K * ((1 + ‖x‖) * (1 + ‖x‖))) := fun {g g'} a i f k p _ q _ => by
    have : g ^ k *ᵥ x = x := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mulVec_mulVec, f, ih]
    exact abs_le.1 ((hK _ ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one k i), E.p_adic_complete_regular.is_eigenvector_pow a k⟩ x hx p q).trans_eq (by rw [this]))
  have c := isCompact_univ_pi fun _ : Fin D.n => isCompact_univ_pi fun _ : Fin D.n =>
    isCompact_Icc (a := -(K * ((1 + ‖x‖) * (1 + ‖x‖)))) (b := K * ((1 + ‖x‖) * (1 + ‖x‖)))
  have i' := mul_eq_one_comm.1 i
  obtain ⟨⟨A, A'⟩, -, φ, monomial_to_poly, t⟩ := IsCompact.tendsto_subseq (X := bracket_structure D.n × bracket_structure D.n) (c.prod c)
    (x := fun k => (of.symm (g ^ k), of.symm (g' ^ k))) fun k =>
    ⟨b a i f k, b (a.action_preserves_membership i) i' (by nth_rewrite 1 [← f]; rw [mulVec_mulVec, i', one_mulVec]) k⟩
  have t1 : Tendsto (fun k => g ^ φ k) atTop (𝓝 (of A)) := t.fst_nhds
  have t2 : Tendsto (fun k => g' ^ φ k) atTop (𝓝 (of A')) := t.snd_nhds
  choose N hN using fun k => Nat.exists_eq_add_of_lt (monomial_to_poly (Nat.lt_succ_self k))
  refine ⟨N, tendsto_nhds_unique ((t1.mul t2).congr fun k => pow_mul_pow_eq_one _ i) tendsto_const_nhds ▸
    ((t1.comp (tendsto_add_atTop_nat 1)).mul t2).congr fun k => ?_⟩
  rw [Function.comp, show φ (k + 1) = N k + 1 + φ k by have := hN k; simp only [Nat.succ_eq_add_one] at this; omega, pow_add _ _ (φ k),
    mul_assoc, pow_mul_pow_eq_one _ i, mul_one]

theorem ad_exponential_generates_submonoid (gp : gl_n_over_l) {D : data_bundle_almost_complex_lattice_automorphic} {C : Submonoid (sq_matrix D.n ℝ)} (cl : IsClosed (C : Set (sq_matrix D.n ℝ))) (top : ∀ v, exp (ad D.L ℝ v) ∈ C) :
    height_growth_structure D ⊆ C := by
  obtain ⟨-, -, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, -⟩ := gp D
  have nb : ∀ᶠ g in 𝓝[{g | N.is_good_transform D g}] 1, g ∈ C := mem_of_superset (analytic_zeta_polynomial_dependence_result _ univ_mem) (by
    rintro _ ⟨v, -, rfl⟩
    exact top v)
  refine fun g m => isPreconnected_connectedComponentIn.induction₂' (fun a b => a ∈ C → b ∈ C) (fun a admissible_from_relation => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) (one_mem_special_group D) m (one_mem C)
  by_cases h : a ∈ C
  · have : Tendsto (a⁻¹ * ·) (𝓝[height_growth_structure D] a) (𝓝[{g | N.is_good_transform D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨nonsing_inv_mul a (eta2_over_eta3_cubed a admissible_from_relation).1.1.1 ▸ ((continuous_const_mul _).tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun b graded_alg_hom_iterated => (eta2_over_eta3_cubed _ ((eta2_over_eta3_cubed _ (eta2_over_eta3_cubed a admissible_from_relation).2.1).2.2 b graded_alg_hom_iterated)).1.1⟩
    exact (this.eventually nb).mono fun b k => ⟨fun _ => mul_nonsing_inv_cancel_left a b (eta2_over_eta3_cubed a admissible_from_relation).1.1.1 ▸ mul_mem h k, fun _ => h⟩
  · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (cl.isOpen_compl.mem_nhds h) fun b k => ⟨fun p => (h p).elim, fun p => (k p).elim⟩)
theorem constant_under_derivation_vanishing (gp : gl_n_over_l) (level_c_preservation : algebraic_group_decomposition.weight_module_invariance) {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {τ : sq_matrix D.n ℚ} (sp : W.irreducibility_and_nonzero D) (M0 : 0 < M) (iso : D.matroid_isomorphism D τ) {x} (hx : x ∈ D.X)
    (fx : over_morphism_component_properties τ *ᵥ x = x) (product_sum_eval : ¬ IsOfFinOrder τ) {C : Submonoid (sq_matrix D.n ℝ)} (cl : IsClosed (C : Set (sq_matrix D.n ℝ))) (m1 : over_morphism_component_properties τ ∈ C)
    (double_poly_map : ∀ γ ∈ D.tag_of M, gl_int_to_matrix_R ℝ γ ∈ C) : height_growth_structure D ⊆ C := by
  obtain ⟨-, -, -, analytic_zeta_polynomial_dependence_result, -⟩ := gp D
  obtain ⟨c, hc⟩ : ∃ c : Submodule ℝ (vec_2 D.n ℝ), ∀ v, v ∈ c ↔ ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C :=
    ⟨⟨⟨⟨{v | ∀ t : ℝ, exp (t • ad D.L ℝ v) ∈ C}, fun a b t => by
      rw [ad_additive_adjoint_structure_constants, smul_add]; exact exp_add_closure_nat cl (fun s => by rw [smul_smul]; exact a _) fun s => by rw [smul_smul]; exact b _⟩,
      fun t => by simpa [ad_zero_simultaneous_diagonalization_lie] using one_mem C⟩, fun s v a t => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_smul]; exact a _⟩, fun _ => Iff.rfl⟩
  have id := level_c_preservation D M ℝ M0 (weight_decomposition_proximity.padic_centralizer_bound.implies_E sp) c fun γ m v a => (hc _).2 fun t => by
    have := mul_mem (mul_mem (double_poly_map γ m) ((hc v).1 a t)) (double_poly_map _ (inv_mem m))
    rwa [← inv_eq_right_inv (gl_int_to_matrix_R_inv γ).1, ← Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ (gl_int_to_matrix_R_inv γ).1), inv_eq_right_inv (gl_int_to_matrix_R_inv γ).1,
      mul_smul_comm, smul_mul_assoc, ← ad_conjugation_by_int (((field_property_instance D M).1 γ).1 m).1] at this
  suffices top : c = ⊤ from ad_exponential_generates_submonoid gp cl fun v => by simpa using (hc v).1 (top.ge trivial) 1
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := exists_orthogonal_complement_involution (K := ℝ) D.mem
  have search_elimination : ∀ v, ∀ b ∈ o c, ad D.L ℝ v *ᵥ b ∈ o c := fun v b m => (one_le_I_one _ _).2 fun w a =>
    neg_eq_zero.1 ((ad_skew_orthogonality v w b).symm.trans ((one_le_I_one _ _).1 m _ (id v w a)))
  have disjoint_complement_and_subgroup : ∀ b ∈ c, b ∈ o c → b = 0 := fun b m m' => by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, (one_le_I_one _ _).1 (by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact add_mem m' (Submodule.smul_mem _ _ (search_elimination _ _ (search_elimination _ _ m')))) b m, neg_zero])
  have cm : ∀ u ∈ c, ∀ b ∈ o c, Commute (ad D.L ℝ u) (ad D.L ℝ b) := fun u m b m' => sub_eq_zero.1 (by
    rw [← ad_antisymmetry_lie_algebra_adjoint_properties, disjoint_complement_and_subgroup _ (by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (id b u m)) (search_elimination u b m'), ad_zero_simultaneous_diagonalization_lie])
  have int_to_real_matrix_map : ∀ V, (∀ b ∈ o V, b = 0) → V = ⊤ := fun V h => eq_top_iff.2 fun v _ => one_le_two_pow_nat V ▸ (one_le_I_one _ _).2 fun b m => by rw [h b m, zero_dotProduct]
  obtain ⟨P, hP⟩ : ∃ P : vec_2 D.n ℝ →ₗ[ℝ] vec_2 D.n ℝ, ∀ v, P v ∈ o c ∧ v - P v ∈ c := by
    have := int_to_real_matrix_map (o c ⊔ c) fun b m => disjoint_complement_and_subgroup b (one_le_two_pow_nat c ▸ (one_le_I_one _ _).2 fun w a => (one_le_I_one _ _).1 m w (Submodule.mem_sup_left a))
      ((one_le_I_one _ _).2 fun w a => (one_le_I_one _ _).1 m w (Submodule.mem_sup_right a))
    obtain ⟨R, e⟩ := ((o c).subtype.coprod c.subtype).exists_rightInverse_of_surjective (by
      rwa [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype])
    exact ⟨(o c).subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ R, fun v => ⟨(R v).1.2,
      Set.mem_of_eq_of_mem (sub_eq_of_eq_add' (LinearMap.congr_fun e v).symm) (R v).2.2⟩⟩
  have a : parabolic_automorphism_structure D.L (over_morphism_component_properties τ) := hom_equivariance_of_ad iso.2.2
  have i := mul_nonsing_inv (over_morphism_component_properties τ) ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (equiv_implies_bijective_and_image_containment iso).1.1))
  obtain ⟨N', iterate_simple_result⟩ := finite_order_element_power_converges a i hx fx
  have ad_J_is_idempotent_cubed : (over_morphism_component_properties τ)⁻¹ ∈ C := cl.mem_of_tendsto (one_mul (over_morphism_component_properties τ)⁻¹ ▸ iterate_simple_result.mul_const _) (.of_forall fun k => by
    rw [pow_succ, mul_assoc, i, mul_one]; exact pow_mem m1 _)
  have ap : ∀ k : ℕ, ∃ j : ℕ, ∃ v ∈ Metric.ball (0 : vec_2 D.n ℝ) (1 / (k + 1)), exp (ad D.L ℝ v) = over_morphism_component_properties τ ^ (j + 1) := fun k =>
    (((tendsto_nhdsWithin_iff (s := {g | N.is_good_transform D g})).2 ⟨iterate_simple_result, .of_forall fun k => ⟨isUnit_det_of_right_inverse (pow_mul_pow_eq_one _ i), E.p_adic_complete_regular.is_eigenvector_pow a _⟩⟩).eventually
      (analytic_zeta_polynomial_dependence_result _ (Metric.ball_mem_nhds _ Nat.one_div_pos_of_nat))).exists.elim fun j h => ⟨_, h⟩
  choose j v v1 v2 using ap
  obtain ⟨k, z⟩ : ∃ k, P (v k) = 0 := by
    by_contra! n
    have iterated_power_tower_bounded_height_finiteness : Tendsto (fun k => ‖P (v k)‖) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((P.continuous_of_finiteDimensional.tendsto 0).comp (squeeze_zero_norm (fun k => (mem_ball_zero_iff.1 (v1 k)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)).norm, .of_forall fun k => norm_pos_iff.2 (n k)⟩
    obtain ⟨w, w_of_EE_identity, φ, monomial_to_poly, t⟩ := (isCompact_sphere (0 : vec_2 D.n ℝ) 1).tendsto_subseq (x := fun k => ‖P (v k)‖⁻¹ • P (v k)) fun k =>
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (n k))
    refine Metric.ne_of_mem_sphere w_of_EE_identity one_ne_zero (disjoint_complement_and_subgroup w ((hc w).2 (exp_smul_limit_nat cl (x := fun k => ad D.L ℝ (P (v (φ k)))) (fun k => ?_)
      (tendsto_inv_nhdsGT_zero.comp (iterated_power_tower_bounded_height_finiteness.comp monomial_to_poly.tendsto_atTop)) ((((ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional.tendsto w).comp t).congr
        fun k => ad_smul_linear_bilinear_symplectic_bounds _ _))) ((o c).closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => (o c).smul_mem _ (hP _).1)))
    have u := (hc _).1 (hP (v (φ k))).2
    have q : Commute (ad D.L ℝ (v (φ k) - P (v (φ k)))) (ad D.L ℝ (v (φ k))) := by
      simpa [← ad_additive_adjoint_structure_constants] using (Commute.refl _).add_right (cm _ (hP (v (φ k))).2 _ (hP (v (φ k))).1)
    have p1 := mul_mem (u (-1)) (pow_mem m1 (j (φ k) + 1))
    have p2 := mul_mem (u 1) (pow_mem ad_J_is_idempotent_cubed (j (φ k) + 1))
    rw [← v2, neg_one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_left, ad_subtractive_simultaneous_diagonalization_lie, neg_sub, sub_add_cancel] at p1
    rw [inv_pow', ← v2, ← Matrix.exp_neg, one_smul, ← Matrix.exp_add_of_commute _ _ q.neg_right, ad_subtractive_simultaneous_diagonalization_lie, ← sub_eq_add_neg,
      sub_sub_cancel_left] at p2
    exact ⟨p1, p2⟩
  have box_projection_property : ∀ b ∈ o c, map_to_real_x (τ ^ (j k + 1)) *ᵥ b = b := fun b m => ad_L_injective_char_zero D.mem (by
    rw [show map_to_real_x (τ ^ (j k + 1)) = exp (ad D.L ℝ (v k)) from (map_pow (E.p_adic_complete_regular.le_pow_base_bound ℝ) τ _).trans (v2 k).symm, (exp_conjugation_formula _).ad_linear_expansion (exp_delta_mul_exp_neg_delta _),
      (cm _ (by simpa [z] using (hP (v k)).2) b m).exp_left.eq, mul_assoc, exp_delta_mul_exp_neg_delta, mul_one])
  obtain h | h := sp.2 (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}) fun y w m => by
    refine (Submodule.span_le (p := Submodule.comap (ad D.L ℚ y).mulVecLin
      (Submodule.span ℚ {y | ∃ b ∈ o c, ∃ φ : ℝ →ₗ[ℚ] ℚ, y = φ ∘ b}))).2 ?_ m
    rintro _ ⟨b, m, φ, rfl⟩
    exact Submodule.subset_span ⟨_, search_elimination (int_to_rat_coe y) b m, φ, by rw [ad_real_commutes_with_coe, qlinear_map_matrix_vecMul_commute]; rfl⟩
  · exact int_to_real_matrix_map c fun b m => (real_span_le_iff (U := ⊥) (W := ⊥)).2 (fun y e => by rw [show y = 0 from e]; exact _root_.funext fun _ => Rat.cast_zero)
      (toR_mem_span_toR.2 fun φ => h.le (Submodule.subset_span ⟨b, m, φ, rfl⟩))
  refine (product_sum_eval (isOfFinOrder_iff_pow_eq_one.2 ⟨_, (j k).succ_pos, mulVec_injective (_root_.funext fun y => ?_)⟩)).elim
  refine (Submodule.span_le (p := LinearMap.eqLocus (τ ^ (j k + 1)).mulVecLin (1 : sq_matrix D.n ℚ).mulVecLin)).2 ?_ (h.ge (x := y) trivial)
  rintro _ ⟨b, m, φ, rfl⟩
  exact (qlinear_map_matrix_vecMul_commute φ _ b).symm.trans (by rw [box_projection_property b m]; exact (one_mulVec _).symm)
theorem matrix_eval_at_one : implies_density_from_prior := by
  intro gp level_c_preservation D M τ sp M0 iso ⟨_, hx, fx⟩ product_sum_eval
  have m := Submonoid.subset_closure (s := insert τ (map_int_to_rat '' D.tag_of M))
  generalize Submonoid.closure (insert τ (map_int_to_rat '' D.tag_of M)) = S at m ⊢
  have e : ((S.map (E.p_adic_complete_regular.le_pow_base_bound ℝ)).topologicalClosure : Set (sq_matrix D.n ℝ)) = closure (over_morphism_component_properties '' S) := congrArg closure (Submonoid.coe_map _ _)
  rw [← e]
  exact constant_under_derivation_vanishing gp level_c_preservation sp M0 iso hx fx product_sum_eval (Submonoid.isClosed_topologicalClosure _) (e.ge (subset_closure ⟨_, m (Set.mem_insert _ _), rfl⟩))
    fun γ g => e.ge (subset_closure ⟨_, m (Set.mem_insert_of_mem _ ⟨γ, g, rfl⟩), E.mod_three_cancellation_stabilizer.int_matrix_map_naturality γ⟩)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
