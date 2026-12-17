import Proofs.linear_map_local_agreement

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.galois_descent_framework almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level uniformly_expressible_family)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : matrix_inverse_data D} (H : good_element_structure_graded_factorization_step) {k w r M : ℕ} {θ θ' θ₂ : vec_2 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : vec_2 D.n ℝ → vec_2 D.n ℝ} {J J₂ f f' : function_fin_to_complex D}
  {x y : vec_2 D.n ℝ} {z z' : ℂ × vec_2 D.n ℂ} {ξ : vec_2 D.n ℂ} {d d₂ : compatible_data D} {g e : sq_matrix D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : gl_int D.n}
section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {V : ι → E → E} {Ψ : E → E} {q : E} {a b : ι} {F : E → ℂ}
theorem chain_rule_fderiv_composition (analytic : AnalyticAt ℂ Ψ q) (h : AnalyticAt ℂ F (Ψ q)) :
    ∀ᶠ p in 𝓝 q, dvd_map V a (F ∘ Ψ) p = fderiv ℂ F (Ψ p) (fderiv ℂ Ψ p (V a p)) :=
  (analytic.eventually_analyticAt.and (analytic.continuousAt.eventually h.eventually_analyticAt)).mono fun p m =>
    congrArg (· (V a p)) (fderiv_comp p m.2.differentiableAt m.1.differentiableAt)
theorem vector_field_composition_eq_eventually (analytic : AnalyticAt ℂ Ψ q) (r : ∀ᶠ p in 𝓝 q, fderiv ℂ Ψ p (V a p) = V b (Ψ p)) (h : AnalyticAt ℂ F (Ψ q)) :
    dvd_map V a (F ∘ Ψ) =ᶠ[𝓝 q] dvd_map V b F ∘ Ψ := ((chain_rule_fderiv_composition analytic h).and r).mono fun _ m => m.1.trans (congrArg _ m.2)
end
include H
theorem vanishing_second_component (d : compatible_data D) (hy : y ∈ D.X) {s : ℂ} (h : (K.V z (s, K.cd y)).2 = 0) : D.pm y *ᵥ z.2 = 0 := by
  obtain ⟨t, t', -⟩ := ((H.ch D).1 _ zero_mem_V).2 y hy
  obtain ⟨a, a1, a2, rfl, a_le_t_minus_invR_times_J_with_Q, -⟩ := (H.over_matrix_identity D K d).2.2.2.2.2.2.2.2.2 _ ((H.property_N D).1 _ (multiplicative_map_preserves_nilpotent H.property_N t)) _ zero_mem_V _ t'
  have := ((H.over_matrix_identity D K a).2.2.1 _).1.1 (a2 ▸ (B_mul_eq_pm_y0 K _).symm.trans ((congrArg _ h).trans (mulVec_zero _)))
  rwa [compatible_data.τ, a1, a_le_t_minus_invR_times_J_with_Q, (K.bij.2 _ hy).2.2, show ∀ v : vec_2 D.n ℂ, RingEquiv.refl ℂ ∘ v = v from fun _ => rfl, mulVec_mulVec _ (D.e2 _),
    mul_eq_one_comm.1 (group_action_analytic_solution.polynomial_data_structure.e2_product_one D.mem (t ▸ group_action_analytic_solution.polynomial_data_structure.J_pm_eigenvalue D.mem _)), one_mulVec] at this
theorem vanishing_implies_first_zero (d : compatible_data D) (i_e_anticommutation : idempotent_projection D e) (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : ∀ᶠ x in 𝓝[D.X] y, K.V z (s, K.cd x) = 0) :
    z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := by
  have a := adjoint_action_invariant_subspace.witt_ideal i_e_anticommutation hy (neg_ne_zero.2 I_ne_zero) (adjoint_action_invariant_subspace.invariant_subspace_closed_under_ad (y := y)) (fun w m => by exact Eventually.self_of_nhdsWithin (x := y) m hy) z.2
    ((h.and self_mem_nhdsWithin).mono fun x m => by
      have := vanishing_second_component H d m.2 (congrArg Prod.snd m.1)
      rw [group_action_analytic_solution.polynomial_data_structure.pm_commutes_with_group_action, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
      rw [neg_smul, neg_add_eq_zero]; exact this)
  have b := (NonnegMulHom H (s, K.cd y)).map_add (z.1, K.B *ᵥ 0) (0, z.2)
  rw [show (z.1, K.B *ᵥ 0) + (0, z.2) = z by simp] at b
  have := ((h.self_of_nhdsWithin hy).symm.trans b).trans (congrArg₂ (· + ·) (V_B_v_formula K _ _ _) (kernel_vanishes_on_range_complement i_e_anticommutation a _))
  exact ⟨by simpa [n, Prod.ext_iff] using this, a⟩
theorem construct_c_from_theta_data (d : compatible_data D) (i_e_anticommutation : idempotent_projection D e) (B : cartan_matrix_condition 3 k θ) (l : good_point_structure_analytic_rigidity_jet_transfer K k θ θ' ψ J x) (i : injective_derivative_criterion K k θ' x 1) (h : ∀ ξ, ∃ z, strong_transcendental_witness K k θ θ' ψ J x z ξ) :
    ∃ c : compatible_data D, c.σ = .refl ℂ ∧ c.y = x ∧ c.y' = ψ x ∧ ∀ w f, analytic_at_point_galois_descent_framework D f (ψ x) → K.J c w (p_is_unit w ψ J f) f := by
  have analytic := l.analytic 1
  have ho := theta_indexed_property_holds H B l.lift_zero_mem
  have ha := fun i => l.val 1 ▸ hat_analytic_at_cd K (k := k) l.lift_zero_mem (ho i) (1 * J x)
  have nat_log_eval := l.inj ho i
  let R : Submodule ℂ ((ℂ × vec_2 D.n ℂ) × ℂ × vec_2 D.n ℂ) := .ofLinearComb
    {a | ∀ᶠ p in 𝓝 (1, K.cd x), fderiv ℂ (analytic_path_structure K ψ J) p (NonnegMulHom H p a.1) = NonnegMulHom H (analytic_path_structure K ψ J p) a.2} ⟨0, by simp⟩
    fun _ u _ v a b => (Eventually.and u v).mono fun p m => by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, m]
  have height_zero_real : ∀ z z', (∀ i, dvd_map K.V z (K.hat k (θ · i) ∘ analytic_path_structure K ψ J) =ᶠ[𝓝 (1, K.cd x)] dvd_map K.V z' (K.hat k (θ · i)) ∘ analytic_path_structure K ψ J) → (z, z') ∈ R :=
    fun z z' u => by
      filter_upwards [eventually_all.2 u, eventually_all.2 fun i => chain_rule_fderiv_composition (V := K.V) (a := z) analytic (ha i), (pt_continuous_at_cd l.m 1).eventually (l.Z_satisfies_relation H),
        (continuous_fst.tendsto (1, K.cd x)).eventually_ne one_ne_zero] with p a b c n
      exact sub_eq_zero.1 ((unit_scale H three_pos dvd_rfl B c.lift_zero_mem).scaled_matrix H c.lift_zero_mem (theta_indexed_property_holds H B c.lift_zero_mem) one_ne_zero (mul_ne_zero n c.n) _ fun i =>
        (map_sub _ _ _).trans (sub_eq_zero.2 ((b i).symm.trans (a i))))
  have r1 : ∀ z z', (∀ i, hat_map_def K k (θ' · i) z =ᶠ[𝓝[D.X] x] p_is_unit k ψ J (hat_map_def K k (θ · i) z')) → (z, z') ∈ R := fun z z' u => height_zero_real _ _ fun i =>
    ((frechet_analytic_derivatives.derivative_respects_eventual_eq (l.hat 1).symm).trans (hat_local_equality H l.m (l.jet_implies (ho i)) 1)).trans ((hat_local_agreement K l.m ((hat_local_congruence (l.coefficient_true_branch i).symm).trans (u i)) 1).trans
      ((l.hat 1).trans ((l.val 1 ▸ (hat_local_equality H l.lift_zero_mem (ho i) _).symm :).comp_tendsto analytic.continuousAt)))
  have exists_derivative_operator : ∀ a : ℂ, ((a, 0), (a, 0)) ∈ R := fun a => analytic.eventually_analyticAt.mono fun p m => by
    have v := fun p => (congrArg (K.V · p) (congrArg (a, ·) (mulVec_zero K.B))).symm.trans (V_B_v_formula K a 0 p)
    refine (congrArg _ (v p)).trans (.trans ?_ (v _).symm)
    refine (m.differentiableAt.hasFDerivAt.hasLineDerivAt _).unique ?_
    simp only [HasLineDerivAt, analytic_path_structure, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero, smul_eq_mul]
    exact (mul_right_comm p.1 a _ ▸ ((hasDerivAt_mul_const _).const_add _).mul_const _).prodMk (hasDerivAt_const _ _)
  have commutator_x : ∀ a ∈ R, ∀ b ∈ R, ((0, ad D.L ℂ a.1.2 *ᵥ b.1.2), (0, ad D.L ℂ a.2.2 *ᵥ b.2.2)) ∈ R := fun a u b v => height_zero_real _ _ fun i => by
    have t := fun a (u : a ∈ R) b (v : b ∈ R) => (frechet_analytic_derivatives.derivative_respects_eventual_eq (V := K.V) (x := a.1) (vector_field_composition_eq_eventually (V := K.V) (a := b.1) (b := b.2) analytic v (ha i))).trans
      (vector_field_composition_eq_eventually (b := a.2) analytic u (frechet_analytic_derivatives.frechet_deriv_analytic (V_analytic_at K) (ha i)))
    filter_upwards [t a u b v, t b v a u, ((ha i).comp analytic).eventually_analyticAt, analytic.continuousAt.eventually (ha i).eventually_analyticAt]
      with p p1 p2 two_pow_le_ack_three pow_four_le_two_pow
    exact neg_injective ((((H.minimal_bound_implies_main D K).2.2.1 _ _ _ _ two_pow_le_ack_three).symm.trans (congrArg₂ (· - ·) p1 p2)).trans ((H.minimal_bound_implies_main D K).2.2.1 _ _ _ _ pow_four_le_two_pow))
  have z0 : ∀ a b, e.map ofReal *ᵥ a = 0 → e.map ofReal *ᵥ b = 0 → ((0, a), (0, b)) ∈ R := fun a b u v => .of_forall fun p =>
    (congrArg _ (kernel_vanishes_on_range_complement i_e_anticommutation u p)).trans ((map_zero _).trans (kernel_vanishes_on_range_complement i_e_anticommutation v _).symm)
  have matrix_right_inverse : ∀ z, (z, 0) ∈ R → z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := fun z u => vanishing_implies_first_zero H d i_e_anticommutation l.m one_ne_zero
    ((tendsto_const_nhds.prodMk_nhds (K.analytic.2 _ l.m)).eventually ((Eventually.and u (analytic.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds nat_log_eval))).mono fun p m => m.2 (m.1.trans ((map_zero _).trans (map_zero _).symm))))
  have matrix_left_inverse : ∀ z, (0, z) ∈ R → e.map ofReal *ᵥ z.2 = 0 := fun z u => (vanishing_implies_first_zero H d i_e_anticommutation l.lift_zero_mem l.n (l.cocycle_ray_open nat_log_eval (P := fun p => K.V z p = 0)
    (Eventually.mono u fun p m => m.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))))).2
  obtain ⟨T, hT⟩ := (LinearMap.snd ℂ _ _ ∘ₗ R.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    (h a.2).elim fun z p => ⟨⟨_, add_mem (r1 _ _ p) (exists_derivative_operator a.1)⟩, by simp⟩)
  let S := LinearMap.fst ℂ _ _ ∘ₗ R.subtype ∘ₗ T ∘ₗ LinearMap.inr ℂ _ _
  obtain ⟨u, hu⟩ : ∃ u : sq_matrix D.n ℂ, ∀ v, u *ᵥ v = e.map ofReal *ᵥ (S v).2 + (v - e.map ofReal *ᵥ v) := ⟨LinearMap.toMatrix'
    ((e.map ofReal).mulVecLin ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ S + (.id - (e.map ofReal).mulVecLin)), LinearMap.toMatrix'_mulVec _⟩
  have s1 : ∀ v, (((S v).1, u *ᵥ v), (0, v)) ∈ R := fun v => by
    convert add_mem (sub_mem (T (0, v)).2 (z0 _ 0 (exp_decay_factor i_e_anticommutation (S v).2) (mulVec_zero _))) (z0 _ 0 (exp_decay_factor i_e_anticommutation v) (mulVec_zero _)) using 1
    have := LinearMap.congr_fun hT (0, v)
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    ext : 2 <;> simp [hu, S, this]
  have c := adjoint_action_invariant_subspace.c_i_in_E i_e_anticommutation
  have s2 : ∀ v, u *ᵥ v - e.map ofReal *ᵥ u *ᵥ v = v - e.map ofReal *ᵥ v := fun v => by
    rw [hu, mulVec_add, exp_decay_factor i_e_anticommutation, add_zero, ← sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (exp_decay_factor i_e_anticommutation _)), add_sub_cancel_left]
  have cancellation_mod_three : ∀ a b, ad D.L ℂ a *ᵥ b - e.map ofReal *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - e.map ofReal *ᵥ a) *ᵥ (b - e.map ofReal *ᵥ b) := fun a b => by
    rw [L.ad_subtractive_simultaneous_diagonalization_lie, c.ad, sub_mulVec, ← c, ← mulVec_mulVec, exp_decay_factor i_e_anticommutation, mulVec_zero, sub_zero, mulVec_sub, mulVec_mulVec, mulVec_mulVec, c]
  have existence_bound_nat_param := fun a b => matrix_right_inverse _ (by simpa [-mulVec_mulVec] using sub_mem (s1 (ad D.L ℂ a *ᵥ b)) (commutator_x _ (s1 a) _ (s1 b)))
  have hm : L.parabolic_automorphism_structure D.L u := fun a => mulVec_injective (funext fun b => by
    have := (existence_bound_nat_param a b).2
    rw [mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_left_inj, s2, this, cancellation_mod_three, cancellation_mod_three, s2, s2])
  replace s1 : ∀ v, ((0, u *ᵥ v), (0, v)) ∈ R := fun v => lift_uniqueness_mod_p (LinearMap.fst ℂ _ _ ∘ₗ S) (fun a b => (existence_bound_nat_param a b).1) v ▸ s1 v
  have un : IsUnit u.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero u.mulVecLin).2
    fun v (o : u *ᵥ v = 0) => by
      have := s2 v
      rwa [matrix_left_inverse (0, v) (o ▸ s1 v :), o, mulVec_zero, sub_zero, sub_zero, eq_comm] at this))
  have i_two_ge_one := mul_nonsing_inv u un
  have inv_gamma_mul_eq_one := nonsing_inv_mul u un
  have hi := hm.action_preserves_membership i_two_ge_one
  let c : compatible_data D := ⟨.refl ℂ, x, ψ x, u⁻¹, 1 * J x, l.m, l.lift_zero_mem, ⟨isUnit_nonsing_inv_det u un, hi⟩, mul_ne_zero one_ne_zero l.n,
    (mul_assoc _ _ _).trans ((dual_rep (L.M_nonsingular D.mem) (duality_commutation x) (duality_commutation _) (g' := u) (by
      rw [← congrArg (· * u) (hi.transpose_relation inv_gamma_mul_eq_one), mul_assoc, inv_gamma_mul_eq_one, mul_one])).2 (mulVec_injective (funext fun v => ?_)))⟩
  · refine ⟨c, rfl, rfl, rfl, fun w f o => frechet_analytic_derivatives.analytic_equivariance.congr ((frechet_analytic_derivatives.analytic_continuation_relation_proof _ _ K.V (V_analytic_at K) (.refl ℂ) c.τ _ _).2.2.2.2 _ analytic (l.val 1) (fun a => ?_) _
      (hat_analytic_at_cd K l.lift_zero_mem o _)) (l.hat 1).symm .rfl⟩
    have := add_mem (exists_derivative_operator a.1) (s1 (u⁻¹ *ᵥ a.2))
    rw [mulVec_mulVec, i_two_ge_one, one_mulVec, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add] at this
    exact this
  have p : D.pm (ψ x) *ᵥ (D.pm (ψ x) *ᵥ v - v) = 0 := by rw [mulVec_sub, mulVec_mulVec, L.pm_idempotent (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 l.lift_zero_mem), sub_self]
  have q := (((H.minimal_bound_implies_main D K).2.2.2.2 _ l.lift_zero_mem).2 (1 * J x)).1 _ p
  rw [← l.val] at q
  have := vanishing_second_component H d l.m ((congrArg Prod.snd (nat_log_eval (((s1 _).self_of_nhds.trans q).trans (exists_derivative_operator _).self_of_nhds.symm))).trans (by simp [NonnegMulHom, V_explicit_formula]))
  rwa [mulVec_mulVec, mulVec_sub, mulVec_mulVec, sub_eq_zero] at this
end

end fast_growing_bounds_algebraic.irreducible_triple_structure.main_hypotheses_bundle_automorphic_transfer_framework_2
