import Proofs.transcendence_hypotheses
import Proofs.local_lie_structure
import Proofs.kronecker_det_analytic_bounds
import Proofs.entrywise_matrix_regularity
import Proofs.operator_continuity_closure
import Proofs.scalar_mul_congruence
import Proofs.symmetric_matrix_foundation_2
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.analytic_continuation_smooth_submodule
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses Kronecker almost_complex_lattice_automorphic.group_action_analytic_solution almost_complex_lattice_automorphic.group_action_analytic_solution.units_subgroup almost_complex_lattice_automorphic.L NormedSpace
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra)
theorem ode_submodule_invariance {p : Type} [Fintype p] {W : Submodule ℝ (p → ℝ)} {M : Matrix p p ℝ} (h : ∀ w ∈ W, M *ᵥ w ∈ W) {u : ℝ → p → ℝ}
    (d : ∀ t, HasDerivAt u (M *ᵥ u t) t) (m : u 0 ∈ W) : u 1 ∈ W := by
  obtain ⟨π, p1, p2⟩ : ∃ π : (p → ℝ) →ₗ[ℝ] p → ℝ, (∀ w ∈ W, π w = 0) ∧ ∀ w, w - π w ∈ W := by
    obtain ⟨g, e⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    exact ⟨LinearMap.id - W.subtype ∘ₗ g, fun w m => sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e ⟨w, m⟩)).symm,
      fun w => by simp⟩
  have d' := fun t => (LinearMap.toContinuousLinearMap π).hasFDerivAt.comp_hasDerivAt t (d t)
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := 1)
    (K := ‖LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)‖) (fun t _ => (d' t).continuousAt.continuousWithinAt)
    (fun t _ => (d' t).hasDerivWithinAt) (p1 _ m) (fun t _ => by
      have := p1 _ (h _ (p2 (u t)))
      rw [mulVec_sub, map_sub, sub_eq_zero] at this
      exact (congrArg norm this).trans_le ((LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)).le_opNorm _)) 1
      (Set.right_mem_Icc.2 zero_le_one)
  simpa only [show π (u 1) = 0 from this, sub_zero] using p2 (u 1)
theorem a1_2 {p q : Type} [Fintype p] [Fintype q] (A : Matrix p p ℝ) (B : Matrix q q ℝ) (v : p → ℝ) (w : q → ℝ) (z : p × q) :
    ((A ⊗ₖ B) *ᵥ fun y => v y.1 * w y.2) z = (A *ᵥ v) z.1 * (B *ᵥ w) z.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, kroneckerMap_apply, mul_mul_mul_comm]
section
variable {g : main_structure_unitary_approximation_setup} {n : ℕ} (R₀ : represented_structure g (Fin n))
def lie_algebra_data (S : Submodule ℂ (vec_2 n ℝ → ℂ)) : Prop := ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : represented_structure g p)
  (v : vec_2 n ℝ → p → ℝ), S ≤ Submodule.span ℂ (Set.range fun i x => (v x i : ℂ)) ∧ ∀ x i,
    (∀ γ, v (int_to_real_matrix_map (R₀.ρ γ) *ᵥ x) i = (int_to_real_matrix_map (R.ρ γ) *ᵥ v x) i) ∧ DifferentiableAt ℝ (v · i) x ∧
      ∀ w, fderiv ℝ (v · i) x (R₀.K w *ᵥ x) = (R.K w *ᵥ v x) i
variable {R₀}
theorem lie_algebra_data.mul {S S'} (h : lie_algebra_data R₀ S) (h' : lie_algebra_data R₀ S') : lie_algebra_data R₀ (S * S') := by
  obtain ⟨p, _, _, R, v, a, b⟩ := h
  obtain ⟨q, _, _, R', v', a', b'⟩ := h'
  refine ⟨p × q, inferInstance, inferInstance, kron_id R R', fun x y => v x y.1 * v' x y.2, (mul_le_mul' a a').trans ?_,
    fun x i => ⟨fun γ => ?_, (b x _).2.1.mul (b' x _).2.1, fun w => ?_⟩⟩
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), funext fun x => ofReal_mul _ _⟩
  · rw [show int_to_real_matrix_map ((kron_id R R').ρ γ) = _ from det_kronecker_product _ _, a1_2, ← (b x _).1, ← (b' x _).1]
  · rw [show (kron_id R R').K w = _ + _ from rfl, add_mulVec, Pi.add_apply, a1_2, a1_2, one_mulVec, one_mulVec,
      fderiv_fun_mul (b x _).2.1 (b' x _).2.1, ← (b x _).2.2, ← (b' x _).2.2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
variable (R₀) in
def integrality_transfer_through_injective_map : Subalgebra ℂ (vec_2 n ℝ → ℂ) where
  carrier := {F | ∃ S, lie_algebra_data R₀ S ∧ 1 ∈ S ∧ F ∈ S}
  mul_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : vec_2 n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b',
    Submodule.mul_mem_mul c c'⟩
  add_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : vec_2 n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b', by
    simpa only [mul_one, one_mul] using add_mem (Submodule.mul_mem_mul c b') (Submodule.mul_mem_mul b c')⟩
  algebraMap_mem' t := ⟨1, ⟨Unit, inferInstance, inferInstance, triv g Unit, fun _ _ => 1,
    Submodule.one_le.2 (Submodule.subset_span ⟨(), rfl⟩), fun x i => ⟨fun γ => by
      rw [show int_to_real_matrix_map ((triv g Unit).ρ γ) = 1 from det_one_eq_one, one_mulVec], differentiableAt_const _, fun w => by
        rw [show (triv g Unit).K w = 0 from rfl]; simp⟩⟩, Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem t⟩
theorem lift_to_extended_index (u1 : beta_representation_prop) (double_submodule_via_product : derivation_integrality) {L : structure_alt_jac n} {y : vec_2 n ℝ} (hy : y ∈ special_mu_set L) (a : ∀ γ, parabolic_automorphism_structure L (int_to_real_matrix_map (R₀.ρ γ)))
    (b : ∀ w, ∃ z, R₀.K w = ad L ℝ z) : is_polynomial_function_analytic_geometry_and_lie_algebra (integrality_transfer_through_injective_map R₀) unit_conjugate := fun i => by
  obtain ⟨R, r1, r2⟩ : ∃ R : represented_structure g (Fin n × Fin n), (∀ γ, int_to_real_matrix_map (R.ρ γ) = int_to_real_matrix_map (R₀.ρ γ) ⊗ₖ (int_to_real_matrix_map (R₀.ρ γ⁻¹))ᵀ) ∧
      ∀ v, R.K v = R₀.K v ⊗ₖ (1 : sq_matrix n ℝ)ᵀ + (1 : sq_matrix n ℝ) ⊗ₖ (-R₀.K v)ᵀ :=
    ⟨kron_id R₀ (dual_rep u1 double_submodule_via_product R₀), fun γ => det_kronecker_product (R₀.ρ γ) (R₀.ρ γ⁻¹)ᵀ, fun v => by rw [transpose_one]; rfl⟩
  have t0 : ∀ z, (ad L ℝ z).trace = 0 := fun z => unit_factor_two (by
    have u := (M_nonsingular (R := ℝ) hy).isUnit
    have := congrArg (fun M => (M * (transpose_relation L ℝ)⁻¹).trace) (ad_transpose_anti_commute (L := L) z)
    simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
    rwa [trace_mul_cycle, nonsing_inv_mul _ u, one_mul] at this)
  have k : ∀ A : sq_matrix n ℝ, (fun x => ((A * (ad L ℝ x + 1)).trace : ℂ)) ∈ Submodule.span ℂ
      (Set.range fun (j : Fin n × Fin n) x => ((ad L ℝ x + 1) j.1 j.2 : ℂ)) := fun A => by
    convert sum_mem (t := Finset.univ) fun j _ => sum_mem (t := Finset.univ) fun l _ =>
      Submodule.smul_mem _ (A j l : ℂ) (Submodule.subset_span (Set.mem_range_self (l, j))) using 1
    funext x
    simp only [trace, diag, mul_apply, ofReal_sum, ofReal_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨_, ⟨_, inferInstance, inferInstance, R, fun x j => (ad L ℝ x + 1) j.1 j.2, le_rfl, fun x j => ?_⟩, ?_, ?_⟩
  · have d := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ j.1 j.2 ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℝ)).hasFDerivAt (x := x) |>.add_const
      ((1 : sq_matrix n ℝ) j.1 j.2)
    refine ⟨fun γ => ?_, d.differentiableAt, fun w => (DFunLike.congr_fun d.fderiv _).trans ?_⟩
    · have e : int_to_real_matrix_map (R₀.ρ γ) * int_to_real_matrix_map (R₀.ρ γ⁻¹) = 1 := by rw [← matrix_mul_cast_commutes, ← map_mul, mul_inv_cancel, map_one, det_one_eq_one]
      rw [r1, kronecker_matvec_identity, mul_add, add_mul, mul_one, e,            ← (a γ).ad_linear_expansion e]
    · obtain ⟨z, e⟩ := b w
      rw [r2, add_mulVec, Pi.add_apply, kronecker_matvec_identity, kronecker_matvec_identity, ← Matrix.add_apply, e]
      exact congrFun (congrFun ((ad_antisymmetry_lie_algebra_adjoint_properties z x).trans (by noncomm_ring)) _) _
  · convert k ((n : ℝ)⁻¹ • 1) using 1
    funext x
    rw [smul_mul_assoc, one_mul, trace_smul, trace_add, t0, trace_one, Fintype.card_fin, zero_add, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.pos.ne')]
    rfl
  · convert k (ad L ℝ (Pi.single i 1 ᵥ* (transpose_relation L ℝ)⁻¹)) using 1
    funext x
    rw [mul_add, mul_one, trace_add, t0, add_zero, ← ad_trace_bilinear_form, dotProduct_mulVec, vecMul_vecMul,
      nonsing_inv_mul _ (M_nonsingular hy).isUnit, vecMul_one, single_one_dotProduct]
    rfl
theorem level_c_preservation (key : degree_growth_transfer) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)}
    (hc : good_set_conditions h S Γ) (hS : IsConnected S) {F} (hF : F ∈ integrality_transfer_through_injective_map R₀) {x} (z : ∀ γ ∈ Γ, F (int_to_real_matrix_map (R₀.ρ γ) *ᵥ x) = 0) {A : sq_matrix n ℝ}
    (m : A ∈ Submodule.span ℝ {A | ∃ q ∈ S, ∃ q' ∈ S, A = R₀.K q.2.1 - R₀.K q'.2.1}) :
    ∀ γ ∈ Γ, F (int_to_real_matrix_map (R₀.ρ γ) *ᵥ exp A *ᵥ x) = 0 := fun γ hγ => by
  obtain ⟨_, ⟨p, _, _, R, v, a, b⟩, -, hF⟩ := hF
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (a hF)
  obtain ⟨M, m1, double_poly_map⟩ : ∃ M ∈ Submodule.span ℝ ((fun γ => int_to_real_matrix_map (R.ρ γ)) '' Γ), ∀ x i,
      fderiv ℝ (v · i) x (A *ᵥ x) = (M *ᵥ v x) i := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨q, hq, q', hq', rfl⟩ := m
      exact ⟨_, K_difference_in_span key hc hS R hq hq', fun x i => by simp only [sub_mulVec, map_sub, (b x i).2.2, Pi.sub_apply]⟩
    | zero => exact ⟨0, zero_mem _, fun x i => by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨⟨M, a, b⟩, M', a', b'⟩ := And.intro p q
      exact ⟨_, add_mem a a', fun x i => by simp only [add_mulVec, map_add, b, b', Pi.add_apply]⟩
    | smul t _ _ p =>
      obtain ⟨M, a, b⟩ := p
      exact ⟨_, Submodule.smul_mem _ t a, fun x i => by simp only [smul_mulVec, map_smul, b, Pi.smul_apply]⟩
  let l : (p → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ c
  have e : ∀ γ x, (∑ i, c i • fun x => (v x i : ℂ)) (int_to_real_matrix_map (R₀.ρ γ) *ᵥ x) = l (int_to_real_matrix_map (R.ρ γ) *ᵥ v x) := fun γ x => by
    simp only [l, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, real_smul, mul_comm,
      fun i => (b x i).1]
  have mem_sup_iff_sub_mul : ∀ w, w ∈ ⨅ γ ∈ Γ, LinearMap.ker (l ∘ₗ (int_to_real_matrix_map (R.ρ γ)).mulVecLin) ↔ ∀ γ ∈ Γ, l (int_to_real_matrix_map (R.ρ γ) *ᵥ w) = 0 := fun w => by
    simp only [Submodule.mem_iInf]
    rfl
  have indicator_vec : ∀ t, HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ x) (A *ᵥ exp (t • A) *ᵥ x) t := fun t => by
    rw [mulVec_mulVec, (((Commute.refl A).smul_right t).exp_right).eq, ← mulVec_mulVec]
    exact hasDerivAt_pi.2 fun j => by simpa only [single_one_dotProduct] using matrix_entrywise_analytic_complex_structure_analytic_matrices.G.exp_of_nilpotent_truncated_series A (Pi.single j 1) x t
  have := (mem_sup_iff_sub_mul _).1 (ode_submodule_invariance (M := M) (u := fun t => v (exp (t • A) *ᵥ x)) (fun w hw => Submodule.span_le
    (p := Submodule.comap ((mulVecBilin ℝ ℝ).flip w) _) |>.2 (by
      rintro _ ⟨δ, hδ, rfl⟩
      refine (mem_sup_iff_sub_mul _).2 fun γ hγ => Eq.trans (congrArg l ?_) ((mem_sup_iff_sub_mul _).1 hw _ (mul_mem hγ hδ))
      rw [map_mul, matrix_mul_cast_commutes]
      exact mulVec_mulVec _ _ _) m1) (fun t => hasDerivAt_pi.2 fun i =>
        ((b _ i).2.1.hasFDerivAt.comp_hasDerivAt t (indicator_vec t)).congr_deriv (double_poly_map _ i))
    ((mem_sup_iff_sub_mul _).2 fun γ hγ => by rw [← e, zero_smul, NormedSpace.exp_zero, one_mulVec, z γ hγ])) γ hγ
  rwa [one_smul, ← e] at this
end
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem rational_num_bound (ch : N.arc_relation_property) {𝓡 : Subalgebra ℂ (vec_2 D.n ℝ → ℂ)} (h : is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 unit_conjugate) (P : MvPolynomial (Fin D.n) ℂ) :
    ∃ F ∈ 𝓡, ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0 ↔ F x = 0 := by
  have a : matrix_entrywise_polynomial_growth_bound 𝓡 D.pm := by
    have := matrix_entrywise_polynomial_growth_bound.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) fun i j => sub_mem (matrix_entrywise_polynomial_growth_bound.smul (𝓡.algebraMap_mem I) h.ad i j) (h.ad.mul h.ad i j)
    simp only [← sq] at this
    exact this
  have b : matrix_meromorphic_entries 𝓡 fun x => D.pm x * D.pm D.y₀ + (1 - D.pm x) * (1 - D.pm D.y₀) := (a.mul (.const _)).add
    (matrix_entrywise_polynomial_growth_bound.mul (fun i j => sub_mem (matrix_entrywise_polynomial_growth_bound.const 1 i j) (a i j)) (.const _))
  suffices k : ∃ F ∈ 𝓡, ∃ G ∈ 𝓡, ∀ x ∈ D.X, G x ≠ 0 ∧ MvPolynomial.eval (D.co D.y₀ x) P * G x = F x from
    k.imp fun F ⟨m, _, _, k⟩ => ⟨m, fun x hx => by rw [← (k x hx).2, mul_eq_zero, or_iff_left (k x hx).1]⟩
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨_, 𝓡.algebraMap_mem c, 1, one_mem _, fun x _ => by simp⟩
  | add p q i j =>
    obtain ⟨⟨F, f, G, g, i⟩, F', f', G', g', j⟩ := And.intro i j
    exact ⟨_, add_mem (mul_mem f g') (mul_mem f' g), _, mul_mem g g', fun x m => ⟨mul_ne_zero (i x m).1 (j x m).1, by
      simp only [map_add, Pi.add_apply, Pi.mul_apply, ← (i x m).2, ← (j x m).2]
      ring⟩⟩
  | mul_X p k i =>
    obtain ⟨F, f, G, g, i⟩ := i
    refine ⟨_, mul_mem f (𝓡.smul_mem (matrix_entrywise_polynomial_growth_bound.map_submodule_by_linear b.val_adjugate (a.map_submodule_by_linear fun i => 𝓡.algebraMap_mem (unit_conjugate D.y₀ i)) k) I), _, mul_mem g b.det,
      fun x m => ?_⟩
    have n := (((ch D).1 _ polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace).2 x m).2.2.1
    refine ⟨mul_ne_zero (i x m).1 n, ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, (i x m).2, data_bundle_almost_complex_lattice_automorphic.co, Matrix.inv_def,
      Ring.inverse_eq_inv', smul_mulVec, smul_comm, Pi.smul_apply, smul_eq_mul, mul_comm _⁻¹]
    exact congrArg _ (inv_mul_cancel_right₀ n _)
theorem orbit_decomposition_via_ad_exp (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) {U y x} (h : D.compatible_tau_lie U y) (m : x ∈ D.shifted_set U y) :
    ∃ z ∈ real_span_lie U, x = exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ y := by
  have h0 := X_mem_domain_of_L h.1
  have k : ∀ y, D.compatible_tau_lie U y → ∀ v ∈ real_span_lie U, left_mult_conjugation D.L y *ᵥ v ∈ real_span_lie U := fun y h v m => by
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem m (Submodule.smul_mem _ _ (ad_real_span_closure h.2.2 _ (ad_real_span_closure h.2.2 _ m)))
  have h' := ((galois_gl_finite_fiber_3 D U y h).1 x m).1
  obtain ⟨Y, p, rfl⟩ := galois_descent_framework.geodesic_trace_ball_properties.to_mvpolynomial h.1 m.1
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h0) (p.sym h0)
  obtain ⟨d⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h0) (c.sym (galois_descent_framework.geodesic_trace_ball_properties.exp_decay_factor 1))
  have e := galois_descent_framework.geodesic_trace_ball_properties.to_transfer_data h0 p c 1
  rw [one_smul] at e
  have := d.lift_matrix_invariance (U := real_span_lie U) (fun v m => by
    have := k _ h _ (k _ h' v m)
    rwa [mulVec_mulVec, e, ← mul_assoc, left_mult_involution h0.1, one_mul] at this)
    ((fun a => a / (Real.exp a - 1)) ∘ fun t => Real.log t / -2) _ m.2
  rw [show galois_descent_framework.geodesic_trace_ball_properties.upper_tail_sup D.L y Y - y = (c.F Real.exp - 1) *ᵥ y by rw [sub_mulVec, one_mulVec, ← (ex_eq_ad_exp c).1]; rfl,
    mulVec_mulVec, c.ext' (M := _ * _) (N := ad D.L ℝ Y) fun a _ v boolean_component_weight => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, c.primrec_fst_of_tuple boolean_component_weight, mulVec_sub, mulVec_smul, d.primrec_fst_of_tuple (c.primrec_fst_of_tuple boolean_component_weight _), boolean_component_weight, smul_smul,
        ← sub_smul, Function.comp_apply, galois_descent_framework.geodesic_trace_ball_properties.exp_decay_factor, Real.log_exp, mul_one, mul_div_cancel_left₀ _ (by norm_num),
        ← sub_one_mul]
      obtain rfl | n := eq_or_ne a 0
      · simp
      · rw [mul_div_cancel₀ _ (sub_ne_zero.2 (mt (Real.exp_eq_one_iff a).1 n))]] at this
  exact ⟨_, this, by rw [ad_antisymmetric_simultaneous_diagonalization_lie Y, mulVec_neg, ad_y_squared_neg_one h.1 ((pp_membership_iff h0).2 p), neg_neg]; rfl⟩
end almost_complex_lattice_automorphic.H.analytic_continuation_smooth_submodule
