import Proofs.directional_derivative_analytic
import Proofs.adjoint_action_invariance
import Proofs.adjugate_matrix_idempotent
import Proofs.matrix_exponential_convergence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L
open NormedSpace (exp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {e : sq_matrix D.n ℝ} {y : vec_2 D.n ℝ}

theorem auxiliary_main (a w : vec_2 D.n ℂ) : (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w).trace = 0 := by
  have u := (M_nonsingular (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (transpose_relation D.L ℂ)⁻¹).trace) (show (ad D.L ℂ a * ad D.L ℂ a * ad D.L ℂ w)ᵀ * transpose_relation D.L ℂ =
      transpose_relation D.L ℂ * -(ad D.L ℂ w * (ad D.L ℂ a * ad D.L ℂ a)) by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad D.L ℂ w)ᵀ * (ad D.L ℂ a)ᵀ * ad_transpose_anti_commute (L := D.L) a -
      (ad D.L ℂ w)ᵀ * ad_transpose_anti_commute (L := D.L) a * ad D.L ℂ a + ad_transpose_anti_commute (L := D.L) w * ad D.L ℂ a * ad D.L ℂ a)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose] at this
  rw [trace_mul_cycle (transpose_relation D.L ℂ), nonsing_inv_mul _ u, one_mul, trace_neg, trace_mul_comm (ad D.L ℂ w)] at this
  linear_combination this / 2
theorem single_is_conj {n : ℕ} (i : Fin n) : (Pi.single i 1 : vec_2 n ℂ) = unit_conjugate (Pi.single i 1) := funext fun j => by
  simp [unit_conjugate, Pi.single_apply, apply_ite ofReal]
theorem ad_product_in_span {u v : ℝ → vec_2 D.n ℂ} {u' v' : vec_2 D.n ℂ} (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => ad D.L ℂ (u t) *ᵥ v t) (ad D.L ℂ u' *ᵥ v 0 + ad D.L ℂ (u 0) *ᵥ v') 0 := hasDerivAt_pi.2 fun i => by
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 a k).mul_const _).fun_mul (hasDerivAt_pi.1 b j)
theorem unit_avoidance_subset {P : vec_2 D.n ℂ → Prop} (k : ∀ᶠ x in 𝓝[D.X] y, P (unit_conjugate x)) (Z : vec_2 D.n ℝ) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧
    ∃ u : ℝ → vec_2 D.n ℂ, u 0 = unit_conjugate x ∧ HasDerivAt u (ad D.L ℂ (unit_conjugate Z) *ᵥ unit_conjugate x) 0 ∧ ∀ᶠ t in 𝓝 0, P (u t) :=
  (Eventually.and self_mem_nhdsWithin (eventually_eventually_nhdsWithin.2 k)).mono fun x m =>
    ⟨m.1, fun t => unit_conjugate (exp (t • ad D.L ℝ Z) *ᵥ x), by simp, (standard_derivative_on_ratfunc _ x (real_to_complex_linear_map_simultaneous_diagonalization_lie _)).congr_deriv (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie Z x).symm,
      (tendsto_nhdsWithin_iff.2 ⟨((continuous_exp_smul_delta_alt _).matrix_mulVec continuous_const).tendsto' 0 x (by simp),
        .of_forall fun t => by rw [← ad_smul_linear_bilinear_symplectic_bounds]; exact exp_ad_preserves_set _ m.1⟩).eventually m.2⟩
variable (y) in
def integer_vector_equiv : Set (vec_2 D.n ℂ) := {w | ∀ᶠ x in 𝓝[D.X] y, -I • ad D.L ℂ (unit_conjugate x) *ᵥ w + ad D.L ℂ (unit_conjugate x) *ᵥ ad D.L ℂ (unit_conjugate x) *ᵥ w = 0}
theorem invariant_subspace_closed_under_ad (Z : vec_2 D.n ℝ) : ∀ w ∈ integer_vector_equiv y, ad D.L ℂ (unit_conjugate Z) *ᵥ w ∈ integer_vector_equiv y := fun w m =>
  (unit_avoidance_subset (P := fun u => -I • ad D.L ℂ u *ᵥ w + ad D.L ℂ u *ᵥ ad D.L ℂ u *ᵥ w = 0) m Z).mono fun x ⟨_, u, u0, d, k⟩ => by
    have d1 := ad_product_in_span d (hasDerivAt_const 0 w)
    have := ((d1.fun_const_smul (-I)).fun_add (ad_product_in_span d d1)).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq k)
    have z := congrArg (ad D.L ℂ (unit_conjugate Z) *ᵥ ·) k.self_of_nhds
    simp only [u0, ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, mulVec_zero, add_zero, mulVec_sub, mulVec_add, mulVec_smul] at this z
    linear_combination (norm := module) z - this
theorem group_action_tangent_stabilizer {g : sq_matrix D.n ℂ} (a : N.is_good_transform D g) (k : ∀ᶠ x in 𝓝[D.X] y, N.is_fixed_point_condition D g x x) (Z : vec_2 D.n ℝ) :
    g *ᵥ unit_conjugate Z - unit_conjugate Z ∈ integer_vector_equiv y := by
  refine (unit_avoidance_subset (P := fun u => I • ad D.L ℂ u *ᵥ (u - g *ᵥ u) = -(u - g *ᵥ u)) (k.mono fun x m => ?_) Z).mono
    fun x ⟨m, u, u0, d, k⟩ => ?_
  · rw [← smul_mulVec]
    exact p_adic_field_data.wt (real_vector_in_range (X_mem_domain_of_L m.1)) (by rw [p_adic_field_data, ← via_exponential]; exact m.2)
  have d1 : HasDerivAt (fun t => u t - g *ᵥ u t) (_ - g *ᵥ ad D.L ℂ (unit_conjugate Z) *ᵥ unit_conjugate x) 0 :=
    d.fun_sub (hasDerivAt_pi.2 fun i => HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 d j).const_mul (g i j))
  have t := ((ad_product_in_span d d1).fun_const_smul I).unique (d1.fun_neg.congr_of_eventuallyEq k)
  have z := k.self_of_nhds
  rw [u0] at z t
  have l := congrArg (· *ᵥ (g *ᵥ unit_conjugate Z - unit_conjugate Z)) (indicator_energy_bound (real_vector_in_range (X_mem_domain_of_L m)) (W := ad D.L ℂ (unit_conjugate x - g *ᵥ unit_conjugate x)) (by
    rw [← adjugate_mul_smul_Leibniz, adjoin_matrix, smul_mulVec, z, ad_negation_simultaneous_diagonalization_lie])).2.1
  have r : I • ad D.L ℂ (unit_conjugate x) *ᵥ ad D.L ℂ (g *ᵥ unit_conjugate Z - unit_conjugate Z) *ᵥ g *ᵥ unit_conjugate x = -(ad D.L ℂ (g *ᵥ unit_conjugate Z - unit_conjugate Z) *ᵥ g *ᵥ unit_conjugate x) := by
    have z := congrArg (ad D.L ℂ (unit_conjugate Z) *ᵥ ·) z
    simp only [ad_antisymmetry_lie_algebra_adjoint_properties, ad_subtractive_simultaneous_diagonalization_lie, parabolic_automorphism_structure.commutator_x a.2, sub_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_neg] at t z ⊢
    linear_combination (norm := module) z - t
  generalize g *ᵥ unit_conjugate Z - unit_conjugate Z = w at l r ⊢
  rw [show ad D.L ℂ w *ᵥ g *ᵥ unit_conjugate x = ad D.L ℂ (unit_conjugate x - g *ᵥ unit_conjugate x) *ᵥ w - ad D.L ℂ (unit_conjugate x) *ᵥ w by
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie w]; abel] at r
  have r := congrArg (ad D.L ℂ (unit_conjugate x) *ᵥ ·) r
  have c := congrArg (· *ᵥ w) (ad_left_cubed_is_neg_self (X_mem_domain_of_L m))
  simp only [p_plus, adjoin_matrix, smul_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, zero_mulVec, mulVec_sub, mulVec_neg, pow_three,
    neg_mulVec] at l r c
  generalize ad D.L ℂ (unit_conjugate x - g *ᵥ unit_conjugate x) *ᵥ w = q at l r
  have l' := (smul_eq_zero.1 (show (2⁻¹ * I) • (ad D.L ℂ (unit_conjugate x) *ᵥ q + I • ad D.L ℂ (unit_conjugate x) *ᵥ ad D.L ℂ (unit_conjugate x) *ᵥ q) = 0 by
    linear_combination (norm := module) l)).resolve_left (by simp)
  linear_combination (norm := module) l' - r - I • c

variable (h : idempotent_projection D e)
include h
theorem c_i_in_E : is_idempotent_adjoint_compatible D (e.map ofReal) := (e_is h).map ofRealHom
theorem witt_ideal (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) {W : Set (vec_2 D.n ℂ)} (c : ∀ Z, ∀ w ∈ W, ad D.L ℂ (unit_conjugate Z) *ᵥ w ∈ W)
    (k : ∀ w ∈ W, s • ad D.L ℂ (unit_conjugate y) *ᵥ w + ad D.L ℂ (unit_conjugate y) *ᵥ ad D.L ℂ (unit_conjugate y) *ᵥ w = 0) : ∀ w ∈ W, e.map ofReal *ᵥ w = 0 := by
  let S : Submodule ℝ (vec_2 D.n ℝ) :=
    { carrier := {v | ∀ w ∈ W, real_to_complex_linear_map_simultaneous_diagonalization_lie _ v ⬝ᵥ transpose_relation D.L ℂ *ᵥ w = 0}
      add_mem' := fun a b w p => by rw [map_add, add_dotProduct, a w p, b w p, add_zero]
      zero_mem' := fun w _ => by rw [map_zero, zero_dotProduct]
      smul_mem' := fun r a b w p => by rw [map_smul, smul_dotProduct, b w p, smul_zero] }
  have m : y ∈ S := fun w p => by
    have := congrArg trace (ext_of_mulVec_single (M := s • (ad D.L ℂ (unit_conjugate y) * ad D.L ℂ w) +
      ad D.L ℂ (unit_conjugate y) * ad D.L ℂ (unit_conjugate y) * ad D.L ℂ w) (N := 0) fun i => by
        simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie w, single_is_conj, mulVec_neg, smul_neg, ← neg_add, neg_eq_zero]
        exact k _ (c _ w p))
    rw [trace_add, auxiliary_main, add_zero, trace_smul, trace_zero, ← ad_trace_bilinear_form] at this
    exact (smul_eq_zero.1 this).resolve_left s0
  have le : beta_characterization_via_ring_hom D ≤ S := Submodule.span_le.2 fun x p => by
    obtain ⟨b, q, rfl⟩ := (complexify_cone_eq_image (X_mem_domain_of_L hy)).1.le ((on_X_is_X hy).ge p)
    obtain ⟨Y, -, r, -⟩ := exp_map_from_set_membership (X_mem_domain_of_L hy) q
    exact r ▸ (N.matrix_exponential_convergence.matrix_exp_properties_hold.1 _ _).2.1 S (fun v a w p => by
      rw [← eq_real_to_complex, ← matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_skew_orthogonality, neg_eq_zero]; exact a _ (c Y w p)) y m
  refine fun w p => eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (funext fun i => ?_)
  have := le (h.2 (Pi.single i 1)).1 w p
  rw [mulVec_single_one] at this
  rwa [mulVec_mulVec, ← (c_i_in_E h).transpose_relation, ← mulVec_mulVec]
theorem e_fixes_tangent_vector (hy : y ∈ D.X) : e.map ofReal *ᵥ unit_conjugate y = unit_conjugate y := by rw [← mat_vec_mul_commutes_real_embedding, h.1 y hy]
theorem e_fixes_d_vector (hy : y ∈ D.X) : e.map ofReal * D.filter_add_step y = D.filter_add_step y := by
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← (c_i_in_E h).ad, e_fixes_tangent_vector h hy]
theorem matrix_conjugate (c : compatible_data D) (s : ∀ i j, c.σ (e i j) = e i j) : c.h * e.map ofReal = e.map ofReal * c.h := by
  obtain ⟨m, m', a, -, o⟩ := c.ok
  have i := mul_nonsing_inv _ a.1
  have i' := mul_eq_one_comm.1 i
  have p := e_fixes_d_vector h m'
  have c_i_in_E := c_i_in_E h
  have norm_estimate_quadratic_remainder : c.σ.mapMatrix (e.map ofReal) = e.map ofReal := Matrix.ext s
  have q : e.map ofReal * e.map ofReal = e.map ofReal := (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [e_is_idempotent h]; rfl)
  have id := fun W => witt_ideal h m I_ne_zero (W := W)
  generalize c.h⁻¹ = g at i i'
  generalize e.map ofReal = E at *
  have c1 : is_idempotent_adjoint_compatible D (1 - g * E * c.h) := fun x => by
    linear_combination (norm := noncomm_ring) i' * ad D.L ℂ x * g * E * c.h - g * a.2 x * g * E * c.h -
      g * ad D.L ℂ (c.h *ᵥ x) * i * E * c.h - g * c_i_in_E (c.h *ᵥ x) * c.h + g * E * a.2 x
  have c2 : is_idempotent_adjoint_compatible D (c.σ.mapMatrix.symm (1 - g * E * c.h)) := c1.map c.σ.symm.toRingHom
  have z : c.σ.mapMatrix.symm (1 - g * E * c.h) * D.filter_add_step c.y = 0 := c.σ.mapMatrix.injective (by
    rw [map_mul, RingEquiv.apply_symm_apply, map_zero, RingEquiv.mapMatrix_apply]
    linear_combination (norm := noncomm_ring) g * E * o - g * p * c.h * (D.filter_add_step c.y).map c.σ - g * o - i' * (D.filter_add_step c.y).map c.σ)
  have z' := congrArg c.σ.mapMatrix (show E * c.σ.mapMatrix.symm (1 - g * E * c.h) = 0 from mulVec_injective (funext fun v => (mulVec_mulVec v E _).symm.trans
    ((id (Set.range (c.σ.mapMatrix.symm (1 - g * E * c.h)).mulVec) (by
      rintro Z _ ⟨v, rfl⟩; exact ⟨ad D.L ℂ (unit_conjugate Z) *ᵥ v, by rw [mulVec_mulVec, mulVec_mulVec, c2]⟩) (by
      rintro _ ⟨v, rfl⟩
      rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step, mul_neg, neg_eq_zero, mul_smul_comm, smul_eq_zero_iff_right (inv_ne_zero (two_ne_zero' ℂ)), mul_add, mul_smul_comm, pow_two, ← mul_assoc,
        data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← c2, mul_assoc (ad _ _ _), ← c2] at z
      simpa only [add_mulVec, smul_mulVec, ← mulVec_mulVec, zero_mulVec] using congrArg (· *ᵥ v) z) _ ⟨v, rfl⟩).trans
        (zero_mulVec v).symm)))
  rw [map_mul, RingEquiv.apply_symm_apply, map_zero, norm_estimate_quadratic_remainder] at z'
  have d := toLin'.map_eq_zero_iff.1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := toLin' (g * E * c.h - E)) (by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul]
    congr 1
    linear_combination (norm := noncomm_ring) g * E * i * E * c.h + g * q * c.h + q + z' + z' - c_i_in_E.special_perm_commutes_with_product c1)).1 (by
    rw [trace_toLin'_eq, trace_sub, trace_mul_cycle, i, one_mul, sub_self]))
  linear_combination (norm := noncomm_ring) i * E * c.h - c.h * d
omit h
theorem central_idempotent_axioms_conclusion : central_idempotent_axioms := fun D e h => ⟨e_is_idempotent h, fun x => ⟨((c_i_in_E h).ad x).symm, (c_i_in_E h x).trans ((c_i_in_E h).ad x).symm⟩, matrix_conjugate h,
  fun y hy => ⟨fun g g' q => ⟨congrArg Classical.epsilon (funext fun x => by
    rw [N.is_fixed_point_condition, N.is_fixed_point_condition, ← e_fixes_tangent_vector h hy, mulVec_mulVec, mulVec_mulVec, q]), by
    have c : D.e2 (D.co D.y₀ y) * e.map ofReal = e.map ofReal * D.e2 (D.co D.y₀ y) :=
      ((Commute.one_left _).add_left (c_i_in_E h _)).add_left ((Commute.pow_left (c_i_in_E h _) 2).smul_left _)
    have k : ∀ g, D.filter_add_step D.y₀ * g * D.e2 (D.co D.y₀ y) * D.filter_add_step D.y₀ =
        D.filter_add_step D.y₀ * (g * e.map ofReal) * D.e2 (D.co D.y₀ y) * D.filter_add_step D.y₀ := fun g => by
      linear_combination (norm := noncomm_ring) D.filter_add_step D.y₀ * g * c * D.filter_add_step D.y₀ - D.filter_add_step D.y₀ * g * D.e2 (D.co D.y₀ y) * e_fixes_d_vector h y0_in_X_adjoint_action_invariant_subspace
    rw [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, data_bundle_almost_complex_lattice_automorphic.twisted_determinant, k g, k g', q]⟩, fun g a k => by
    have z : e.map ofReal * g = e.map ofReal := ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, single_is_conj]
      exact witt_ideal h hy (neg_ne_zero.2 I_ne_zero) invariant_subspace_closed_under_ad (fun w m => m.self_of_nhdsWithin hy) _ (group_action_tangent_stabilizer a k _)
    refine ((isUnit_iff_isUnit_det (gᵀ * transpose_relation D.L ℂ)).2 (by
      rw [det_mul, det_transpose]; exact a.1.mul (M_nonsingular D.mem).isUnit)).mul_left_cancel ?_
    rw [← mul_assoc, parabolic_automorphism_structure.transpose_relation a.2 (mul_nonsing_inv g a.1), mul_assoc, ← (c_i_in_E h).transpose_relation, ← mul_assoc, ← transpose_mul, z]⟩⟩

end almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace
