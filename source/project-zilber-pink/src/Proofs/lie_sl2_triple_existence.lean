import Proofs.exp_nilpotent_semisimple
import Proofs.graded_algebra_submonoids
import Proofs.adjoint_trace_form
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix
open Matrix almost_complex_lattice_automorphic.L
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]
section
variable (u : (transpose_relation L K).det ≠ 0)
include u
theorem rep (φ : vec_2 n K →ₗ[K] K) : ∃ y, ∀ x, x ⬝ᵥ transpose_relation L K *ᵥ y = φ x := ⟨(transpose_relation L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem Q_to_B {y : vec_2 n K} (h : ∀ x, x ⬝ᵥ transpose_relation L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem ad_compat_cast {y : vec_2 n K} (h : ad L K y = 0) : y = 0 := Q_to_B u fun x => by rw [ad_trace_bilinear_form, h, mul_zero, trace_zero]
theorem ad_surjective {δ : sq_matrix n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u.isUnit).mul_left_cancel (matrix_bilinear_form_injective fun a b => ?_)⟩
  have : _ = (ad L K (ad L K b *ᵥ a) * δ).trace := e (ad L K b *ᵥ a)
  rw [ad_trace_bilinear_form, ad_antisymmetry_lie_algebra_adjoint_properties] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_trace_bilinear_form, ad_trace_bilinear_form, d, ad_antisymmetry_lie_algebra_adjoint_properties]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm
theorem nilpotent_adjoint_preimage {e : vec_2 n K} (h : IsNilpotent (ad L K e)) : ∃ z, (ad L K e * ad L K e) *ᵥ z = e := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L K e * ad L K e).mulVecLin) f inferInstance
  obtain ⟨y, hy⟩ := rep u φ
  have z : ad L K e *ᵥ ad L K e *ᵥ y = 0 := Q_to_B u fun x => by
    have : φ ((ad L K e * ad L K e) *ᵥ x) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, ad_skew_orthogonality, ad_skew_orthogonality, neg_neg] at this
  refine p ?_
  rw [← hy, ad_trace_bilinear_form, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (nilpotent_XE_from_commutator K (Y := ad L K (ad L K e *ᵥ y)) h (by rw [ad_antisymmetry_lie_algebra_adjoint_properties, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, z, ad_zero_simultaneous_diagonalization_lie])))).eq_zero
end
theorem sl2_triple_existence (u : (transpose_relation L K).det ≠ 0) {e : vec_2 n K} (h : IsNilpotent (ad L K e)) {s : sq_matrix n K} (hs : parabolic_automorphism_structure L s)
    (at_5 : Module.End.IsSemisimple (toLin' s)) (property_embedding_monotone_in_R : s *ᵥ e = e) : ∃ h f, s *ᵥ f = f ∧ ad L K e *ᵥ f = h ∧ ad L K h *ᵥ e = (2 : K) • e ∧
      ad L K h *ᵥ f = -((2 : K) • f) := by
  have c : ∀ v, s *ᵥ ad L K e *ᵥ v = ad L K e *ᵥ s *ᵥ v := fun v => by rw [hs.commutator_x, property_embedding_monotone_in_R]
  obtain ⟨z, integer_matrix_one, total_scale⟩ : ∃ z, ad L K e *ᵥ ad L K e *ᵥ z = -((2 : K) • e) ∧ s *ᵥ z = z := by
    obtain ⟨z, hz⟩ := nilpotent_adjoint_preimage u h
    have m : ∀ v, toLin' (ad L K e * ad L K e) v = ad L K e *ᵥ ad L K e *ᵥ v := fun v => by rw [toLin'_apply, mulVec_mulVec]
    obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := semisimple_invariant_submodule at_5 (toLin' (ad L K e * ad L K e)) fun v f => by
      rw [m] at f ⊢; rw [toLin'_apply, ← c, ← c, f, mulVec_zero]
    obtain ⟨w, a, b⟩ := ev_negation_identity (-((2 : K) • z))
    rw [m, map_neg, map_smul, toLin'_apply, hz] at b
    exact ⟨w, b, sub_eq_zero.1 (pm_identity _ (sub_mem (q_bracket_bound w a) a) (by
      rw [map_sub, m, m, ← c, ← c, b, mulVec_neg, mulVec_smul, property_embedding_monotone_in_R, sub_self]))⟩
  obtain ⟨t, ht⟩ : ∃ t, ad L K e *ᵥ z = t := ⟨_, rfl⟩
  have st : s *ᵥ t = t := by rw [← ht, c, total_scale]
  have r1 : ad L K e * ad L K z = ad L K z * ad L K e + ad L K t := by rw [← ht, ad_antisymmetry_lie_algebra_adjoint_properties, add_sub_cancel]
  rw [ht] at integer_matrix_one
  have r2 : ad L K e * ad L K t = ad L K t * ad L K e - (2 : K) • ad L K e := by
    rw [← ad_smul_linear_bilinear_symplectic_bounds, sub_eq_add_neg, ← ad_negation_simultaneous_diagonalization_lie, ← integer_matrix_one, ad_antisymmetry_lie_algebra_adjoint_properties, add_sub_cancel]
  have minimum_exponential_sum_implies_zero_derivative : ∀ v, ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = ad L K t *ᵥ ad L K e *ᵥ v := fun v => by
    rw [mulVec_add, mulVec_mulVec, r2, sub_mulVec, smul_mulVec, mulVec_smul, sub_add_cancel, mulVec_mulVec]
  have inj : ∀ v, ad L K e *ᵥ v = 0 → ad L K t *ᵥ v + (2 : K) • v = 0 → v = 0 := fun v a b => by
    have : ∀ i : ℕ, ∃ w, ad L K e ^ i *ᵥ w = v := fun i => by
      induction i with
      | zero => exact ⟨v, by simp⟩
      | succ i ih =>
        obtain ⟨w, hw⟩ := ih
        have := congrArg (· *ᵥ w) (power_commutator_identity r1 r2 i)
        have a' : ad L K e ^ (i + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
        simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, eq_neg_of_add_eq_zero_left b] at this
        have p : (i + 1 : K) ≠ 0 := by exact_mod_cast i.succ_ne_zero
        have p' : (i + 2 : K) ≠ 0 := by exact_mod_cast (i + 1).succ_ne_zero
        refine ⟨(-((i + 1) * (i + 2) : K)⁻¹) • ad L K z *ᵥ w, ?_⟩
        rw [mulVec_smul, this]
        match_scalars; field_simp; ring
    obtain ⟨k, hk⟩ := h
    obtain ⟨w, hw⟩ := this k
    rw [← hw, hk, zero_mulVec]
  obtain ⟨⟨y, one_le_y_x⟩, y2⟩ := (LinearMap.injective_iff_surjective (f := ((ad L K t).mulVecLin + (2 : K) • LinearMap.id).restrict
    (p := LinearMap.ker (ad L K e).mulVecLin) (q := LinearMap.ker (ad L K e).mulVecLin) fun v a =>
      show ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = 0 by rw [minimum_exponential_sum_implies_zero_derivative, show ad L K e *ᵥ v = 0 from a, mulVec_zero])).1
    ((injective_iff_map_eq_zero _).2 fun v a => Subtype.ext (inj v.1 v.2 (congrArg Subtype.val a)))
    ⟨ad L K t *ᵥ z + (2 : K) • z, show ad L K e *ᵥ _ = 0 by rw [minimum_exponential_sum_implies_zero_derivative, ht, ad_self_zero]⟩
  have one_le_y_x : ad L K e *ᵥ y = 0 := one_le_y_x
  have y2 : ad L K t *ᵥ y + (2 : K) • y = ad L K t *ᵥ z + (2 : K) • z := congrArg Subtype.val y2
  have f1 : ad L K e *ᵥ (z - y) = t := by rw [mulVec_sub, one_le_y_x, ht, sub_zero]
  have f2 : ad L K t *ᵥ (z - y) = -((2 : K) • (z - y)) := by rw [mulVec_sub]; linear_combination (norm := module) -y2
  refine ⟨t, z - y, sub_eq_zero.1 (inj _ ?_ ?_), f1, by rw [ad_antisymmetric_simultaneous_diagonalization_lie, integer_matrix_one, neg_neg], f2⟩
  · rw [mulVec_sub, ← c, f1, st, sub_self]
  · have := hs.commutator_x t (z - y)
    rw [st, f2, mulVec_neg, mulVec_smul] at this
    rw [mulVec_sub, ← this, f2]; module
abbrev analytic_continuation_data (n : ℕ) (K : Type) [Field K] := vec_2 n K →ₗ[K] sq_matrix n K
def left_mul_end : sq_matrix n K →ₗ[K] Module.End K (analytic_continuation_data n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulLeft K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def right_mul_end : sq_matrix n K →ₗ[K] Module.End K (analytic_continuation_data n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulRight K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def action_end : sq_matrix n K →ₗ[K] Module.End K (analytic_continuation_data n K) := LinearMap.mk₂ K (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem left_mul_apply_lie_exp_nilpotent_decomposition (A : sq_matrix n K) (β x) : left_mul_end A β x = A * β x := rfl
theorem right_mul_apply_lie_exp_nilpotent_decomposition (A : sq_matrix n K) (β x) : right_mul_end A β x = β x * A := rfl
theorem action_apply (A : sq_matrix n K) (β x) : action_end A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem end_ext {a b : Module.End K (analytic_continuation_data n K)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem left_mul_is_lie_hom : multiplicative_map_structure (left_mul_end (n := n) (K := K)) := ⟨end_ext fun _ _ => by rw [left_mul_apply_lie_exp_nilpotent_decomposition, one_mul]; rfl, fun _ => end_ext fun _ _ => by
  simp only [Module.End.mul_apply, left_mul_apply_lie_exp_nilpotent_decomposition, mul_assoc]⟩
theorem right_mul_is_lie_hom : multiplicative_map_structure (right_mul_end (n := n) (K := K)) := ⟨end_ext fun _ _ => by rw [right_mul_apply_lie_exp_nilpotent_decomposition, mul_one]; rfl, fun c => end_ext fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, right_mul_apply_lie_exp_nilpotent_decomposition, mul_assoc]⟩
theorem left_comp_is_lie_hom : multiplicative_map_structure (action_end (n := n) (K := K)) := ⟨end_ext fun _ _ => by rw [action_apply, one_mulVec]; rfl, fun c => end_ext fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, action_apply, mulVec_mulVec]⟩
theorem left_mul_commutes_action (a b : sq_matrix n K) : Commute (left_mul_end a) (action_end b) :=
  show left_mul_end a * action_end b = action_end b * left_mul_end a from end_ext fun _ _ => by simp only [Module.End.mul_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply]
theorem left_mul_commutes_right_mul_lie_exp_nilpotent_decomposition (a b : sq_matrix n K) : Commute (left_mul_end a) (right_mul_end b) :=
  show left_mul_end a * right_mul_end b = right_mul_end b * left_mul_end a from end_ext fun _ _ => by simp only [Module.End.mul_apply, left_mul_apply_lie_exp_nilpotent_decomposition, right_mul_apply_lie_exp_nilpotent_decomposition, mul_assoc]
theorem action_commutes_right_mul (a b : sq_matrix n K) : Commute (action_end a) (right_mul_end b) :=
  show action_end a * right_mul_end b = right_mul_end b * action_end a from end_ext fun _ _ => by simp only [Module.End.mul_apply, right_mul_apply_lie_exp_nilpotent_decomposition, action_apply]
theorem multiplicative_jordan_chevalley {g : sq_matrix n K} (hg : Lie.is_good_transform L g) : ∃ s N : sq_matrix n K, Lie.is_good_transform L s ∧ Module.End.IsSemisimple (toLin' s) ∧
    s ∈ Algebra.adjoin K {g} ∧ IsNilpotent N ∧ g = s * IsNilpotent.exp N ∧ Commute s N ∧
      ∀ x, ad L K (N *ᵥ x) = N * ad L K x - ad L K x * N := by
  obtain ⟨m, m1, s, s1, double_poly_map, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m1 s1
  have k : ∀ a ∈ (Polynomial.aeval (R := K) (toLinAlgEquiv' g)).range, ∃ b ∈ Algebra.adjoin K {g}, toLinAlgEquiv' b = a := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, Polynomial.aeval_mem_adjoin_singleton K g, (Polynomial.aeval_algHom_apply _ g p).symm⟩
  obtain ⟨m, ad_J_is_idempotent_cubed, rfl⟩ := k m m1
  obtain ⟨s, cancellation_mod_three, rfl⟩ := k s s1
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq] at e
  obtain ⟨j, hj⟩ := double_poly_map
  rw [← map_pow, EmbeddingLike.map_eq_zero_iff] at hj
  have c0 := Algebra.commute_of_mem_adjoin_self ad_J_is_idempotent_cubed
  have c1 := Algebra.commute_of_mem_adjoin_singleton_of_commute cancellation_mod_three c0.symm
  have us : IsUnit s := by
    convert IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨j, hj⟩) hg.1 c0.symm.neg_left using 1
    rw [e]; abel
  obtain ⟨s, rfl⟩ := us
  obtain ⟨N, n1, shift_two, degree_triple⟩ := log_of_nilpotent j (s⁻¹.1 * m) (by rw [c1.units_inv_right.symm.mul_pow, pow_succ m, hj, zero_mul, mul_zero])
  have e1 : g = s * IsNilpotent.exp N := by rw [shift_two, mul_add, mul_one, Units.mul_inv_cancel_left, e, add_comm]
  have c2 := degree_triple s ((Commute.refl s.1).units_inv_right.mul_right c1.symm)
  obtain ⟨p, q⟩ := rho_decomposition_unique (left_mul_is_lie_hom (n := n) (K := K)) left_comp_is_lie_hom right_mul_is_lie_hom
    left_mul_commutes_action
    left_mul_commutes_right_mul_lie_exp_nilpotent_decomposition
    action_commutes_right_mul s.inv_mul s.mul_inv c2 n1 s2.minpoly_squarefree
    (toLinAlgEquiv'.injective (by rw [← Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])) (β := ad_linear_map_simultaneous_diagonalization_lie L K)
    (LinearMap.ext fun x => by rw [← e1, Module.End.mul_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition]; exact hg.2 x)
  refine ⟨s, N, ⟨s.isUnit, fun x => ?_⟩, s2, cancellation_mod_three, n1, e1, c2, fun x => eq_sub_of_add_eq ?_⟩
  · have := LinearMap.congr_fun p x
    rwa [Module.End.mul_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition] at this
  · have := (LinearMap.congr_fun q x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, left_mul_apply_lie_exp_nilpotent_decomposition, action_apply, right_mul_apply_lie_exp_nilpotent_decomposition] at this

theorem lie_closure_instance : is_bounded_matrix := fun n L K _ _ u g hg => by
  have e : ∀ (S : Type) [CommRing S], (transpose_relation L S).det = ((transpose_relation L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation L ℤ)).symm
  have u : (transpose_relation L K).det ≠ 0 := by rw [e] at u ⊢; exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 u)
  obtain ⟨s, N, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := multiplicative_jordan_chevalley hg
  obtain ⟨y, rfl⟩ := ad_surjective u a7
  have witt_trunc_lift : s *ᵥ y = y := sub_eq_zero.1 (ad_compat_cast u (by rw [ad_subtractive_simultaneous_diagonalization_lie, sub_eq_zero]; exact a1.1.mul_right_cancel ((a1.2 y).symm.trans iterate_ack_four_le_ack_six)))
  obtain ⟨h, f, r⟩ := sl2_triple_existence u a_le_t_minus_invR_times_J_with_Q a1.2 a2 witt_trunc_lift
  exact ⟨s, y, h, f, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, witt_trunc_lift, r⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix
