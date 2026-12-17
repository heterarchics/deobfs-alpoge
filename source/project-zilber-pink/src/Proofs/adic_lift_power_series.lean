import Proofs.lattice_frame_cone
import Proofs.teichmuller_power_series_lift
import Proofs.padic_lift_structure
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition PowerSeries

namespace domain_conditions
variable {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A : Type} [CommRing A] {Z : vec_2 n A}
theorem ex_neg_mul_ex_eq_one (G : hypothesis_structure_nonzero_weights H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.ad_negation_simultaneous_diagonalization_lie, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.iterate_R_ge_two • (ad H.L A Z * ad H.L A Z)
theorem ex_in (G : hypothesis_structure_nonzero_weights H μ A) (t : ad H.L A Z ^ 3 = 0) (z : vector_weight_support H Λ Z) : weight_condition_and_lattice_diff H Λ (ex H Z) := by
  have s : multiplicative_submultiplicative H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (ex_neg_mul_ex_eq_one G t)), fun x => ?_⟩,
    ((diagonal_matrix_weight_support (H := H) (S := Λ) Λ.zero_mem _).add s).add (multiplicative_submultiplicative.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.ad_antisymmetry_lie_algebra_adjoint_properties, zero_mulVec, L.ad_zero_simultaneous_diagonalization_lie] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.ad_additive_adjoint_structure_constants, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_antisymmetry_lie_algebra_adjoint_properties]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := regular_scalar_cancellation G.scaled_matrix_entry_expansion.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.iterate_R_ge_two • (a * (b * a) - b * (a * a))
end domain_conditions

theorem domain_conditions.ext_map_ring_hom_commutes {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] (G : hypothesis_structure_nonzero_weights H μ A) (τ : A →+* B) (Z : vec_2 n A) :
    (ex H Z).map τ = ex H (τ ∘ Z) := by
  have i : τ (Ring.inverse 2) = Ring.inverse 2 := left_inv_eq_right_inv (a := 2)
    (by rw [← map_ofNat τ 2, ← map_mul, G.iterate_R_ge_two, map_one]) ((mul_comm _ _).trans (G.map τ).iterate_R_ge_two)
  rw [ex, ex, map_ad_map, ← i]
  ext
  simp [sq, mul_apply, one_apply, apply_ite τ]

theorem domain_conditions.mk_derivative_from_leibniz {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B) (p : ℕ) :
    ∃ d : jacobian_criterion_structure B, (d : B → B) = δ ∧ d p = 0 := ⟨δ.restrictScalars ℤ, rfl, δ.map_natCast p⟩

theorem domain_conditions.p_adic_lift_with_torsion_free_base (s : approx_condition_A) {p m : ℕ} {A R : Type} [CommRing A] [IsAddTorsionFree A] [CommRing R] (hp : p.Prime) (two_pow_le_ack_three : 3 < p) (pd : p_adic_complete_regular p A)
    (g : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → hypothesis_structure_nonzero_weights s.H s.μ A) (a : matrix_inverse_data s.s.N m R) (x : R →+* A)
    (Z : vec_2 s.s.N A) (ok : a.base_change_data p s.H s.μ ⊤) (t : ad s.H.L _ Z ^ 3 = 0) : ∃ ψ : R →+* A⟦X⟧, constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = C (x c)) ∧ sub_equiv_inductive s a.t a.A ψ ((p : A) • Z) ∧ ∀ ev : A⟦X⟧ →ₐ[A] A,
      ∃ Y, weight_decomposition_data s.H a (Ideal.span {(p : A)}) x (ev.toRingHom.comp ψ) Y ∧ strict_weight_vanishing s.H s.μ (Y * ex s.H ((ev X * p) • Z)) := by
  have pd' : p_adic_complete_regular p (PowerSeries A) := p_adic_quotient_completion.pad_prefix pd
  have P := weight_decomposition_data.prime_span_self_condition hp (by omega) pd
  have P' := weight_decomposition_data.prime_span_self_condition hp (by omega) pd'
  have G := g _ _ pd.2 (Ideal.mem_span_singleton_self _)
  have G' := g _ _ pd'.2 (Ideal.mem_span_singleton_self _)
  have := pd'.2
  have o := weight_decomposition_data.lift_condition_for_members ok
  obtain ⟨ε, hε⟩ := ok.global_lift_condition
  have t' : ∀ u : PowerSeries A, ad s.H.L _ (u • (C ∘ Z)) ^ 3 = 0 := fun u => by
    rw [L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, map_ad_map, ← RingHom.mapMatrix_apply, ← map_pow, t, map_zero, smul_zero]
  have n0_times_c0_cubed_bound := domain_conditions.ex_neg_mul_ex_eq_one G' (t' ((p : A⟦X⟧) * X))
  rw [← neg_smul] at n0_times_c0_cubed_bound
  obtain ⟨Z', ⟨integer_matrix_one, total_scale⟩, -⟩ := G'.unique_Z_mod_pi_exists P'.2.1 (IsAdicComplete.le_jacobson_bot _ P'.2.2.2.2.1) (domain_conditions.ex_in (Λ := ⊤) G' (t' (-((p : A⟦X⟧) * X))) fun _ _ => trivial)
    (weight_decomposition_data.low fun i j => by
      rw [ex, add_assoc, add_sub_cancel_left, L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, ← mul_neg, sq]
      exact dvd_add ((dvd_mul_right _ _).mul_right _) ((((dvd_mul_right _ _).mul_right _).mul_right _).mul_left _))
  obtain ⟨ψ, ⟨product_height, Y, one_le_y_x, y2⟩, -⟩ := o.action_identity_compat hp P' G' ε hε (C.comp x) Z' integer_matrix_one
  have h_zero_set_cover : strict_weight_vanishing s.H s.μ (Y * ex s.H (((p : A⟦X⟧) * X) • (C ∘ Z))) := cancel_2 total_scale (by
    rw [det_mul]
    exact ((isUnit_det_of_right_inverse n0_times_c0_cubed_bound).mul (isUnit_det_of_left_inverse (G'.ex_negation_inverse (Λ := ⊤)
      (vector_weight_support.smul (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : algebraic_group_decomposition.lie_algebra_basis_structure _)}) integer_matrix_one _)))).isRegular) (by
      rwa [mul_assoc, ← mul_assoc (ex _ _), mul_eq_one_comm.1 n0_times_c0_cubed_bound, one_mul])
  have quarter_min : ∀ f : PowerSeries A →+* A, (∀ u, f (C u) = u) → weight_decomposition_data s.H a (Ideal.span {(p : A)}) x (f.comp ψ) (Y.map f) ∧
      strict_weight_vanishing s.H s.μ (Y.map f * ex s.H ((f X * p) • Z)) := fun f h => by
    have b := weight_decomposition_data.lift_ideal_map f (weight_decomposition_data.span_t_le_R_one f) one_le_y_x
    have d := quotient_ker_map_first h_zero_set_cover f
    rw [show f.comp (C.comp x) = x from RingHom.ext fun r => h _] at b
    rw [Matrix.map_mul, domain_conditions.ext_map_ring_hom_commutes G', show f ∘ _ = (f X * p) • Z from funext fun i => by simp [h, mul_comm]] at d
    exact ⟨b, d⟩
  have m0 : cell_lifting_data (Ideal.span {(p : A)}) x x := fun _ => by rw [sub_self]; exact zero_mem _
  obtain ⟨Y₀, t0, u0⟩ := o.unique_transition_matrix hp P m0
  obtain rfl : Y₀ = 1 := (o.implies_conditions hp P m0 t0).1.1.1.mul_left_cancel ((u0 _ (o.transition_matrix_transitivity hp P m0 t0 m0 t0)).trans (mul_one _).symm)
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := quarter_min constantCoeff constantCoeff_C
  rw [constantCoeff_X, zero_mul, zero_smul] at k_leq_R_bound
  have e0 : constantCoeff.comp ψ = x := (o.action_identity_compat hp P G ε hε x 0 fun _ h => (h rfl).elim).unique ⟨bound_iterated.1, _, bound_iterated, by rwa [smul_zero]⟩
    ⟨m0, 1, t0, by rw [smul_zero, one_mul, show ex s.H 0 = 1 by simp [ex, L.ad_zero_simultaneous_diagonalization_lie]]; exact iff_nonneg.2 (diagonal_matrix_weight_support (zero_mem _) _)⟩
  rw [e0] at bound_iterated
  obtain ⟨d, hd, d0⟩ := domain_conditions.mk_derivative_from_leibniz (derivative (R := A)) p
  refine ⟨ψ, e0, fun c h => derivative.ext (by
      rw [derivative_C, ← hd, o.error_bound_for_injective_evaluation (x := ψ) (Ideal.mem_span_singleton_self _) d c]; simp [h])
    (DFunLike.congr_fun e0 c), ⟨Y, u0 _ bound_iterated, ?_, ?_⟩, fun ev => ⟨_, quarter_min ev ev.commutes⟩⟩
  · convert h_zero_set_cover using 3
    funext i
    simp [mul_left_comm, mul_assoc]
  · have := o.derivation_transition_matrix hp P' product_height one_le_y_x (d := d) d0 (weight_decomposition_data.derivation_preserves_span_powers d)
    rw [derivation_compatibility_condition_p_adic_valuation_galois_2, hd, Finset.sum_eq_zero fun j _ => by rw [RingHom.comp_apply, derivative_C, zero_smul], L.ad_zero_simultaneous_diagonalization_lie, mul_zero,
      add_zero] at this
    exact this

theorem trivial_implication_from_global_hypotheses_field_extension_approximation (leaf_2 : loc_global_hypotheses) : p_adic_power_series_lift_with_evaluation := fun s => by
  obtain ⟨c, c0, g⟩ := lift_preserves_property_probabilistic_independence_bounds s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨two_pow_le_ack_three, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact domain_conditions.p_adic_lift_with_torsion_free_base e.toapprox_condition_A e.v.hp.1 two_pow_le_ack_three (leaf_2.2 p e).2.2.1 g
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
