import Proofs.lie_algebra_det_bounds
import Proofs.integral_separable_bound
import Proofs.spectral_valuation_idempotents
import Proofs.separable_minpoly_bounds
import Proofs.adic_matrix_norm_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.lie_adjugation_intertwining.R almost_complex_lattice_automorphic.weight_decomposition_proximity Polynomial
open Algebra (adjoin)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open lie_adjugation_intertwining.matrix_eigenspace_communication (polynomial_growth_bound_matrix_dominated_growth)
theorem exists_bounded_coefficient_property_2 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (complex_analytic_bound : centralizer_and_idempotent_decomposition) (D : data_bundle_almost_complex_lattice_automorphic) (hn : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (hk : (transpose_relation D.L ℤ).det.natAbs ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_denominator_implies_witness D c := by
  classical
  obtain ⟨-, E, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := complex_analytic_bound D
  have hc : ∀ T, (transpose_relation D.L ℤ).det.natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ ((transpose_relation D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n)) := fun T => by
    rw [pow_add, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _))
  refine ⟨(transpose_relation D.L ℤ).det.natAbs + (D.n + 2 * D.n * D.n), by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := cross_rel hx h k u
  obtain ⟨f, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := gcd_in_span_bound f1 f2 bracket_mul_vec_commute_phi bracket_c_a_zero
  refine ⟨(separable_minpoly_integral_bound dg).1, (transpose_relation D.L ℤ).det.natAbs * (N ^ D.n * d), mul_pos (fast_growing_bounds_algebraic.gl_scaling_invariance.det_natAbs_positive D)
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine sum_bounded_by _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, map_ofReal_formula η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [commuting_matrices_apply_commutatively (show Commute (map_ofReal_formula η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (map_ofReal_formula η))
            (LinearMap.mulRight ℂ (map_ofReal_formula η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg map_ofReal_formula (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (g_inverse_lipschitz.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((eventually_property_c_at_top _ r').2 ε r k).symm ▸ zero_mem _) (g_inverse_lipschitz.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := normalizer_element_has_weight ((N' : ℂ) • map_ofReal_formula η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine homogenize_with_none (fun i j => ?_) (valuation_smul_power_bound (dg.of_exists_and_bound (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 bracket_mul_vec_commute_phi (by
    rw [← map_commutes_with_scalar_mult_spectral_bounds_and_nilpotency]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ l_fixes_vector_c).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · exact le_of_gen_le (fast_growing_bounds_algebraic.gl_scaling_invariance.det_natAbs_is_algebraic_integer ((e1 ε).1 r) i j)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • map_ofReal_formula η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [frobenius_lift_framework.map_int_to_rat, map_apply, Matrix.smul_apply, smul_eq_mul, map_ofReal_formula] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := gamma_in_level3_implies (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this
end almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.lie_adjugation_intertwining.R almost_complex_lattice_automorphic.weight_decomposition_proximity
open Algebra (adjoin commute_of_mem_adjoin_self)
open lie_adjugation_intertwining (is_symplectic_form closure_transfer_across_spans)
theorem ramsey_exists_extension {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (field_descent_valuation_3 : F.field_descent_valuation) (D : data_bundle_almost_complex_lattice_automorphic) (hn : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (hk : (transpose_relation D.L ℤ).det.natAbs ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.valuation_bound_from_resultant_hom D c := by
  refine ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (transpose_relation D.L ℤ).det.natAbs, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => M_nonsingular (R := ℚ) D.mem ((Int.cast_det (transpose_relation D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P sc_inv_lam_pow_c over_morphism_component_properties t_is_divisible_by_p id p => ?_⟩
  obtain ⟨integer_matrix_one, total_scale⟩ := main_result_from_hypothesis_spectral_bounds_and_nilpotency field_descent_valuation_3 D U y a sc_inv_lam_pow_c over_morphism_component_properties t_is_divisible_by_p
  have σ := separable_poly_implies_diagonalizable sc_inv_lam_pow_c.1 ((field_descent_valuation_3 D _ y).2 sc_inv_lam_pow_c).2.1.ge
  obtain ⟨e, perm_cond_apply : good_pair_structure_good_pair_approximation D.L e _⟩ := proj (M := cons_bit (closure_transfer_across_spans D U)) fun w => σ.bilinear_form_nondegenerate_on_S
  obtain ⟨T, t1, t2⟩ := ad_kernel_isotropic_subspace D.mem (separable_minpoly_implies_diagonalizable t_is_divisible_by_p.2.1)
  obtain ⟨R⟩ := nonempty_invariant_subspace_claim _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := scaled_e_is R σ perm_cond_apply (fun b h => sup_le_sup inf_le_left joint_ker_compatible_with_derivation.le (total_scale b fun s m => h s ⟨m.1, t2 (mem_ad_stabilizer_iff.2 fun t q =>
    Set.mem_of_eq_of_mem (integer_matrix_one t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (t_is_divisible_by_p.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, fixed_subfield_def D.L (rational_to_complex_matrix_embedding _ a) (rational_to_complex_matrix_embedding _ b) = (a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [rational_to_complex_matrix_embedding, transpose_relation, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.bilinear_form_nondegenerate_on_S (sub_mem (Submodule.smul_mem _ (N : ℂ) (perm_cond_apply.le (rational_to_complex_matrix_embedding _ (cast_vec_int_to_rat (Pi.single j 1))))) (set_Q_membership p1))
      ((span_le_iff (S := LinearMap.ker (kappa_abs_sum D.L _))).2 fun x m => show fixed_subfield_def D.L _ _ = 0 by
        rw [← perm_cond_apply.lift_zero_mem.1 (set_Q_membership p1), ← mulVec_smul, ← mulVec_sub, perm_cond_apply.2.1, perm_cond_apply.lift_zero_mem.1 (set_Q_membership m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [rational_to_complex_matrix_embedding, cast_vec_int_to_rat, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))
end almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.separable_minpoly_eigenbounds
open Matrix Polynomial almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded)
theorem exists_bounded_coefficient_property_3 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (D : data_bundle_almost_complex_lattice_automorphic) (sz : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D normalized_valuation_ratio_diophantine_approximation_and_valuation) (R : ∃ C ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.bounded_coefficient_bound_C D C) : ∃ c ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.kernel_structure_existence_witness D c := by
  obtain ⟨C, _, R⟩ := R
  obtain ⟨_, hK⟩ := sz
  obtain ⟨K, _, hK⟩ : ∃ K ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ i j k, (D.L.c i j k).natAbs ≤ K := ⟨_, le_rfl, hK⟩
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize one_point_weighted_sum_probabilistic_independence_bounds : 2 * (D.n ^ 7 * K * C + 1) = Z
  refine ⟨(Z + 4 * m) * m, by subst hm one_point_weighted_sum_probabilistic_independence_bounds; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun 𝔱 x δ N o ce h bounded_of_succ fx => ?_⟩
  obtain ⟨d₁, b₁, indicator_vec⟩ := den o h bounded_of_succ fx
  obtain ⟨γ, hγ, r⟩ := R x o.1
  have property_N := ((field_property_instance D 3).1 γ).1 hγ |>.1
  have fiber_norm_scaling := (bounded_lattice_approximation.transpose_2 field_property_instance f_property property_N (strong_implies_weak_condition o)).1
  obtain ⟨v, pj, bv⟩ := r _ _ fiber_norm_scaling (bounded_lattice_approximation.map_preserves_dependence property_N indicator_vec)
  have ad_orthogonality : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => mem_iff_ad_zero.1 (ce.ge q) a p
  have gi : ∀ y, int_vec_to_rat γ⁻¹ *ᵥ int_vec_to_rat γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (gl_int_to_matrix_R_inv γ).2).trans (one_mulVec y)
  have tm : ∀ w, cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [bounded_lattice_approximation.embedding_mul_vec, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : vec_2 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s excluded_index ih =>
      obtain ⟨w, place_log_bound, alpha_mul_w_zero⟩ := ih
      obtain ⟨k, make_tuple, ack_monotone_add⟩ := algebraic_fixed_point (sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, ad_orthogonality _ (tm w) _ (tm (Pi.single j 1)), ad_zero_simultaneous_diagonalization_lie])) (at_5 o ce (tm w))
        (at_5 o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem excluded_index, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (place_log_bound i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast make_tuple) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • cast_vec_int_to_rat (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [cast_vec_int_to_rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨ack_monotone_add, fun i p => Algebra.adjoin_singleton_le ?_ (alpha_mul_w_zero i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ ack_monotone_add (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, place_log_bound, alpha_mul_w_zero⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga alpha_mul_w_zero
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat a)} := fun b p => gi b ▸ transfer_structure_congruence.bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 pj fiber_norm_scaling
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat a)}).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ ∘ₗ (int_vec_to_rat γ⁻¹).mulVecLin))
    (fun j => by have := alpha_mul_w_zero j (Finset.mem_univ j); rwa [bounded_lattice_approximation.embedding_mul_vec] at this) ⟨b, p, rfl⟩
  have zc : matrix_algebra_map_int_to_rat (ad D.L ℤ a) = ad D.L ℚ (cast_vec_int_to_rat a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, cast_vec_int_to_rat, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := integral_element_height_bound_separable_minpoly_eigenbounds (R := D.n ^ 7 * K * (C * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map matrix_algebra_map_int_to_rat) (at_5 o ce ta) fun z u ne e => by
    rw [show map_ofReal_formula (ad D.L ℚ (cast_vec_int_to_rat a)) = ad D.L ℂ fun i => a i by ext i j; simp [map_ofReal_formula, ad, cast_vec_int_to_rat, Matrix.sum_apply]] at e
    have e' : gl_int_to_matrix_R ℂ γ *ᵥ _ = gl_int_to_matrix_R ℂ γ *ᵥ _ := congrArg (gl_int_to_matrix_R ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, ad_int_equivariance property_N, ← mulVec_mulVec, mulVec_smul, show gl_int_to_matrix_R ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (eigenvalue_norm_le_one (Y := D.n * (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using place_log_bound k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK k i j
    · rw [← one_mulVec u, ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.factorization_exponent_stability_result 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.p_adic_norm_bound (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (le_refl C))
    have a_le_t_minus_invR_times_J_with_Q := Nat.pow_pos (n := 2) indicator_vec.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← one_point_weighted_sum_probabilistic_independence_bounds]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨ad_orthogonality _ ta b, fun z => ce.le (mem_iff_ad_zero.2 fun y p => ?_)⟩, al b⟩, ⟨F.monomial_to_poly, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (cast_vec_int_to_rat a)) q = ad D.L ℚ y := e
    have a1 := ev ((ad_orthogonality _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (ad_self_zero y))
    · rw [a2, h0, zero_smul]
    · rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply matrix_algebra_map_int_to_rat _ _).symm.trans (Eq.trans ?_ (map_zero matrix_algebra_map_int_to_rat).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.scaling_factor_existence z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end almost_complex_lattice_automorphic.valuation_integrality_spectral.separable_minpoly_eigenbounds
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix
open Polynomial lie_adjugation_intertwining.matrix_eigenspace_communication almost_complex_lattice_automorphic.L
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
theorem exists_bounded_coefficient_property {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (D : data_bundle_almost_complex_lattice_automorphic) (hn : D.n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (h_existence_2 : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.apply_to_n (1 + D.n + D.n) c) : ∃ c ≤ fast_growing_bounds_algebraic.A 12 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.gl_scaling_invariance.implication_via_hypothesis_D D c := by
  obtain ⟨c, _, h_existence_2⟩ := h_existence_2
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, e2_intertwining⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, by subst e2_intertwining he1; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun 𝔱 x B a f d normalized_cross_term hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set matrix_def_3 := ad D.L ℤ a
  set local_chart_independence_structure := matrix_def_3.map ι
  have q_bracket_bound : ad D.L ℚ (cast_vec_int_to_rat a) = map_int_to_rat matrix_def_3 := (galois_descent_framework.galois_eigenvalue_adjoint_action.map_ad_map (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (cast_vec_int_to_rat a)).map (Rat.cast : ℚ → ℂ) = local_chart_independence_structure := q_bracket_bound ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := normalized_cross_term.1
  have H : transfer_structure_congruence.spectral_sl2_analytic D x (cast_vec_int_to_rat a) := by
    show ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0) ?_ ?_ ?_ ?_ normalized_cross_term.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_commutes_with_coe, coe_matrix_vecMul_commute, show ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [int_to_rat_coe]
    · rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
    · intro y z _ _ hy hz; rw [ad_additive_adjoint_structure_constants, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, hy, smul_zero]
  have exponential_map_on_endomorphisms := @ex D x hx (cast_vec_int_to_rat a) H local_chart_independence_structure hA
  have ex' : ∀ good_point_struct M2 : sq_matrix D.n ℂ, (∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ∀ v, local_chart_independence_structure *ᵥ v = μ • v → good_point_struct *ᵥ v = M2 *ᵥ v) → good_point_struct = M2 :=
    fun good_point_struct M2 hh => exponential_map_on_endomorphisms fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, cancellation_mod_three⟩ := closure_transfer_across_spans matrix_def_3
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → local_chart_independence_structure *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := aeval_eigenvector_eigenvalue_parametric_polynomial_construction_3 e (f.map ι)
    rw [← map_weight_support_and_adic_conditions_3, hT.to_mvpolynomial.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.to_mvpolynomial.2.2.2.2 μ (mem_rootSet.2 ⟨hT.to_mvpolynomial.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_exists_bound : ∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := h_existence_2 (multiplicative_submultiplicative local_chart_independence_structure) B s1 s2 fun μ hμ => ⟨(cancellation_mod_three μ hμ).1, h_exists_bound μ hμ, (cancellation_mod_three μ hμ).2⟩
  obtain ⟨h_divides_2, hPc, hqs, hm0, hz₀, zero_character_bounded_denominator, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [bivariate_polynomial_eval_subtraction_complex, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_delta_bound_3, m_le_m_sq, h_extra_26, num_den_bound⟩ := adic_integer_matrix_cofactor_bound matrix_def_3 (multiplicative_submultiplicative local_chart_independence_structure) s1 ex' _ hy0
  obtain ⟨C1, h_c1_eq⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_c1_eq ▸ eval_integer_poly_bound hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_c1_eq ▸ eval_integer_poly_bound (hPc k).1 (hPc k).2 hz₀
  have h_directed : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_divides_2) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨shift_le_out, h_bound_89⟩ : ∃ shift_le_out : ℕ, shift_le_out = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have c1_positive : 0 < C1 := by rw [h_c1_eq]; positivity
  have h_shift_pos : 0 < shift_le_out := by rw [h_bound_89]; positivity
  have rho_pow_pos : ρ.natAbs ≤ shift_le_out ^ D.n := by
    have t := num_den_bound shift_le_out (by exact_mod_cast h_shift_pos) fun μ hμ => (polynomial_eval_bound_valuation_integrality_spectral h_directed hyc (h_exists_bound μ hμ)).trans_eq (by rw [h_bound_89]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (shift_le_out : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero zero_character_bounded_denominator hqz) h_delta_bound_3), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have k_leq_R_bound : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have spectrum_map_comp_3 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_c1_eq, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (nat_pow_lower_bound_valuation_integrality_spectral _ _) le_rfl) (Nat.pow_le_pow_left (nat_pow_lower_bound_valuation_integrality_spectral _ _) _)
    have h_l1_norm_height : shift_le_out ≤ (B + 2) ^ e2 := by
      calc shift_le_out = (c + 1) * (2 * C1) * (B + 1) ^ c := h_bound_89
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (nat_pow_lower_bound_valuation_integrality_spectral _ _) (Nat.mul_le_mul (by rw [pow_one]; exact k_leq_R_bound) spectrum_map_comp_3)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [e2_intertwining, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans spectrum_map_comp_3)) (rho_pow_pos.trans (Nat.pow_le_pow_left h_l1_norm_height _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN log_abs_ideal_bound
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_eval_ne_zero_13 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have eval_zmod_ne_zero : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have h_lift_growth_bound : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have l_not_dvd_n : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 log_abs_ideal_bound)
    have fN : (N : ZMod l) ≠ 0 := fun h => l_not_dvd_n ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have phi_eval_ne_zero : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ eval_zmod_ne_zero
    have h_eval_ne_zero : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => phi_eval_ne_zero (by rw [h, map_zero])
    obtain ⟨ceil_t_pow, degree_le_x⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have q_le_u : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * ceil_t_pow) := by linear_combination degree_le_x
    have hu0 : (1 + N * w * ceil_t_pow : ℤ) ≠ 0 := fun h => h_eval_ne_zero (by rw [q_le_u, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [aeval_eq_eval_int_to_rat_valuation_integrality_spectral]; exact Int.cast_ne_zero.2 h_eval_ne_zero
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have kappa_injective : aeval (0 : ℂ) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(aeval_composition_eval_inverse P q _ 0).1, u.zero (.inl rfl), ← (aeval_composition_eval_inverse P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := lift_map_ring_equiv_compat hx H hA kappa_injective fun μ m ν m' linear_le_tower => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' linear_le_tower)
      rw [eval_mul, eval_mul, ← (aeval_composition_eval_inverse P q _ 0).2] at this
      rw [(aeval_composition_eval_inverse P q _ _).1, (aeval_composition_eval_inverse P q _ _).1, (aeval_composition_eval_inverse P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have left_kernel_of_one_minus_eps : ∀ (A' : sq_matrix D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, local_chart_independence_structure *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ multiplicative_submultiplicative local_chart_independence_structure, -μ ∈ multiplicative_submultiplicative local_chart_independence_structure → sg μ ∈ multiplicative_submultiplicative local_chart_independence_structure) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_finrank_sum_eq finrank_dual_sum i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (exponential_map_on_endomorphisms (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : sq_matrix D.n ℤ)).map ι) fun μ m m' v k => (coeff_matrix_eigenvector_relation P 0 (h_finrank_sum_eq μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.cons_vector _ (finrank_dual_sum μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have h_main_conjunction := left_kernel_of_one_minus_eps matrix_def_3 id (fun μ v k => k) fun μ m _ => m
    have G2 := left_kernel_of_one_minus_eps (-matrix_def_3) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, one_le_h⟩ := matrix_eval_inverse_decomposition _ _ h_main_conjunction N w q _ q_le_u hu0 zero_character_bounded_denominator
    obtain ⟨H2, h_coeff_vanishes_3⟩ := matrix_eval_inverse_decomposition _ _ G2 N w q _ q_le_u hu0 zero_character_bounded_denominator
    have hs : s = ((1 + N * w * ceil_t_pow : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • map_int_to_rat H1) := by
      rw [← one_le_h, ← aeval_eq_eval_int_to_rat_valuation_integrality_spectral, ← eval_polynomial_at_pair, ← q_bracket_bound]
    have hs' : aeval (-ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * ceil_t_pow : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • map_int_to_rat H2) := by
      rw [← h_coeff_vanishes_3, ← aeval_eq_eval_int_to_rat_valuation_integrality_spectral, ← eval_polynomial_at_pair, q_bracket_bound, map_int_to_rat, map_int_to_rat, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (matrix_def_3.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (cast_vec_int_to_rat a)) _ = _
      rw [q_bracket_bound]; exact eval_polynomial_at_pair P q _ matrix_def_3
    generalize hu : (1 + N * w * ceil_t_pow : ℤ) = u at hs hs' q_le_u hu0
    obtain ⟨ε, epsilon_minus_one_mem, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_eventually_nhds : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, epsilon_minus_one_mem, Int.cast_mul]
    have relation_B_unique : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (cast_vec_int_to_rat a)) (approx_of_leq_R P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - ceil_t_pow • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => phi_eval_ne_zero ?_)
        rw [q_le_u, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) ceil_t_pow)
          rwa [show u - ↑N * w * ceil_t_pow = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_eventually_nhds]
      have hu' : (u : ℚ) = 1 + N * w * ceil_t_pow := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro a2_2 _
      set edge_valuation_dichotomy := aeval matrix_def_3 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set is_admissible_algebraic_number := aeval matrix_def_3 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set strong_transcendental_witness : sq_matrix D.n ℚ := 1 - (ρ : ℚ)⁻¹ • map_int_to_rat (V * edge_valuation_dichotomy)
      have quotient_lift_alg : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_delta_bound_3
      have shift_operator_mul : ∀ A X : sq_matrix D.n ℤ, map_int_to_rat A * map_int_to_rat X = map_int_to_rat (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_sigma_3 : map_int_to_rat matrix_def_3 * strong_transcendental_witness = 0 := by
        have e : strong_transcendental_witness = (ρ : ℚ)⁻¹ • map_int_to_rat (ρ • 1 - V * edge_valuation_dichotomy) := Matrix.ext fun i j => by
          simp only [strong_transcendental_witness, map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, shift_operator_mul, h_extra_26]
        ext i j; simp [map_int_to_rat]
      have hcol : ∀ j, ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ (fun k => strong_transcendental_witness k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_sigma_3 i) j
        rw [q_bracket_bound]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * strong_transcendental_witness = strong_transcendental_witness := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.theta_linear_map strong_transcendental_witness : sq_matrix D.n ℚ_[l]) *ᵥ a2_2 ∈ global_lift_condition l 𝔱 := by
        have e : (E.theta_linear_map strong_transcendental_witness : sq_matrix D.n ℚ_[l]) *ᵥ a2_2 = ∑ j, a2_2 j • lie_adjugation_intertwining.option_elim_nat (fun k => strong_transcendental_witness k j) := funext fun i => by
          simp [mulVec, dotProduct, E.theta_linear_map, lie_adjugation_intertwining.option_elim_nat, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_radial_scaling_diff : map_int_to_rat is_admissible_algebraic_number = (aeval (matrix_def_3.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_finrank_sum_eq := map_weight_support_and_adic_conditions_3 (evalRingHom (q.eval 0 * N * w)) (matrix_def_3.map C) P
        rw [show (matrix_def_3.map C).map (evalRingHom (q.eval 0 * N * w)) = matrix_def_3 from Matrix.ext fun i j => by simp] at h_finrank_sum_eq
        ext i j
        simp only [is_admissible_algebraic_number, map_sub, aeval_C, ← h_finrank_sum_eq, Algebra.algebraMap_eq_smul_one, map_int_to_rat, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, aeval_eq_eval_int_to_rat_valuation_integrality_spectral, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_bilinear_bound_2 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = map_int_to_rat is_admissible_algebraic_number := by
        rw [h_radial_scaling_diff, hs0, aeval_eq_eval_int_to_rat_valuation_integrality_spectral, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_eval_ne_zero), one_smul]
      have hS := exp_map_scalar_diff (l := l) h_bilinear_bound_2
      rw [exp_map_one_is_one] at hS
      have h_pow_bound_3 : ((ρ : ℤ) : ℚ) • (1 - strong_transcendental_witness) = map_int_to_rat (V * edge_valuation_dichotomy) := by
        simp only [strong_transcendental_witness, sub_sub_cancel, smul_smul, mul_inv_cancel₀ quotient_lift_alg, one_smul]
      have hP := exp_map_scalar_diff (l := l) h_pow_bound_3
      rw [exp_map_one_is_one] at hP
      have hK : V * is_admissible_algebraic_number * (V * edge_valuation_dichotomy) = (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)) * (V * edge_valuation_dichotomy) := by
        calc V * is_admissible_algebraic_number * (V * edge_valuation_dichotomy) = V * edge_valuation_dichotomy * (V * edge_valuation_dichotomy) + V * (is_admissible_algebraic_number - edge_valuation_dichotomy) * (V * edge_valuation_dichotomy) := by noncomm_ring
          _ = _ := by rw [m_le_m_sq, add_mul, smul_mul, one_mul]
      have digit_weighted_surjective : is_admissible_algebraic_number.map φ = edge_valuation_dichotomy.map φ := by
        simp only [is_admissible_algebraic_number, edge_valuation_dichotomy]
        rw [map_weight_support_and_adic_conditions_3, map_weight_support_and_adic_conditions_3, bivariate_eval_subtraction_ring_hom, bivariate_eval_subtraction_ring_hom, hφt]
      have term_zufvih : φ.mapMatrix (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)) = φ ρ • (1 : sq_matrix D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ is_admissible_algebraic_number, RingHom.mapMatrix_apply φ edge_valuation_dichotomy, digit_weighted_surjective, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have differentiability_of_matrix_determinant : ¬ (l : ℤ) ∣ (ρ • 1 + V * (is_admissible_algebraic_number - edge_valuation_dichotomy)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, term_zufvih, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ h_lift_growth_bound e
      have hSP : (E.theta_linear_map s : sq_matrix D.n ℚ_[l]) * E.theta_linear_map strong_transcendental_witness = E.theta_linear_map strong_transcendental_witness :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.theta_linear_map strong_transcendental_witness *ᵥ a2_2, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact p_adic_projection_norm_inequality _ _ _ V is_admissible_algebraic_number (V * edge_valuation_dichotomy) _ ρ h_eval_ne_zero h_delta_bound_3 hS hP hK differentiability_of_matrix_determinant hSP a2_2
end almost_complex_lattice_automorphic.valuation_integrality_spectral
