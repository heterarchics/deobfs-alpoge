import Proofs.integral_valuation_bounds_2

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.lie_adjugation_intertwining.R almost_complex_lattice_automorphic.weight_decomposition_proximity Polynomial
open Algebra (adjoin)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open lie_adjugation_intertwining.matrix_eigenspace_communication (polynomial_growth_bound_matrix_dominated_growth)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x : vec_2 D.n ℝ} {η : sq_matrix D.n ℚ} {V : nat_le_mul_class D.n}

theorem map_commutes_with_scalar_mult_spectral_bounds_and_nilpotency {n : ℕ} (N : ℕ) (A : sq_matrix n ℚ) : map_ofReal_formula ((N : ℚ) • A) = (N : ℂ) • map_ofReal_formula A := Matrix.ext fun _ _ => by simp [map_ofReal_formula]
theorem cross_rel (hx : x ∈ D.X) (h : parabolic_automorphism_structure D.L η) (c : Commute (map_to_real_x η) (ad D.L ℝ x)) (u : η.det ≠ 0) : cyclic_vector_property_cartan_subalgebra_spectral (map_ofReal_formula η) ∧ ∀ N : ℕ,
    IsIntegral ℤ ((N : ℚ) • η) → ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D.n ∧ aeval ((N : ℚ) • η) f = 0 ∧
      (f.map (algebraMap ℤ ℂ)).Separable ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ N := by
  obtain ⟨d, s⟩ : cyclic_vector_property_cartan_subalgebra_spectral (map_ofReal_formula η) ∧ ∀ μ ∈ spectrum ℂ (map_ofReal_formula η), ‖μ‖ = 1 := lie_adjugation_intertwining.matrix_eigenspace_communication.map_complex_of_real_commutes η ▸ lift_map_ring_equiv_compat (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hx)) (by
    have := congrArg map_to_real_x (h.transpose_relation (mul_nonsing_inv η u.isUnit))
    rw [rat_det_mul, rat_det_mul, show map_to_real_x (transpose_relation D.L ℚ) = transpose_relation D.L ℝ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
    rw [neg_j_times_tau, mul_neg, neg_mul, mul_assoc, mul_assoc, left_mult_conjugation, ← ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq,
      ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * _)) this)
  refine ⟨d, fun N i => ((separable_minpoly_integral_bound (map_commutes_with_scalar_mult_spectral_bounds_and_nilpotency N η ▸ d.of_exists_and_bound (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _))).2 i).imp
    fun f a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun z t => ?_⟩⟩
  obtain ⟨w, w_is_grade_zero, p, χ, q⟩ := simultaneous_eigenvector_of_commuting_matrices ((Commute.refl (map_ofReal_formula η)).smul_left (N : ℂ)) (map_commutes_with_scalar_mult_spectral_bounds_and_nilpotency N η ▸ a.2.2.2.2 z t)
  rw [smul_mulVec, q, smul_smul] at p
  rw [← smul_left_injective ℂ w_is_grade_zero p, norm_mul, s χ (spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨w, w_is_grade_zero, q⟩), mul_one, Complex.norm_natCast]

theorem auxiliary_implication_spectral_bounds_and_nilpotency (complex_analytic_bound : centralizer_and_idempotent_decomposition) : bounded_denominator_for_algebraic_element := by
  classical
  intro D
  obtain ⟨-, E, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := complex_analytic_bound D
  choose y y0_in_domain_X hy using fun p : E × Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 ((eventually_property_c_at_top _ p.1.2).1 p.2.1 p.2.2)).exists_integral_multiple
  obtain ⟨c, hc⟩ := polynomial_growth_bound_matrix_dominated_growth.le (f := fun T => (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n))
    (by repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow)
  replace hc : ∀ T, (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ c := fun T => by
    exact_mod_cast hc T T (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨c, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := cross_rel hx h k u
  obtain ⟨f, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := gcd_in_span_bound f1 f2 bracket_mul_vec_commute_phi bracket_c_a_zero
  refine ⟨(separable_minpoly_integral_bound dg).1, (∏ p, y p).natAbs * (N ^ D.n * d), mul_pos (Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => y0_in_domain_X p))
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
  · obtain ⟨t, s⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨ε, r⟩, i, j)))
    rw [Matrix.smul_apply, ← Int.cast_natCast, s, Int.cast_smul_eq_zsmul, mul_comm, mul_smul]
    exact le_of_gen_le ((hy (⟨ε, r⟩, i, j)).zsmul t)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • map_ofReal_formula η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [frobenius_lift_framework.map_int_to_rat, map_apply, Matrix.smul_apply, smul_eq_mul, map_ofReal_formula] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := gamma_in_level3_implies (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this

end almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
