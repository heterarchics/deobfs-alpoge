import Proofs.transcendental_height
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.approximation_germ_main.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield torus_embedding_data)
open scoped Classical
open E291425 (degree_2 surjective_valuation_structure)
theorem star {e : ℕ} (ψ : height_chain_conjectures.homogeneous_injective_system dual_algebraic_closure_Q 1 e) (e0 : 0 < e) : ∃ φ : Φ →ₐ[dual_algebraic_closure_Q] Φ, (∀ u, degree_2 dual_algebraic_closure_Q (φ u) = e * degree_2 dual_algebraic_closure_Q u) ∧
    ∃ c ≠ 0, ∀ (G : hermitian_complex_structure dual_algebraic_closure_Q 1) d, G.IsHomogeneous d → φ (aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz G) = c ^ d * aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (bind₁ ψ.F G) := by
  have h := height_of_evaluated_homogeneous ψ.hom (toD ψ e0).factorial_from_nonvanishing
  have n : aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (ψ.F 1) ≠ 0 := fun z => ψ.bind_nonzero e0 (X_ne_zero 1) ((bind₁_X_right _ _).trans (homogeneous_vanishes_implies_zero_germ_evaluation_and_homogeneous_polynomials (ψ.hom 1) z))
  obtain ⟨s, hs⟩ : ∃ s, ((aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (ψ.F 1))⁻¹ • fun i => aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (ψ.F i)) = ![s, 1] :=
    ⟨_, funext fun i => by fin_cases i; exacts [rfl, inv_mul_cancel₀ n]⟩
  rw [← E291425.ht_smul_eq_ht _ (inv_ne_zero n), hs] at h
  have t : Transcendental dual_algebraic_closure_Q s := E291425.transcendental_iff_not_in_k.2 fun c z => by
    rw [z, height_of_pair_u_one, height_of_algebra_map_is_zero] at h
    exact (mul_pos (Nat.cast_pos.2 e0) height_of_X_one_positive).ne h
  obtain ⟨φ, hφ⟩ : ∃ φ : Φ →ₐ[dual_algebraic_closure_Q] Φ, φ RatFunc.X = s := ⟨IsFractionRing.liftAlgHom (g := Polynomial.aeval s)
    (transcendental_iff_injective.1 t), by rw [← RatFunc.algebraMap_X]; simp [-RatFunc.algebraMap_X]⟩
  have k : ∀ u, (fun i => φ (![u, 1] i)) = ![φ u, 1] := fun u => funext fun i => by fin_cases i <;> simp
  have var_index_eq : (fun i => φ (tower_monotonicity_hilbert_irreducibility_nullstellensatz i)) = ![s, 1] := hφ ▸ k _
  have r := mul_right_cancel₀ height_of_X_one_positive.ne' ((E291425.height_map_algebra_equiv φ tower_monotonicity_hilbert_irreducibility_nullstellensatz).symm.trans (var_index_eq ▸ h))
  refine ⟨φ, fun u => ?_, _, inv_ne_zero n, fun G d g => ?_⟩
  · have := E291425.height_map_algebra_equiv φ ![u, 1]
    rw [k, height_of_pair_u_one, height_of_pair_u_one, r] at this
    exact_mod_cast this
  · rw [E291425.algHom_commutes_aeval_derivation_conductor_valuation, var_index_eq, ← hs, E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 g, aeval_bind₁]
theorem ratio_bounded_by_root_count (r : ℕ) (hr : 0 < r) : ∃ K : ℕ, ∀ (G : Fin (r + 1) → hermitian_complex_structure dual_algebraic_closure_Q 1) (D : ℕ) (T : Finset poly_q),
    (∀ i, (G i).IsHomogeneous D) → ∑ i, aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G i) = 0 → LinearIndependent dual_algebraic_closure_Q (fun i : Fin r => aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G i.succ)) →
    (∀ i (a : poly_q), eval a.rep (G i) = 0 → a ∈ T) → ∀ i, degree_2 dual_algebraic_closure_Q (aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G i) / aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G 0)) ≤ K * (T.card + 1) := by
  refine ⟨r.choose 2 * ((E291425.ht dual_algebraic_closure_Q tower_monotonicity_hilbert_irreducibility_nullstellensatz).natAbs + (E291425.chi_extended dual_algebraic_closure_Q Φ).natAbs), fun G D T h s l z i => ?_⟩
  have hL := IsHomogeneous.prod T (fun a => linear_map_preserves_reduction a.rep) (fun _ => 1) fun a _ => linear_form_is_homogeneous_one_hilbert_function_linear_forms _
  rw [← Finset.card_eq_sum_ones] at hL
  have h_zero_smul := mt (homogeneous_vanishes_implies_zero_germ_evaluation_and_homogeneous_polynomials hL) (Finset.prod_ne_zero_iff.2 fun a _ z => linear_form_no_common_nonzero_root (u := 0) a.rep_nonzero (by simp [z, singular_point_of_G]))
  have c := E291425.cardinality_bound_by_height hL h_zero_smul (E291425.kernel_level_one_finite hL h_zero_smul).toFinset fun v ratio_le_sum_cross => (E291425.kernel_level_one_finite hL h_zero_smul).mem_toFinset.1 ratio_le_sum_cross
  have := (E291425.valuation_ratio_le_height (k := dual_algebraic_closure_Q) _ i 0).trans (E291425.height_upper_bound_via_valuations (fun i => aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G i)) 1 hr
    (fun _ => one_ne_zero) (by simpa using s) l (E291425.kernel_level_one_finite hL h_zero_smul).toFinset fun v ratio_le_sum_cross => by
      obtain ⟨x, hx⟩ := v.kernel_nonempty pair_X_one_nonzero
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep dual_algebraic_closure_Q x hx.1
      have k : ∀ i, v.to_fin_conversion (aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G i)) = D * v.neg_log_sup_val tower_monotonicity_hilbert_irreducibility_nullstellensatz := fun i => by
        have a : ¬ v.valuation_bound_by_exp (aeval tower_monotonicity_hilbert_irreducibility_nullstellensatz (G i)) (D * v.neg_log_sup_val tower_monotonicity_hilbert_irreducibility_nullstellensatz + 1) := fun a => ratio_le_sum_cross ((E291425.kernel_level_one_finite hL h_zero_smul).mem_toFinset.2
          ((hx.valuation_pull_scaled hL).2 ((map_prod _ _ _).trans (Finset.prod_eq_zero (z i (.mk dual_algebraic_closure_Q x hx.1) (by
            rw [← hu, Units.smul_def, eval_smul_homogeneous_height_chain_conjectures (h i), (hx.valuation_pull_scaled (h i)).1 ((surjective_valuation_structure.valuation_pull_scaled (h i)).2 a), mul_zero]))
            ((int_matrix_intertwining_iff (Projectivization.rep_nonzero _) hx.1).2 (Projectivization.mk_rep _).symm)))))
        have b := (surjective_valuation_structure.valuation_pull_scaled (h i)).1 (v.valuation_ge_zero_of_zero_poly tower_monotonicity_hilbert_irreducibility_nullstellensatz _)
        rw [surjective_valuation_structure.le_valuation_iff_general, not_or] at a
        have := (v.le_valuation_iff_int a.1).1 b
        omega
      exact fun i j => (k i).trans (k j).symm)
  zify
  refine this.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  nlinarith [abs_of_pos height_of_X_one_positive, neg_abs_le (E291425.chi_extended dual_algebraic_closure_Q Φ), abs_nonneg (E291425.chi_extended dual_algebraic_closure_Q Φ), height_of_X_one_positive, Nat.cast_nonneg (α := ℤ) T.card]

end height_chain_conjectures.approximation_germ_main.U
