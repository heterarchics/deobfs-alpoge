import Proofs.symplectic_congruence_order
import Proofs.gauss_sum_transcendence_2

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.symplectic_congruence_valuation
open Matrix Complex matrix_quadratic_form_bounds.poly_q
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer

theorem minimal_valuation_divisibility_from_hypotheses (field_automorphism_transfer_instance : field_automorphism_transfer) (eval_shift_hom : all_subsets_satisfy_property) (aut : F.structural_axioms) (sys : uniform_growth_bound) : minimal_valuation_divisibility := by
  rintro g M lv c₀ τ k 𝔥 N₀ v l a₁ O z π ⟨hτ, fd, nonvanishing_persists, rk⟩ n0 a p lp lt v1 h_property_2 pi_ne_zero_3 h_step_2 max_bound_bounded_arithmetic_instances_3_2 indicator_index la
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have : NumberField k := ⟨⟩
  have p_adic_prime_nonzero := lp.pos
  have : NeZero l := ⟨p_adic_prime_nonzero.ne'⟩
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 d; omega)
  obtain ⟨S, H⟩ := gauss_sum_multiplicative_property sys p_adic_prime_nonzero hτ n0
  rw [← Nat.cast_mul] at v1
  have smul_linear_map := valuation_unit_divisor O (Dvd.intro_left M rfl) v1
  have v2 : O.valuation 2 = 1 := valuation_unit_divisor O (a := 2) ((Dvd.dvd.trans (by norm_num) d).mul_right l) v1
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π p_adic_prime_nonzero
  have t0 : t ≠ 0 := by rintro rfl; exact pi_ne_zero_3 (zero_pow p_adic_prime_nonzero.ne')
  have ta := (valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k h_property_2).of_pow p_adic_prime_nonzero
  obtain ⟨q, q0, p_adic_val⟩ := valuation_gauss_sum_transcendence.valuation_lt_one_implies_natural_lt_one O (valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k h_property_2) pi_ne_zero_3 h_step_2
  rw [map_pow] at h_step_2 max_bound_bounded_arithmetic_instances_3_2 indicator_index
  have witt_vector_iterated_verschiebung : O.valuation t < 1 := (pow_lt_one_iff_of_nonneg zero_le' p_adic_prime_nonzero.ne').1 h_step_2
  obtain ⟨σ, fx, iterated_f_final_property, ne⟩ := valuation_gauss_sum_transcendence.div_p_in_V k (valuation_gauss_sum_transcendence.unit_norm_lift aut) O q0 p_adic_val ta fun b hb e =>
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 t0)) witt_vector_iterated_verschiebung lp.one_lt).not_ge (e ▸ max_bound_bounded_arithmetic_instances_3_2 b hb (e ▸ witt_vector_iterated_verschiebung))
  have pr := primitive_root_exp_one_over_n p_adic_prime_nonzero
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by
    rw [div_pow, ← map_pow, fx _ h_property_2, div_self pi_ne_zero_3])
  have hi1 : ex (1 / l) ^ i ≠ 1 := fun e => ne ((div_eq_one_iff_eq t0).1 (hi ▸ e))
  obtain ⟨u, mk, wronskian_growth_bound, κ, hκ⟩ := field_automorphism_transfer_instance g M lv σ c₀ τ hτ τ hτ n0 (fx _ nonvanishing_persists) fun c => fx _ (rk c₀ c)
  have graph_subalgebra : 0 < 32 * l ^ 2 := by positivity
  have h_is_coprime : approx_mod_integer 32 (u 32) 1 := by
    have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
    exact mod_equiv_trans (mk.galois_equivariant_pair_implies_approx_sequence _ _ (by omega) this) (rel_dvd_of_dvd this wronskian_growth_bound)
  have cm := congruence_substitution (mk.galois_equivariant_pair_implies_approx_sequence (2 * l * l) _ graph_subalgebra ⟨16, by ring⟩) (eval_shift_hom g σ τ u 𝔥 N₀ v mk
    (.inl (mod_equiv_trans (mk.galois_equivariant_pair_implies_approx_sequence 4 32 (by norm_num) (by norm_num)) (rel_dvd_of_dvd (by norm_num) h_is_coprime))) a p _ (by positivity))
  replace h_is_coprime := mod_equiv_trans (mod_equiv_symm (mk.galois_equivariant_pair_implies_approx_sequence _ _ graph_subalgebra (Dvd.intro _ rfl))) h_is_coprime
  have witt_trunc_lift : automorphic_data_structure_automorphic_equivariance_bounds (32 * l ^ 2) (u (32 * l ^ 2)) := by
    obtain ⟨m, h1, h2⟩ := mk.mul _ graph_subalgebra
    have p1 := primitive_root_exp_one_over_n graph_subalgebra
    rw [root_of_unity_fixed_by_ring_aut iterated_f_final_property (by
      rw [show ((32 * l ^ 2 : ℕ) : ℂ) = 2 ^ 5 * l ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, smul_linear_map]
      simp) p1.pow_eq_one, div_eq_mul_one_div (m : ℂ), valuation_gauss_sum_transcendence.exp_int_one] at h1
    obtain ⟨c, hc⟩ := (p1.zpow_eq_one_iff_dvd (m - 1)).1 (by
      rw [zpow_sub_one₀ (complex_exp_ne_zero_torus_fourier_theta_series _), ← h1, mul_inv_cancel₀ (complex_exp_ne_zero_torus_fourier_theta_series _)])
    exact mod_equiv_trans h2 (valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.2 ⟨c • J (Fin g) ℤ, by rw [smul_smul, ← hc, sub_smul, one_smul]; abel⟩)
  replace hκ := hκ l _ graph_subalgebra dvd_rfl
  generalize u (32 * l ^ 2) = h at *
  obtain ⟨h', -, inv_gamma_mul_eq_one⟩ := symplectic_matrix_two_sided_inverse (K := l) (rel_dvd_of_dvd ⟨32 * l, by ring⟩ witt_trunc_lift)
  obtain ⟨m, lm, hm⟩ := unit_matrix_order_mod_prime lp (by simp; omega) (IsUnit.of_mul_eq_one _ inv_gamma_mul_eq_one)
  obtain ⟨N, hN⟩ := valuation_gauss_sum_transcendence.equiv_mod_iff_map_eq.1 (valuation_gauss_sum_transcendence.coprime_lift_to_multiple lo (A := h ^ (m * l * (8 * M ^ 2)))
    (by rw [equiv_mod_iff_map_eq] at h_is_coprime ⊢; rw [map_pow, h_is_coprime, map_one, one_pow]) (mod_equiv_refl _ _)
    (by rw [equiv_mod_iff_map_eq, map_pow, pow_mul, hm, one_pow, map_one]))
  have denominator_bound_bound_expression_positivity : h ^ (m * l * (8 * M ^ 2)) = 1 + (2 * l : ℤ) • (16 : ℤ) • N := by rw [hN]; push_cast; module
  have symmetric_matrix_from_quadratic_form : automorphic_data_structure_automorphic_equivariance_bounds (2 * l * l) h := rel_dvd_of_dvd ⟨16, by ring⟩ witt_trunc_lift
  have it : ∀ n x, σ^[n] (pair_well_formed l c₀ τ x) = (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * pair_well_formed l c₀ τ (h ^ n *ᵥ x) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, fx _ nonvanishing_persists, hκ, mulVec_mulVec, ← pow_succ',
        ← mul_assoc, ← pow_succ]
  have integer_matrix_one : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (primitive_root_exp_one_over_n (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨(16 : ℤ) • N, (i * (m * (8 * M ^ 2)) * a₁ : ℕ), fun e => ?_,
    unit_congruence_divisibility p_adic_prime_nonzero (denominator_bound_bound_expression_positivity ▸ unit_power_preservation symmetric_matrix_from_quadratic_form _) (denominator_bound_bound_expression_positivity ▸ divisibility_power_preservation symmetric_matrix_from_quadratic_form cm _), fun b η D j ⟨zero_pos_def, boolean_component_weight⟩ => ?_⟩
  · have iterated_schwartz_lemma_alg_closed : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
    have not_dvd_eight : ¬ l ∣ 8 := fun e => iterated_schwartz_lemma_alg_closed (e.trans (Dvd.dvd.trans (by norm_num) lv.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (fun e => hi1 ((pr.pow_eq_one_iff_dvd i).2 e))
      (lp.not_dvd_mul lm (lp.not_dvd_mul   not_dvd_eight fun e => iterated_schwartz_lemma_alg_closed (lp.dvd_of_dvd_pow e)))) la (Int.natCast_dvd_natCast.1 e)
  · rw [indicator_index, ← pow_mul, ← pow_mul] at boolean_component_weight
    obtain ⟨c, s, hs, e⟩ := to_witness (q := closure_transfer_across_spans (((16 : ℤ) • N) *ᵥ b) b) (n := m * l * (8 * M ^ 2)) iterated_f_final_property lp smul_linear_map t0 ta
      (algebraicity_of_gauss_sum_values M0 d p_adic_prime_nonzero S (fun c => valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k (rk c₀ c)) _) pr.pow_eq_one hi1
      (by rw [hi, div_mul_cancel₀ _ t0]) (by
        have e1 : ∀ x, h ^ (m * l * (8 * M ^ 2)) *ᵥ x = x + (4 * (2 * l) : ℤ) • (4 : ℤ) • N *ᵥ x := fun x => by
          rw [denominator_bound_bound_expression_positivity, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]; module
        rw [it, pow_right_comm, pow_mul', integer_matrix_one, one_pow, one_pow, one_mul, e1, valuation_gauss_sum_transcendence.u_shift_by_smul S, ← valuation_gauss_sum_transcendence.gauss_sum_exp_power_identity p_adic_prime_nonzero.ne']
        congr 1
        refine valuation_gauss_sum_transcendence.zeta_periodic_mod S (8 * closure_transfer_across_spans (N *ᵥ b) η + 8 * closure_transfer_across_spans (N *ᵥ η) b + 4 * l * closure_transfer_across_spans (N *ᵥ η) η) ?_
        simp only [smul_mulVec, mulVec_add, mulVec_smul, valuation_gauss_sum_transcendence.symplectic_form_add_left_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_add_right_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_smul_left_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_smul_right_valuation_gauss_sum_transcendence]
        ring) zero_pos_def boolean_component_weight
    exact ⟨c, s, hs, by rw [← e]; push_cast; ring⟩

end matrix_quadratic_form_bounds.symplectic_congruence_valuation
