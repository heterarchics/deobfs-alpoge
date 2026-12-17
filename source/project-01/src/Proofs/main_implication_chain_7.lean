import Proofs.equiv_polynomial_axioms
import Proofs.polynomial_coeff_bound
import Proofs.residue_field_perfect_bound
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open MvPolynomial

attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems

theorem theorem_implication_chain_main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → matrix_action_coefficient_bound := by
  intro o e
  have curry_pair : Computable fun σ : ℕ => (σ + 1) * (σ + 1) := ((e.closure_under_arithmetic_2 _ _).2 Computable.succ Computable.succ).2.1
  have combined_param : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * (σ + 1)) := ((e.closure_under_arithmetic_2 _ _).2 Computable.succ curry_pair).2.2.1
  refine ⟨fun σ => (σ + 1) ^ ((σ + 1) * (σ + 1)) * (σ + 1) ^ ((σ + 1) * (σ + 1)) + 1, Computable.succ.comp ((e.closure_under_arithmetic_2 _ _).2 combined_param combined_param).2.1, ?_⟩
  intro σ s N n d a b K _ _ F le _ hF H H1
  have d0 := hF.pos
  have H0 := zero_le_one.trans H1
  have nat_index_eq : (s + 1) * d ≤ (σ + 1) * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
  have pair_two_eq_add : (d + 1) ^ ((s + 1) * N) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos (Nat.mul_le_mul (by omega) (by omega)))
  have pair_three_eq_mul : N ^ ((s + 1) * d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos nat_index_eq)
  have pair_four_eq_neg : (s + 1) * d ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := nat_index_eq.trans (Nat.lt_pow_self (by omega)).le
  have pair_five_eq_inv : Fintype.card (column_degree_d_exponent_finset s N d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Fintype.card_coe _).le.trans ((coefficient_bound_arithmetic_2.card s N d).trans pair_two_eq_add)
  beta_reduce
  generalize (σ + 1) ^ ((σ + 1) * (σ + 1)) = A at pair_two_eq_add pair_three_eq_mul pair_four_eq_neg pair_five_eq_inv
  have c1 : (1 : ℝ) ≤ (A * A + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos _)
  refine ⟨fun g h1 h2 α => ⟨(o.matrix_substitution_polynomial s N K F).2.2.2.2.2.2.2.2.1 (integralClosure ℤ K).toSubring g (fun α => (h1 α).1) (fun i j => (h2 i j).1) α, fun ι => ?_⟩, fun h => ?_⟩
  · obtain ⟨m1, -, -, -, rho_inv_mul_eq_one⟩ := (o.matrix_substitution_polynomial s N K F).2.2.2.2.2.1 ℂ ι
    rw [← coeff_map, m1]
    exact (coefficient_bound_arithmetic_2.sub_2 (rho_inv_mul_eq_one d hF.additive_map_vanishes_on_closure) H0 (fun α => by rw [coeff_map]; exact (h1 α).2 ι) (fun i j => (h2 i j).2 ι) α).trans
      (valuation_residue_bounds.up H1 (Nat.cast_le.2 ((Nat.mul_le_mul pair_two_eq_add pair_three_eq_mul).trans (Nat.le_succ _))) (Nat.succ_le_succ (pair_four_eq_neg.trans (Nat.le_mul_self A))))
  choose u u0 u1 primrec_snd_unpair using fun α : column_degree_d_exponent_finset s N d => (h α.1).1
  have t1 := valuation_residue_bounds.prod_le_pow_card_2 u1
  refine ⟨∏ α, u α, Finset.prod_pos fun α _ => u0 α, t1.trans ((one_mul _).ge.trans (valuation_residue_bounds.up H1 c1 (pair_five_eq_inv.trans ((Nat.le_mul_self A).trans (Nat.le_succ _))))), fun α => ?_⟩
  rw [coeff_C_mul]
  refine ⟨?_, fun ι => ?_⟩
  · by_cases m : α ∈ column_degree_d_exponent_finset s N d
    · obtain ⟨w, hw⟩ := (Finset.dvd_prod_of_mem u (Finset.mem_univ ⟨α, m⟩)).trans (dvd_pow_self _ (Nat.mul_pos s.succ_pos d0).ne')
      have q := (primrec_snd_unpair ⟨α, m⟩).nsmul w
      rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm w, ← hw, Nat.cast_pow] at q
    · rw [notMem_support_iff.1 fun z => m (hF.additive_map_vanishes_on_closure z), mul_zero]
      exact isIntegral_zero
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _) ((h α).2 ι) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_succ]
    exact (one_mul _).ge.trans (valuation_residue_bounds.up H1 c1 (Nat.succ_le_succ (Nat.mul_le_mul pair_five_eq_inv pair_four_eq_neg)))

end ideal_saturation_main_theorems.E
