import Proofs.vanishing_ideal_evaluation
import Proofs.poly_eval_projection
import Proofs.finite_place_norm_bounds
set_option autoImplicit false

namespace homogeneous_limit_heights.GoodValuationFamily
open transcendence_bounded_freeness.GoodValuationFamily MvPolynomial Filter reduction_valuation_roth E291425
variable {ι K : Type} [Fintype ι] [Field K] [NumberField K]
theorem valuation_mul_pair_le {ι' : Type} [Fintype ι'] (x : ι → dual_algebraic_closure_Q) (y : ι' → dual_algebraic_closure_Q) : weighted_sum_sieve_parameters_and_approximation (fun p : ι × ι' => x p.1 * y p.2) ≤ weighted_sum_sieve_parameters_and_approximation x + weighted_sum_sieve_parameters_and_approximation y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, height_const_zero]
    exact add_nonneg (abs_log_height_nonneg _) (abs_log_height_nonneg _)
  · exact (height_mul_additive (not_or.1 h).1 (not_or.1 h).2).le
theorem valuation_prod_le_sum_coefficient_valuation_bounds (d : ℕ) (v : Fin d → ι → dual_algebraic_closure_Q) : weighted_sum_sieve_parameters_and_approximation (to_function v) ≤ ∑ s, weighted_sum_sieve_parameters_and_approximation (v s) := by
  induction d with
  | zero => exact ((congrArg weighted_sum_sieve_parameters_and_approximation (funext fun J => Fin.prod_univ_zero _)).trans (height_const_zero 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show to_function v = (fun p : ι × (Fin d → ι) => v 0 p.1 * to_function (fun s => v s.succ) p.2) ∘ fun J => (J 0, fun s => J s.succ) from
      funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (transcendence_bounded_freeness.embedding_data_multivariate_system_framework.composition_height_bound_birational_change _ _).trans ((valuation_mul_pair_le _ _).trans (add_le_add le_rfl (ih _)))
theorem height_of_algebra_map_eq_logheight_div_rank (e : K →ₐ[ℚ] dual_algebraic_closure_Q) (x : ι → K) : weighted_sum_sieve_parameters_and_approximation (fun j => e (x j)) = Height.logHeight x / Module.finrank ℚ K := by
  obtain ⟨K', ε, h⟩ : ∃ (K' : number_field_data) (ε : K ≃ₐ[ℚ] K'.F), ∀ a, e a = ε a := ⟨⟨e.fieldRange,
    (AlgEquiv.ofInjectiveField e).toLinearEquiv.finiteDimensional⟩, AlgEquiv.ofInjectiveField e, fun _ => rfl⟩
  letI := ε.toRingEquiv.toRingHom.toAlgebra
  have q : Height.logHeight (fun j => ε (x j)) = _ := log_height_extension_reduction_valuation_roth (L := K'.F) x
  have : 0 < Module.finrank K K'.F := Nat.pos_of_ne_zero fun z => (Module.finrank_pos (R := ℚ) (M := K'.F)).ne' (by
    rw [← Module.finrank_mul_finrank ℚ K K'.F, z, mul_zero])
  rw [funext fun j => h (x j), norm_compatible_with_embedding K' fun j => ε (x j), q, ← Module.finrank_mul_finrank ℚ K K'.F, Nat.cast_mul, mul_comm,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.2 this.ne')]
theorem implication_chain_3 {N e : ℕ} (e2 : 2 ≤ e) (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N e) (x : Fin (N + 1) → K) :
    ∃ C, ∀ n, Height.logHeight (f.H_det_one^[n] x) ≤ f.callahan_height x * e ^ n + C := by
  obtain ⟨C, h⟩ := E291425.homogeneous_map_logHeight_bounded_error f.F e f.hom f.lie_module_property
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.H_det_one^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨C, fun n => sub_le_iff_le_add.1 (this n)⟩
end homogeneous_limit_heights.GoodValuationFamily
