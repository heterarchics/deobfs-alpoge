import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 alg_closure_zmod_p_probabilistic_independence_bounds)

namespace p_adic_approximation_odd_step

theorem teichmuller_smul_composition {p : ℕ} {L : Type} [valued_complete_lattice L] {e f : ℕ → val_preserving_equiv_subgroup L} {x : ℕ → step_function_structure_entropy_decomposition_determinant L} {y z : step_function_structure_entropy_decomposition_determinant L}
    (h : cauchy_seq_witt_vector p (fun D => e D • x D) y) (h' : cauchy_seq_witt_vector p (fun D => f D • y) z) :
    cauchy_seq_witt_vector p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem teichmuller_neg_one_teichmuller_neg_one_convergence (hp : p ≠ 2) : WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * WittVector.teichmuller p (-1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : witt_vector_over_Zp p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem teichmuller_neg_one_units (D : ℕ) : inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D (-1 : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) = -1 :=
  Units.ext (by simp [inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2])

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

theorem torus_decomposition (L : ZMod (p ^ n) → filtration_pair W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    units_to_order_iso (conjugated_toral_element L D w (inverse_iterate_frobenius D (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) =
      units_to_order_iso ((L 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u⁻¹)) * units_to_order_iso ((L (w * 2⁻¹)).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D (-1))) *
        units_to_order_iso ((L 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D (-1))) * units_to_order_iso ((L 0).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u)) := by
  have h : inverse_iterate_frobenius D (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u).ne_zero
  have hu : Units.mk0 (inverse_iterate_frobenius D (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h = inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u := Units.ext rfl
  have hi : inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u⁻¹ = (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u)⁻¹ := map_inv (Units.map _) u
  unfold conjugated_toral_element
  simp only [h, ↓reduceDIte]
  rw [hu, adjusted_weight, hi, teichmuller_neg_one_units]
  simp only [map_mul, map_inv, mul_assoc]

end p_adic_approximation_odd_step

open p_adic_approximation_odd_step in
theorem p_adic_approximation_odd_step_lift : p_adic_approximation_odd_step := by
  intro p _ _ W n ζ ξ V L hp h_sum_filter hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : inverse_iterate_frobenius D (0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := map_zero _
    beta_reduce
    simp only [root, conjugated_toral_at_zero, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact witt_congruence_pair.Le_refl _ le_rfl
  · set u := Units.mk0 t ht
    have step := teichmuller_smul_composition (teichmuller_smul_composition (teichmuller_smul_composition (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) from rfl, torus_decomposition, mul_smul, mul_smul, mul_smul]
    · have hframe : matrix_submodule_retraction (embedding_matrix (y + WittVector.teichmuller p t * (w.val : witt_vector_over_Zp p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [embedding_matrix] at h1
      refine h_sum_filter.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [embedding_matrix]
      · simp only [embedding_matrix, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, teichmuller_neg_one_teichmuller_neg_one_convergence hp]
        rw [show (u : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = t from rfl]
        have h_indep_family : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : witt_vector_over_Zp p) ^ n ∣ (w.val : witt_vector_over_Zp p) - 2 * ((w * 2⁻¹).val : witt_vector_over_Zp p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (witt_vector_over_Zp p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * h_indep_family

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
