import Proofs.good_valuation_transfer
import Proofs.integral_closure_valuation
set_option autoImplicit false

open Polynomial

namespace ideal_saturation_main_theorems.B
open pair_data_approximation_germ_main

theorem ambient_hypotheses_and_valuation_basis_imply_retraction_property : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → transcendence_basis_valuation_condition → descent_data_frobenius_lifting := fun _ ad K Ω _ _ _ _ _ _ p τ E f forall_measurable hE σ _ _ O u i B ι _ s fg adjugate_times_eval hs => by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : IsAlgClosed E := by
    rw [show E = (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ))) Ω).restrictScalars ℚ from
      IntermediateField.ext fun z => (hE z).trans mem_algebraicClosure_iff.symm]
    exact (algebraicClosure.isAlgClosure _ Ω).isAlgClosed
  rcases ad K Ω p τ E f forall_measurable hE σ O u i adjugate_times_eval with h | ⟨q, w, θ, V, χ, ev, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, a_9_le_g_r, box_power, box_scalar_multiple⟩
  · obtain ⟨φ⟩ := weighted_pair_construction (B.fg_iff_finiteType.1 fg)
    refine ⟨φ, fun a => ?_⟩
    generalize φ (s a) = e
    have i := ((hE e).1 e.2).isIntegral
    have l : ∀ y : IntermediateField.adjoin ℚ (Set.range (algebraMap K Ω ∘ τ)), algebraMap _ Ω y ∈ E := fun y =>
      (hE _).2 (isAlgebraic_algebraMap y)
    exact ⟨h e.2, fun D k => shift_deriv D (fun y => k _ (IntermediateField.adjoin_le_iff (T := (algebraMap K Ω).toRatAlgHom.fieldRange).2
      (Set.range_comp_subset_range τ _) y.2) (h (l y))) (h e.2) (minpoly.aeval _ _)
      ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)) (h (inv_mem (pm l e.2 _)))⟩
  have := Fintype.ofFinite ι
  choose k hk using fun a => (hs a).2
  choose a b c1 c2 using fun j => box_power (k j) (hk j ▸ (hs j).1)
  obtain ⟨φ, ρ, x, d1, d2, ⟨d3, two_le_W3_two_pow_2⟩, complex_sum_le⟩ := computable_binary_composition_computable_function_closure_5 (g := χ.derivative * ∏ j, b j) (fun n => by
    by_cases z : n = 0
    · simp [z]
    simpa using (ValuationSubring.valuation_le_one_iff _ _).1 (adjugate_times_eval.2.2 (MvPolynomial.C (n : ℚ)⁻¹) (by simpa using z) (by simp)).le)
    a1 a2 a3 (fun P => (a_le_t_minus_invR_times_J_with_Q P).2) iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds (by simp only [eval₂_mul, eval₂_finsetProd, map_mul, map_prod, a_9_le_g_r, c1]; simp) fg
  have rho_cod_restrict : ∀ P, ρ P ∈ O := d1 O.toSubring a3
  have mem_valuation_subring := monic_root_in_integral_closure rho_cod_restrict iterate_ack_four_le_ack_six d2
  have exponent_phase : ∀ y, y ∣ χ.derivative * ∏ j, b j → y.eval₂ ρ x ≠ 0 ∧ (y.eval₂ ρ x)⁻¹ ∈ O := fun y ⟨y', e⟩ => by
    rw [e, eval₂_mul] at d3 two_le_W3_two_pow_2
    have := mul_mem two_le_W3_two_pow_2 (pm rho_cod_restrict mem_valuation_subring y')
    rw [mul_inv, inv_mul_cancel_right₀ (right_ne_zero_of_mul d3)] at this
    exact ⟨left_ne_zero_of_mul d3, this⟩
  refine ⟨φ, fun j => ?_⟩
  obtain ⟨n, m⟩ := exponent_phase (b j) ((Finset.dvd_prod_of_mem b (Finset.mem_univ j)).mul_left _)
  rw [show (φ (s j) : Ω) = _ from (eq_mul_inv_iff_mul_eq₀ n).2 (complex_sum_le (s j) (a j) (b j) (hk j ▸ c2 j))]
  refine ⟨mul_mem (pm rho_cod_restrict mem_valuation_subring _) m, fun D scalar_mul_filtration_step => ?_⟩
  let S : Subring Ω :=
    { carrier := {y | y ∈ O ∧ D y ∈ O}
      mul_mem' := fun {y z} p q => ⟨mul_mem p.1 q.1, D.leibniz y z ▸ add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun {y z} p q => ⟨add_mem p.1 q.1, map_add D y z ▸ add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun {y} p => ⟨neg_mem p.1, map_neg D y ▸ neg_mem p.2⟩ }
  have witt_map := d1 S fun v => ⟨a3 v, box_scalar_multiple D scalar_mul_filtration_step v⟩
  have valid_pair_predicate : x ∈ S := ⟨mem_valuation_subring, shift_deriv D (fun P => (witt_map P).2) mem_valuation_subring d2 (exponent_phase _ (dvd_mul_right _ _)).1 (exponent_phase _ (dvd_mul_right _ _)).2⟩
  refine (S.mul_mem (pm witt_map valid_pair_predicate _) ⟨m, ?_⟩).2
  rw [Derivation.leibniz_inv]
  exact mul_mem (neg_mem (pow_mem m 2)) (pm witt_map valid_pair_predicate _).2

end ideal_saturation_main_theorems.B
