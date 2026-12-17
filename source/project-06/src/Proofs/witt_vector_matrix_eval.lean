import Proofs.witt_vector_divisibility

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (weighted_object_construction evaluation_submodule_height_bound_framework_4)

namespace divisibility_by_power

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem ev_three_matrix_decomposition (θ : WittVector p K) (e : ℕ) (y : move_type r) (L U : WittVector p (computable_with_exp_bound K (ring_dim r m)))
    (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) :
    ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (ring_dim r m) K y, U] (ev K (const_fin_fun 2 (m + 1)) (weighted_object_construction p K m θ e) Q) =
      ev K (const_fin_fun 2 (m + 1)) ![L, WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U] Q := by
  set φ := ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (ring_dim r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
      (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, teichm_ller_lift p (ring_dim r m) K y, U] l) :=
    fun l => truncate_map_ev_teichmuller (dep := const_fin_fun 3 (m + 1)) _ l
  have hC : WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_truncate_congruence fun l => ?_) Q
  fin_cases l
  · simpa [weighted_object_construction, tree_truncation_data.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (teichm_ller_lift p (ring_dim r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
        (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* computable_with_exp_bound K (ring_dim r m))
        (WittVector.map C θ * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 0 +
          teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 1 ^ e * teichm_ller_lift p (const_fin_fun 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + teichm_ller_lift p (ring_dim r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem power_divides_three_matrix_eval (y : move_type r) (L U : WittVector p (computable_with_exp_bound K (ring_dim r m))) {N : ℕ} {s : ℝ}
    {Q : computable_with_exp_bound K (const_fin_fun 3 (m + 1))} (hQ : Q ∈ support_growth_submodule p K m s) (hs : (N : ℝ) ≤ s) :
    variable_to_witt p K r m y ^ N ∣ ev K (const_fin_fun 3 (m + 1)) ![L, teichm_ller_lift p (ring_dim r m) K y, U] Q := by
  have hb : variable_to_witt p K r m y ^ N = (teichm_ller_lift p (ring_dim r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [variable_to_witt, map_stab, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (canonical_index_one_zero m) := by
    have h : s ≤ (a (canonical_index_one_zero m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (canonical_index_one_zero m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (canonical_index_one_zero m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, teichm_ller_lift p (ring_dim r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end divisibility_by_power

theorem trivial_witt_vector_decomposition : divisibility_by_power := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (weighted_object_construction p K m θ e) (D p K I P) ∈ support_growth_submodule p K m (g - (e + m + 1) * degree_2 p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := divisibility_by_power.power_divides_three_matrix_eval y L U hQ hN
  exact ⟨R, by rw [← divisibility_by_power.ev_three_matrix_decomposition, hR]⟩

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
