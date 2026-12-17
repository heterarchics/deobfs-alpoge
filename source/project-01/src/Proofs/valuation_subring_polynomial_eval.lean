import Proofs.valuation_wronskian_implications

open Polynomial

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_module_set_properties

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]

omit [CharZero k] in
private theorem aeval_mem_valuation_subring_valuation_module_set_properties {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : ε ∈ O) {Q : E[X]} (hQ : ∀ i, (Q.coeff i : L) ∈ O) : aeval ε Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hQ i) (pow_mem hε i)

private theorem valuation_nat_eq_one {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {m : ℕ} (hm : m ≠ 0) : O.valuation (m : L) = 1 := by
  have kernel_nonzero : (m : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L)]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  have hinv : (m : L)⁻¹ ∈ O := by
    rw [← map_natCast (algebraMap k L), ← map_inv₀]
    exact hk _
  have hu : IsUnit (⟨(m : L), natCast_mem O m⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨(m : L)⁻¹, hinv⟩ : O) (Subtype.ext (by simp [kernel_nonzero]))
  exact (O.valuation_eq_one_iff _).mp hu

theorem exists_poly_with_unit_derivative_valuation_valuation_module_set_properties {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hε : O.valuation ε = 1)
    (h : ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (aeval ε Q) < 1 ∧
      O.valuation (aeval ε (derivative Q)) = 1 := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have h_eps_in_o : ε ∈ O := (O.valuation_le_one_iff ε).mp hε.le
  have hP : ∃ n, ∃ Q : E[X], Q.natDegree = n ∧ (∀ i, (Q.coeff i : L) ∈ O) ∧
      O.valuation (Q.leadingCoeff : L) = 1 ∧ O.valuation (aeval ε Q) < 1 :=
    let ⟨Q, hQ⟩ := h; ⟨_, Q, rfl, hQ⟩
  obtain ⟨Q, h_intro_61, one_minus_eps_commutes_with_ad, hQl, h_q_exists_7⟩ := Nat.find_spec hP
  refine ⟨Q, one_minus_eps_commutes_with_ad, h_q_exists_7, ?_⟩
  have quadratic_form_real_part_nonnegativity : Q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, leadingCoeff_C] at hQl
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at h_q_exists_7
    exact absurd hQl (ne_of_lt h_q_exists_7)
  have hdc_2 : ∀ i, ((derivative Q).coeff i : L) ∈ O := fun i => by
    rw [coeff_derivative]
    push_cast
    exact mul_mem (one_minus_eps_commutes_with_ad _) (add_mem (natCast_mem O i) (one_mem O))
  have hle : O.valuation (aeval ε (derivative Q)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (aeval_mem_valuation_subring_valuation_module_set_properties h_eps_in_o hdc_2)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_analytic_7 : O.valuation ((derivative Q).leadingCoeff : L) = 1 := by
    rw [leadingCoeff_derivative]
    push_cast
    rw [map_mul, hQl, valuation_nat_eq_one hk quadratic_form_real_part_nonnegativity, one_mul]
  have exists_orthogonal_nilpotent_element := Nat.find_min' hP ⟨derivative Q, rfl, hdc_2, h_analytic_7, hlt⟩
  rw [natDegree_derivative, ← h_intro_61] at exists_orthogonal_nilpotent_element
  omega

end bounded_height_framework_2.schneider_transcendence_height.valuation_module_set_properties
