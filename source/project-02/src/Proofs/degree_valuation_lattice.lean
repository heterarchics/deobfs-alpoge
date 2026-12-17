import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace degree_bound_and_negated_value

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

theorem degree_bounded_by_max (D : divisor_data L K) (h : ∀ Q, 0 ≤ D Q) (P : valuation_subring_data_reduced_basis_valuation L K) : D P ≤ D.degree_2 := by
  classical
  unfold divisor_data.degree_2 Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem exists_nonzero_element_with_negated_value (hC : conjecture_bundle_reduced_basis_valuation) (D : divisor_data L K) (P : valuation_subring_data_reduced_basis_valuation L K) (h : 2 * (genus_2 L K : ℤ) ≤ D.degree_2) :
    ∃ q ∈ bounded_element_submodule L D, q ≠ 0 ∧ P.to_fin_conversion q = -(D P) := by
  have hI := hC.valuation_ring_membership
  have hnb := hC.rank_decrease L K D P h
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : bounded_element_submodule L (D - Finsupp.single P 1) < bounded_element_submodule L D := by
    refine lt_of_le_of_ne (frame_rank_monotone hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra kernel_nonzero
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm kernel_nonzero), sub_zero]
  rw [hQP] at hQ
  have zero_character_bounded_denominator : q ≠ 0 := fun h => hQ (Or.inl h)
  have h_max_lt : P.to_fin_conversion q < -((D - Finsupp.single P 1 : divisor_data L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have independent_on_Z := (P.iff_le_valuation zero_character_bounded_denominator).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h_max_lt
  exact ⟨q, hqm, zero_character_bounded_denominator, by omega⟩

end degree_bound_and_negated_value

theorem lattice_axioms_imply_valuation_conclusion : val_prop_3 := by
  classical
  intro hC h_formally_smooth_8 cone_element_from_finset L K _ _ _ _ X E φ e ζ d s hP P h_conjugation
  have hI := hC.valuation_ring_membership
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hfr := (cone_element_from_finset L K X E φ e ζ d s hP).2.1
  have main_theorem_assembly_3 := (cone_element_from_finset L K X E φ e ζ d s hP).2.2.1
  have : Module.Finite L (X.R 2 E) := hC.h_finite_dim_7 L K _
  obtain ⟨O', h_open_set_3, h_open_subset⟩ := (h_formally_smooth_8 L K P).2 (X.R 2 E) inferInstance
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : valuation_subring_data_reduced_basis_valuation L K, Q.upper_tail_sup (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hpos : ∀ q ∈ X.R 2 E, q ≠ 0 → 1 ≤ P.to_fin_conversion q + 2 * X.K P + 2 := by
    intro q hq zero_character_bounded_denominator
    have := (P.iff_le_valuation zero_character_bounded_denominator).1 ((hmem q).1 hq P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h_conjugation] at this
    omega
  have h_mem_iff : ∀ n : ℕ, n ∈ O'.image (fun j => (j + 2 * X.K P + 2).toNat) ↔
      ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.to_fin_conversion q + 2 * X.K P + 2 = n := by
    intro n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨q, hq, zero_character_bounded_denominator, rfl⟩ := (h_open_subset j).1 hj
      exact ⟨q, hq, zero_character_bounded_denominator, (Int.toNat_of_nonneg (by linarith [hpos q hq zero_character_bounded_denominator])).symm⟩
    · rintro ⟨q, hq, zero_character_bounded_denominator, ext_implies_cohomological_dimension_growth_bound⟩
      exact ⟨P.to_fin_conversion q, (h_open_subset _).2 ⟨q, hq, zero_character_bounded_denominator, rfl⟩, by rw [ext_implies_cohomological_dimension_growth_bound]; simp⟩
  have hinj : Set.InjOn (fun j => (j + 2 * X.K P + 2).toNat) O' := by
    intro a ha b hb hab
    obtain ⟨q, hq, zero_character_bounded_denominator, rfl⟩ := (h_open_subset a).1 ha
    obtain ⟨q', hq', h_res_eq_zero, rfl⟩ := (h_open_subset b).1 hb
    have h1 := hpos q hq zero_character_bounded_denominator
    have h2 := hpos q' hq' h_res_eq_zero
    have e1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.to_fin_conversion q + 2 * X.K P + 2 by omega)
    have e2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.to_fin_conversion q' + 2 * X.K P + 2 by omega)
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only at this
    rw [e1, e2] at this
    linarith
  refine ⟨O'.image (fun j => (j + 2 * X.K P + 2).toNat), ?_, ?_, ?_, ?_, fun j hj => (h_mem_iff j).1 hj⟩
  · rw [Finset.card_image_of_injOn hinj, h_open_set_3, hfr]
  · intro n hn
    obtain ⟨q, hq, zero_character_bounded_denominator, ext_implies_cohomological_dimension_growth_bound⟩ := (h_mem_iff n).1 hn
    have h1 := hpos q hq zero_character_bounded_denominator
    have gauss_valuation_on_polynomials := hC.valuation_sep L K q zero_character_bounded_denominator
    have hle := degree_bound_and_negated_value.degree_bounded_by_max (property_closed_under_division L q + ((2 : ℤ) • X.K + E)) (fun Q => by
        have := (Q.iff_le_valuation zero_character_bounded_denominator).1 ((hmem q).1 hq Q)
        rw [Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 zero_character_bounded_denominator]
        linarith) P
    rw [divisor_data.add_is_additive, gauss_valuation_on_polynomials, zero_add, Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 zero_character_bounded_denominator] at hle
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h_conjugation] at hle
    constructor <;> omega
  · intro j hj1 h_j_def
    rw [h_mem_iff]
    have hs1 : divisor_data.degree_2 (Finsupp.single P (1 : ℤ) : divisor_data L K) = 1 := by simp [divisor_data.degree_2]
    have group_prop_last := hP.deg
    obtain ⟨q, hq, zero_character_bounded_denominator, h_valuation_nonneg_2⟩ := degree_bound_and_negated_value.exists_nonzero_element_with_negated_value hC ((2 : ℤ) • X.K + E - ((j : ℤ) - 1) • Finsupp.single P 1) P
      (by rw [divisor_data.degree_sub, divisor_data.divisor_smul_coeff, hs1]; omega)
    refine ⟨q, ?_, zero_character_bounded_denominator, ?_⟩
    · refine frame_rank_monotone hI ?_ hq
      intro Q
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    · rw [h_valuation_nonneg_2]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, h_conjugation]
      ring
  · intro hg1
    rw [h_mem_iff]
    have h0 : (bounded_element_submodule L (0 : divisor_data L K)) ≠ ⊥ := by
      intro h
      have := algebraMap_zero_in_valuation (F := K) hI hC.trivial_on_base (1 : L)
      rw [h, map_one] at this
      exact one_ne_zero ((Submodule.mem_bot L).1 this)
    have hK0 : bounded_element_submodule L X.K ≠ ⊥ := by
      intro h
      have h_matrix_eq := hC.linear_dim_growth L K X 0
      rw [sub_zero, h, hg1] at h_matrix_eq
      simp [divisor_data.degree_2] at h_matrix_eq
      have := hC.h_finite_dim_7 L K 0
      exact h0 (Submodule.finrank_eq_zero.1 h_matrix_eq)
    obtain ⟨ω, hω, h_orthogonal_nilpotent⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have omega_in_span_bounded := (hI L K X.K ω).1 hω
    have gauss_valuation_on_polynomials := hC.valuation_sep L K ω h_orthogonal_nilpotent
    have hle := degree_bound_and_negated_value.degree_bounded_by_max (property_closed_under_division L ω + X.K) (fun Q => by
        have := (Q.iff_le_valuation h_orthogonal_nilpotent).1 (omega_in_span_bounded Q)
        rw [Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 h_orthogonal_nilpotent]
        linarith) P
    rw [divisor_data.add_is_additive, gauss_valuation_on_polynomials, zero_add, hC.rank_formula_3 L K X, hg1, Finsupp.add_apply,
      valuation_agrees_with hC.valuation_finite_support_3 h_orthogonal_nilpotent] at hle
    have iff_le_valuation_2 := (P.iff_le_valuation h_orthogonal_nilpotent).1 (omega_in_span_bounded P)
    refine ⟨ω ^ 2, ?_, pow_ne_zero _ h_orthogonal_nilpotent, ?_⟩
    · rw [hmem]
      intro Q
      rw [Q.iff_le_valuation (pow_ne_zero _ h_orthogonal_nilpotent), Q.valuation_nat_pow_scales hM h_orthogonal_nilpotent]
      have := (Q.iff_le_valuation h_orthogonal_nilpotent).1 (omega_in_span_bounded Q)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases hP.red Q with h | h <;> rw [h] <;> push_cast <;> linarith
    · rw [P.valuation_nat_pow_scales hM h_orthogonal_nilpotent]
      push_cast at hle ⊢
      linarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
