import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem prop_implies_lattice_reduction_main : eigenvalue_divisibility_from_axioms := by
  intro hC degree_upper_bound h_intro_assumption_3 L K _ _ _ _ X E φ e ζ d s hP
  obtain ⟨-, hp1, hA⟩ := h_intro_assumption_3 L K X
  have hI := hC.valuation_ring_membership
  have h_submodule_pow_le : ∀ n : ℕ, pull X φ ^ n = pull X (φ ^ n) := fun n => ((hA φ φ).2.2.1 n).2.symm
  have is_unit_preserved_under_ring_map : ∀ v ∈ X.R 2 E, pull X φ v ∈ X.R 2 E := by
    intro v frame_derivative_formula
    unfold Frame.R at frame_derivative_formula ⊢
    rw [hI] at frame_derivative_formula ⊢
    intro P
    obtain ⟨P0, rfl⟩ := (hA φ φ).2.2.2.1.2 P
    by_cases cons_le_sum_pairs : v = 0
    · left; rw [cons_le_sum_pairs, map_zero]
    have h1 := ((degree_upper_bound L K K X X φ).2.2 P0 (base_tag_true φ P0) rfl).1 v cons_le_sum_pairs
    have h2 := frame_derivative_formula P0
    rw [P0.iff_le_valuation cons_le_sum_pairs] at h2
    right
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2 ⊢
    rw [hP.inv P0]
    change _ ≤ (base_tag_true φ P0).to_fin_conversion (φ v * X.D (φ X.x) ^ 2)
    linarith
  have total_coeff_degree : ((2 : ℤ) • X.K + E).degree_2 = 2 * (genus_2 L K : ℤ) - 2 + d := by
    rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hC.rank_formula_3 L K X, hP.card]
    have := congrArg (Nat.cast : ℕ → ℤ) hP.deg
    push_cast at this
    linarith
  have hst := hP.upper_range_set_is_closed
  have log_ratio_nonneg := hC.finrank_degree L K ((2 : ℤ) • X.K + E) (by rw [total_coeff_degree]; omega)
  rw [total_coeff_degree] at log_ratio_nonneg
  have hfr : (finrank L (X.R 2 E) : ℤ) = 2 * (genus_2 L K : ℤ) - 2 + d + 1 - genus_2 L K := log_ratio_nonneg
  refine ⟨⟨hP.pos, hP.prim, hC.h_finite_dim_7 L K _, is_unit_preserved_under_ring_map, fun v _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [h_submodule_pow_le, hP.pow, hp1, Module.End.one_apply]
  · have := hP.deg
    omega
  · rw [total_coeff_degree]
    have := hP.deg
    omega
  · intro j hj
    obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs⟩ : ∃ v ∈ X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j), v ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro hb
      apply hj
      unfold summand_weight
      rw [hb]
      simp
    have homogeneous_form_eval_diophantine_approximation_main_2 : pull X φ v = ζ ^ j • v := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 frame_derivative_formula).2
    have house_pow_le_pow_house : ∀ n : ℕ, (pull X φ ^ n) v = (ζ ^ j) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Module.End.mul_apply, homogeneous_form_eval_diophantine_approximation_main_2, map_smul, ih, smul_smul, ← pow_succ']
    have h1 := house_pow_le_pow_house (orderOf φ)
    rw [h_submodule_pow_le, pow_orderOf_eq_one, hp1, Module.End.one_apply] at h1
    have h3 : (ζ ^ j) ^ orderOf φ = 1 := by
      by_contra kernel_nonzero
      apply cons_le_sum_pairs
      have h4 : ((ζ ^ j) ^ orderOf φ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 kernel_nonzero)
    rw [← pow_mul] at h3
    exact (hP.prim.pow_eq_one_iff_dvd _).1 h3

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
