import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace valuation_shift_and_eigenvector

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

theorem valuation_add_shift_identity (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) {a b : K} (ha : a ≠ 0) (hb : P.upper_tail_sup (P.to_fin_conversion a + 1) b) :
    P.to_fin_conversion (a + b) = P.to_fin_conversion a := by
  rcases hb with hb | hb
  · rw [hb, add_zero]
  · by_cases corollary_Q : b = 0
    · rw [corollary_Q, add_zero]
    · exact P.valuation_of_sum_dominated hC ha (by omega)

theorem eigenvector_eigenvalue_formula_valuation_shift_and_eigenvector (hC : conjecture_bundle_reduced_basis_valuation) (h_intro_assumption_3 : group_action_on_matroid) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K)
    (h : base_tag_true φ P = P) (c : L) (v : K) (frame_derivative_formula : v ≠ 0) (hT : pull X φ v = c • v) :
    c = galois_ratio_value φ P ^ (P.to_fin_conversion v + 2 * X.K P + 2) := by
  obtain ⟨-, -, hA⟩ := h_intro_assumption_3 L K X
  have := ((hA φ φ).2.2.2.2.2.2 P h).2.1 v frame_derivative_formula
  rw [hT, Algebra.smul_def, mul_div_assoc, div_self frame_derivative_formula, mul_one,
    P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] at this
  exact this.2

end valuation_shift_and_eigenvector

theorem linear_independence_vanishing_instance : lattice_axioms_to_linear_independence_vanishing := by
  classical
  intro hC hE h_intro_assumption_3 h_formally_smooth_8 cone_element_from_finset L K _ _ _ _ X E φ e ζ d s hP P k O hfix h_rotation_invariant hO
  have hR := (cone_element_from_finset L K X E φ e ζ d s hP).1
  obtain ⟨-, hsup, hind⟩ := hE L K e ζ (pull X φ) (X.R 2 E) hR
  have discrete_gaussian_lattice : ∀ j ∈ O, ∃ v ∈ X.R 2 E, v ≠ 0 ∧ P.to_fin_conversion v + 2 * X.K P + 2 = j ∧
      pull X φ v = ζ ^ (j * k) • v := by
    intro j hj
    obtain ⟨q, hq, zero_character_bounded_denominator, h_valuation_nonneg_2⟩ := hO j hj
    rw [← hsup] at hq
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ q).1 hq
    have h_aeval_det : ∀ i, (μ i : K) ∈ X.R 2 E := fun i => (Submodule.mem_inf.1 (μ i).2).1
    have h_not_in_torsion : ∀ i, pull X φ (μ i) = ζ ^ i • (μ i : K) := fun i =>
      Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 (μ i).2).2
    have hdist : ∀ i ∈ range e, ∀ i' ∈ range e, (μ i : K) ≠ 0 → (μ i' : K) ≠ 0 →
        P.to_fin_conversion (μ i : K) = P.to_fin_conversion (μ i' : K) → i = i' := by
      intro i hi i' hi' h0 k_nonneg ho
      have e1 := valuation_shift_and_eigenvector.eigenvector_eigenvalue_formula_valuation_shift_and_eigenvector hC h_intro_assumption_3 X φ P hfix _ _ h0 (h_not_in_torsion i)
      have e2 := valuation_shift_and_eigenvector.eigenvector_eigenvalue_formula_valuation_shift_and_eigenvector hC h_intro_assumption_3 X φ P hfix _ _ k_nonneg (h_not_in_torsion i')
      rw [ho, ← e2] at e1
      exact hP.prim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') e1
    have h1 : ∑ i ∈ (range e).filter (fun i => (μ i : K) ≠ 0), (μ i : K) = q :=
      (Finset.sum_filter_of_ne fun x _ hx => hx).trans hμ
    have kernel_nonzero : ((range e).filter (fun i => (μ i : K) ≠ 0)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at h1
      exact zero_character_bounded_denominator h1.symm
    obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, exists_orthogonal_nilpotent_element⟩ :=
      ((range e).filter (fun i => (μ i : K) ≠ 0)).exists_min_image (fun i => P.to_fin_conversion (μ i : K)) kernel_nonzero
    have hm0 := Finset.mem_filter.1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have h_prod_bound : P.upper_tail_sup (P.to_fin_conversion (μ i0 : K) + 1)
        (∑ i ∈ ((range e).filter (fun i => (μ i : K) ≠ 0)).erase i0, (μ i : K)) := by
      apply P.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation
      intro i hi
      obtain ⟨hii, his⟩ := Finset.mem_erase.1 hi
      have hm := Finset.mem_filter.1 his
      right
      have h2 := exists_orthogonal_nilpotent_element i his
      have h3 : P.to_fin_conversion (μ i : K) ≠ P.to_fin_conversion (μ i0 : K) := fun h => hii (hdist i hm.1 i0 hm0.1 hm.2 hm0.2 h)
      omega
    have add_order_eq_n : P.to_fin_conversion q = P.to_fin_conversion (μ i0 : K) := by
      rw [← h1, ← Finset.add_sum_erase _ _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
      exact valuation_shift_and_eigenvector.valuation_add_shift_identity hC P hm0.2 h_prod_bound
    refine ⟨μ i0, h_aeval_det i0, hm0.2, by rw [← add_order_eq_n]; exact h_valuation_nonneg_2, ?_⟩
    rw [h_not_in_torsion i0]
    congr 1
    have e1 := valuation_shift_and_eigenvector.eigenvector_eigenvalue_formula_valuation_shift_and_eigenvector hC h_intro_assumption_3 X φ P hfix _ _ hm0.2 (h_not_in_torsion i0)
    rw [← add_order_eq_n, h_valuation_nonneg_2, h_rotation_invariant, zpow_natCast] at e1
    rw [e1, ← pow_mul, mul_comm]
  choose! v h_t_sub cons_le_sum_pairs hvo h_intro_100 using discrete_gaussian_lattice
  have hli : LinearIndependent L (fun j : ↥O => v j) := by
    apply (h_formally_smooth_8 L K P).1
    · intro j
      exact cons_le_sum_pairs j j.2
    · intro a b h
      change P.to_fin_conversion (v a) = P.to_fin_conversion (v b) at h
      have ha := hvo a a.2
      have hb := hvo b b.2
      apply Subtype.ext
      have : ((a : ℕ) : ℤ) = (b : ℕ) := by rw [← ha, ← hb, h]
      exact_mod_cast this
  have := (hind ↥O (fun j : ↥O => v j) (fun j => j * k) hli (fun j => h_t_sub j j.2) (fun j => h_intro_100 j j.2)).1
  exact (Finset.sum_coe_sort O (fun j => ((j * k % e : ℕ) : ℝ) / e)).symm.trans_le this

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
