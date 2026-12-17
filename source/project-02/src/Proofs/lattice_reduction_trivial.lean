import Proofs.valuation_subspace_map
import Proofs.pushforward_finsupp
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical NNReal

theorem trivial_equality_lattice_reduction_core : prop_p_lattice_reduction_core := by
  intro cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 rr co nat_literal_bound rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn x hx
  obtain ⟨derivation_pair_in_closure, -, -, -, -, of_target⟩ := rc L Ω F t ht hg X b S M hM x hx
  have hE : ∀ (j : ℤ) y, Finsupp.single x j y ≠ 0 → M.sp y ∉ S.count_in_N := fun j y hy => by
    rwa [(Finsupp.single_apply_ne_zero.1 hy).1]
  have galois_topology_filter : ∀ (j : ℤ), ∀ q ∈ X.R n (Finsupp.single x j), (∀ i, M.minimal_bound_implies_main X n i q ≤ 1) → ∀ i, _ := fun j q hq frame_derivative_formula =>
    of_target n q (frame_derivative_formula _) fun y hy _ => by simpa [Finsupp.single_eq_of_ne hy] using (frame_R_characterization cl).1 hq y
  have g2 : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
  have restrict_to_left_component := fun (j : ℤ) (hj : 0 ≤ j) =>
    have h0 : ∀ i, 0 ≤ (M.push (Finsupp.single x j) i).degree_2 := fun i => by
      rw [push_component_sum, Finsupp.sum_single_index (by simp)]
      split_ifs <;> omega
    push_rank_formula cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 rr ht hg hM n (Finsupp.single x j) {i | S.d i = 0} (hE j) (fun i hi => ⟨hi, (hB.1 i).2 hi, h0 i⟩)
      (fun β hβ h => ((hB.2 β hβ).1 h).ne')
      (fun i hi => add_pos_of_pos_of_nonneg (mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)) (h0 i))
      (add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (by simpa [divisor_data.degree_2] using hj))
  have top : ∀ j : ℕ, ∃ q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)), (∀ i, M.minimal_bound_implies_main X n i q ≤ 1) ∧
      dual_coefficient_map X n (reduced_coordinate M x) x (neg_index_shift j) q = 1 := fun j => by
    obtain ⟨d0, -⟩ := restrict_to_left_component j (by omega)
    obtain ⟨d1, on⟩ := restrict_to_left_component (j + 1) (by omega)
    simp only [divisor_data.degree_2, Finsupp.sum_single_index] at d0 d1
    have : Module.Finite L (S.poly_degree_bound_structure n (M.push (Finsupp.single x j))) := finite_of_finrank_pos (by
      have := mul_pos (show 0 < 2 * n - 1 by omega) (show (0 : ℤ) < genus_2 Ω F - 1 by omega)
      omega)
    obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun h : S.poly_degree_bound_structure n (M.push (Finsupp.single x ((j : ℤ) + 1))) ≤
        S.poly_degree_bound_structure n (M.push (Finsupp.single x j)) => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨q, hq, frame_derivative_formula, rfl⟩ := on y hy
    have c1 := (galois_topology_filter _ q hq frame_derivative_formula (neg_index_shift j)).valuation_nonzero_unit fun h0 => hy' (by
      obtain ⟨s1, s2⟩ := ((convolution_shift_identity_witt_vector_measure.skel L S).2.2.2.2.2.1 n _ _ fun β hβ => push_vanishes_on_complement M (hE _) hβ).1 hy
      refine Submodule.subset_span ⟨fun i => (frame_R_characterization cl).2 fun P => ?_, s2⟩
      have main_theorem_chain_2_main_implication_chains := (frame_R_characterization cl).1 (s1 i) P
      rw [Finsupp.add_apply, push_single_formula, push_single_eval _ ⟨i, P⟩] at main_theorem_chain_2_main_implication_chains ⊢
      split_ifs at main_theorem_chain_2_main_implication_chains ⊢ with e
      · have total_scale := (hM.par (M.sp x)).2.1
        rw [e] at total_scale h0 hx
        rw [Finsupp.smul_apply, (convolution_shift_identity_witt_vector_measure.skel L S).2.1, if_neg hx, smul_zero, zero_add, valuation_coefficient_vanishing_iff _ co total_scale] at main_theorem_chain_2_main_implication_chains ⊢
        intro l hl
        exact (lt_or_eq_of_le (show l ≤ neg_index_shift j by rw [neg_index_shift]; omega)).elim (main_theorem_chain_2_main_implication_chains l) fun h => h ▸ h0
      · exact main_theorem_chain_2_main_implication_chains)
    refine ⟨(dual_coefficient_map X n (reduced_coordinate M x) x (neg_index_shift j) q)⁻¹ • q, Submodule.smul_mem _ _ hq, fun i => ?_, ?_⟩
    · simpa [norm_smul_eq_mul hM, c1] using frame_derivative_formula i
    · rw [← linear_map_apply_eq_eval_scaled_polynomial X co derivation_pair_in_closure n _ (_ • q), map_smul, linear_map_apply_eq_eval_scaled_polynomial, smul_eq_mul, inv_mul_cancel₀ fun h => by simp [h] at c1]
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)) ∧ (∀ i, M.minimal_bound_implies_main X n i q ≤ 1) ∧
      ∀ i, dual_coefficient_map X n (reduced_coordinate M x) x (neg_index_shift i) q = if i = j then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 eval_one_neg_three_sum_twelve using ih
    obtain ⟨q, hq, frame_derivative_formula, h1⟩ := top j
    refine ⟨q - ∑ l ∈ Finset.range j, dual_coefficient_map X n (reduced_coordinate M x) x (neg_index_shift l) q • e l, sub_mem hq (Submodule.sum_mem _
      fun l hl => Submodule.smul_mem _ _ (R_monotone_in_subspace X cl n (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl)))),
      fun i => (norm_sub_le_one_and_val_sub hM (frame_derivative_formula i) (norm_finset_sum_le_one_and_val_sum hM _ fun l hl =>
        norm_smul_le_one_and_val_eq hM (galois_topology_filter _ q hq frame_derivative_formula _) (e2 l (by simpa using hl) i)).1).1, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · rw [← linear_map_apply_eq_eval_scaled_polynomial X co derivation_pair_in_closure, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, linear_map_apply_eq_eval_scaled_polynomial, eval_one_neg_three_sum_twelve l (by simpa using hl)], linear_map_apply_eq_eval_scaled_polynomial]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [h1]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero]
        exact (valuation_coefficient_vanishing_iff X co derivation_pair_in_closure n _ q).1 ((frame_R_characterization cl).1 hq x) _ (by rw [Finsupp.single_eq_same, neg_index_shift]; omega)
  choose e e1 e2 eval_one_neg_three_sum_twelve using ex
  refine ⟨e, fun j => ⟨e1 j, eval_one_neg_three_sum_twelve j⟩, e2, fun j => ⟨?_, fun i => (galois_topology_filter _ _ (e1 j) (e2 j) _).unique_2 ?_⟩⟩
  · rw [← push_single_formula]
    exact ((instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.2 n _ (hE _)).1 _ (e1 j) (e2 j)
  · rw [eval_one_neg_three_sum_twelve]
    split_ifs <;> simp [witt_congruence_pair]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
