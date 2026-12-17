import Proofs.endomorphism_coeff_recurrence

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

theorem sum_ico_split.sum_Ico_split {k : Type} [Field k] (N : ℕ) (φ : ℤ → k) (M : ℕ) :
    ∑ l ∈ Finset.Ico (-(M : ℤ)) N, φ l = ∑ i ∈ Finset.range M, φ (neg_index_shift i) + ∑ l ∈ Finset.range N, φ l := by
  rw [← Finset.Ico_union_Ico_eq_Ico (b := 0) (by omega) (by omega), Finset.sum_union
    (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
  congr 1
  · refine (Finset.sum_nbij neg_index_shift (fun i => by simp [neg_index_shift]; omega) (fun i _ j _ => by simp [neg_index_shift])
      (fun l hl => ⟨(-l - 1).toNat, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp [neg_index_shift] at hl ⊢ <;> omega
  · refine (Finset.sum_nbij Nat.cast (fun i => by simp) (fun i _ j _ => by simp)
      (fun l hl => ⟨l.toNat, ?_, ?_⟩) fun _ _ => rfl).symm <;> simp at hl ⊢ <;> omega

theorem opaque_trace_graded_implication : trace_to_commutator_formula_implication := by
  intro fl scaling_factor_existence interleaved_element_construction k A B _ _ _ Y s T T' D N hs hT hT'
  obtain ⟨low, add, convolution_identity_D⟩ := interleaved_element_construction k A B Y
  have out : ∀ {U}, Y.bounded_shift_condition U D N → ∀ y ∉ D ×ˢ Finset.range N, ∀ f, Y.G y.1 0 f → Y.c y.1 (neg_index_shift y.2) (U f) = 0 :=
    fun hU y hy f hf => by
      by_cases c : y.1 ∈ D
      · exact hU.1 _ _ _ hf _ (by simp [c] at hy; rw [neg_index_shift]; omega)
      · exact hU.2 _ c _ hf _ (by rw [neg_index_shift]; omega)
  have fin : ∀ {U}, Y.bounded_shift_condition U D N → finite_range_endomorphism (Y.q_cross_term ∘ₗ U - Y.component_eval_map U ∘ₗ Y.q_cross_term) := fun {U} hU =>
    have : Module.Finite k (Finsupp.supported k k (↑(D ×ˢ Finset.range N) : Set (B × ℕ))) :=
      .equiv (Finsupp.supportedEquivFinsupp _).symm
    Submodule.finiteDimensional_of_le (S₂ := Finsupp.supported k k ↑(D ×ˢ Finset.range N)) (by
      rintro _ ⟨f, rfl⟩
      exact (Finsupp.mem_supported' _ _).2 fun y hy => sub_eq_zero.2 ((convolution_identity_D U D N hU).2.2.2 f _ _ (out hU y hy)))
  obtain ⟨r1, r2, real_inequality_convexity, -⟩ := scaling_factor_existence k A _ Y.q_cross_term s T T' _ _ hs (fin hT) (fin hT')
  refine ⟨by rw [zeta_function_structure.power_ring_hom, add, real_inequality_convexity]; rfl, ?_⟩
  have one : ∀ (U : End k A) x y,
      Y.component_eval_map U (.single x 1) y = if y.1 = x.1 then Y.m U x.1 (neg_index_shift y.2) (neg_index_shift x.2) else 0 := fun U x y => by
    rw [zeta_function_structure.component_eval_map, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply]
    split_ifs with h
    exacts [by rw [zeta_function_structure.dual_basis_finsupp_eval, h, zeta_function_structure.m], rfl]
  have two : ∀ {U U'}, Y.bounded_shift_condition U D N → ∀ x y, Y.component_eval_map U (Y.component_eval_map U' (.single x 1)) y = Y.component_eval_map (U * U') (.single x 1) y -
      if y.1 = x.1 then ∑ l ∈ Finset.range N, Y.m U x.1 (neg_index_shift y.2) l * Y.m U' x.1 l (neg_index_shift x.2) else 0 := by
    intro U U' hU x y
    obtain ⟨i, hi⟩ := low x.1 (U' (Y.t x.1 (neg_index_shift x.2)))
    have e : Y.component_eval_map U' (.single x 1) =
        ∑ l ∈ Finset.range i.natAbs, Y.m U' x.1 (neg_index_shift l) (neg_index_shift x.2) • Finsupp.single (x.1, l) 1 := by
      ext ⟨β, j⟩
      simp only [one, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, Prod.mk.injEq, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      by_cases c : β = x.1
      · simp only [c, true_and, Finset.sum_ite_eq', Finset.mem_range, if_true]
        split_ifs with h
        exacts [rfl, hi _ (by rw [neg_index_shift]; omega)]
      · simp [c, Ne.symm c]
    rw [e, map_sum, Finsupp.finsetSum_apply, one]
    simp only [map_smul, Finsupp.smul_apply, one, smul_eq_mul]
    split_ifs with h
    · have := hU.transition_sum_vanishes (j := neg_index_shift y.2) (lo := -(i.natAbs : ℕ)) (hi := N) (fun l hl => hi l (by omega))
        (by rw [neg_index_shift]; omega)
      rw [sum_ico_split.sum_Ico_split] at this
      exact eq_sub_of_add_eq ((congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)).trans this.symm)
    · simp
  have sub : Y.component_eval_map (T * T' - T' * T) = Y.component_eval_map (T * T') - Y.component_eval_map (T' * T) := by
    rw [eq_sub_iff_add_eq, ← add, sub_add_cancel]
  have transition_coefficient_transition_coefficients : ∀ x y, (Y.component_eval_map T * Y.component_eval_map T' - Y.component_eval_map T' * Y.component_eval_map T - Y.component_eval_map (T * T' - T' * T)) (.single x 1) y =
      if y.1 = x.1 then ∑ l ∈ Finset.range N, (Y.m T' x.1 (neg_index_shift y.2) l * Y.m T x.1 l (neg_index_shift x.2) -
        Y.m T x.1 (neg_index_shift y.2) l * Y.m T' x.1 l (neg_index_shift x.2)) else 0 := fun x y => by
    simp only [sub, LinearMap.sub_apply, End.mul_apply, Finsupp.sub_apply, two hT, two hT', Finset.sum_sub_distrib]
    split_ifs <;> ring
  obtain ⟨f1, f2⟩ := (fl k A A).2.2.2.2.2 _ (D ×ˢ Finset.range N)
    (Y.component_eval_map T * Y.component_eval_map T' - Y.component_eval_map T' * Y.component_eval_map T - Y.component_eval_map (T * T' - T' * T)) fun v y hy => by
      by_contra c
      refine Finsupp.mem_support_iff.1 hy ?_
      clear hy
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v w h h' => rw [map_add, Finsupp.add_apply, h, h', add_zero]
      | single x a =>
        rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, transition_coefficient_transition_coefficients]
        split_ifs with h
        · have g : ∀ l : ℕ, Y.G y.1 0 (Y.t y.1 l) := fun l j hj => by rw [Y.dual, if_neg (by omega)]
          simp [← h, zeta_function_structure.m, out hT y c _ (g _), out hT' y c _ (g _)]
        · simp
  rw [zeta_function_structure.power_ring_hom, (scaling_factor_existence k A _ Y.q_cross_term s _ _ _ _ hs r2 r2).2.2.2 _ f1, r1, zero_add, f2, Finset.sum_product]
  simp only [transition_coefficient_transition_coefficients, if_true]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
