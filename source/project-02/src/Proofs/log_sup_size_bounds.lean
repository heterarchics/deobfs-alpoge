import Proofs.indicator_degree_filtration

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.schneider_transcendence_height

open reduced_basis_valuation lattice_reduction_core Height derivation_extension_lattice_reduction IntermediateField Module
open scoped Classical NNReal

namespace log_sup_size_bounds

variable {L Ω K : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem log_sup_eq_max_log {x y : ℝ≥0} (hx : 1 ≤ x) (hy : 1 ≤ y) : Real.log (x ⊔ y : ℝ≥0) = max (Real.log x) (Real.log y) := by
  have h : ∀ {x y : ℝ≥0}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun h1 h2 =>
    Real.log_le_log (by exact_mod_cast one_pos.trans_le h1) (by exact_mod_cast h2)
  rcases le_total x y with e | e
  · rw [sup_eq_right.2 e, max_eq_right (h hx e)]
  · rw [sup_eq_left.2 e, max_eq_left (h hy e)]

theorem log_one_sup_equals_max_zero_neg_cubed_bound (x : ℝ≥0) : Real.log (1 ⊔ x : ℝ≥0) = max 0 (-neg_log x) := by
  rw [neg_log, neg_neg]
  rcases le_total 1 x with e | e
  · rw [log_sup_eq_max_log le_rfl e]; simp
  · rw [sup_eq_left.2 e, max_eq_left (Real.log_nonpos x.coe_nonneg (by exact_mod_cast e))]; simp

theorem size_one_eq_one (v : K → ℝ≥0) (a : K) : size v {a} = 1 ⊔ v a := by simp [size]

theorem integrability_of_log_one_sup_on_function_space (hM : integral_valuation_structure L t) (a : Ω) : finite_dg_structure fun b : ring_hom_data L t => Real.log (1 ⊔ b.1 a : ℝ≥0) := by
  simp only [log_one_sup_equals_max_zero_neg_cubed_bound]
  by_cases h : a = 0
  · simpa [h, valuation_zero_eq_zero_reduced_basis_valuation, Pi.zero_def] using zero_satisfies_reduced_basis_valuation (L := L) (t := t)
  · exact hM.map₂ (fun x _ => max 0 (-x)) _ _ (by simp) (hM.product a h).1 (hM.product a h).1

theorem valid_frame_to_embedding (hM : integral_valuation_structure L t) (i : K → Ω) (A : Finset K) :
    (finite_dg_structure fun b : ring_hom_data L t => Real.log (size (fun a => b.1 (i a)) A)) ∧
      ∀ b : ring_hom_data L t, Real.log (size (fun a => b.1 (i a)) A) ≤ ∑ a ∈ A, Real.log (1 ⊔ b.1 (i a) : ℝ≥0) := by
  induction A using Finset.induction_on with
  | empty => simpa [size, Pi.zero_def] using zero_satisfies_reduced_basis_valuation (L := L) (t := t)
  | insert a A ha ih =>
    have h1 : ∀ b : ring_hom_data L t, Real.log (size (fun a => b.1 (i a)) (insert a A)) =
        max (Real.log (1 ⊔ b.1 (i a) : ℝ≥0)) (Real.log (size (fun a => b.1 (i a)) A)) := fun b => by
      rw [← log_sup_eq_max_log le_sup_left (show 1 ≤ size _ A from le_sup_left), size, size, Finset.sup_insert,
        sup_sup_distrib_left]
    simp only [h1]
    refine ⟨hM.map₂ max _ _ (by simp) (integrability_of_log_one_sup_on_function_space hM _) ih.1, fun b => ?_⟩
    have h2 : ∀ x : ℝ≥0, 0 ≤ Real.log (1 ⊔ x : ℝ≥0) := fun x => log_one_sup_equals_max_zero_neg_cubed_bound x ▸ le_max_left _ _
    rw [Finset.sum_insert ha]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => h2 _)) (le_add_of_nonneg_of_le (h2 _) (ih.2 b))

end log_sup_size_bounds

open log_sup_size_bounds in
theorem implication_f_result : active_vertex_implies_height_subadditivity := by
  intro H L Ω K _ _ _ t ht i A
  have hM := H.combined_axioms.mean L Ω t ht
  obtain ⟨h1, h2⟩ := hM.integral_axioms_2.growth_bound_finset_sum hM.both A _ fun a _ => integrability_of_log_one_sup_on_function_space hM (i a)
  simp only [definable_field_height_frame.ht, size_one_eq_one, id]
  rw [← h2]
  exact hM.integral_axioms_2.mono hM.both (valid_frame_to_embedding hM i A).1 h1 fun b => by simpa only [Finset.sum_apply] using (valid_frame_to_embedding hM i A).2 b

end bounded_height_framework.definable_field_height_frame.schneider_transcendence_height
