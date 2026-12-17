import Proofs.derivation_lattice_reduction

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : galois_frame_structure L} (M : reduction_problem_data Ω F S)

theorem push_eval_at_pair (E : divisor_data Ω F) (β : S.dependent_pair_type) :
    M.push E β.1 β.2 = E.sum fun x k => if M.sp x = β then k else 0 := by
  refine divisor_data.finite_support_sum_eval _ (((E.support.image M.sp).finite_toSet.preimage
    (sigma_mk_injective (β := fun i => valuation_subring_data_reduced_basis_valuation L (S.K i)) (i := β.1)).injOn).subset fun P hP => ?_) _
  obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, by by_contra h'; exact h (if_neg h')⟩)

theorem push_additive (E E' : divisor_data Ω F) : M.push (E + E') = M.push E + M.push E' := by
  funext i
  ext P
  rw [Pi.add_apply, Finsupp.add_apply, push_eval_at_pair M _ ⟨i, P⟩, push_eval_at_pair M _ ⟨i, P⟩, push_eval_at_pair M _ ⟨i, P⟩]
  exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp

theorem push_zero : M.push 0 = 0 := by simpa using push_additive M 0 0

theorem push_single_eval (γ β : S.dependent_pair_type) (j : ℤ) :
    (Pi.single γ.1 (Finsupp.single γ.2 j) : ∀ i, divisor_data L (S.K i)) β.1 β.2 = if γ = β then j else 0 := by
  obtain ⟨i, P⟩ := γ
  obtain ⟨i', P'⟩ := β
  by_cases h : i = i'
  · subst h
    simp [Finsupp.single_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg fun e => h (congrArg Sigma.fst e)]
    rfl

theorem push_single_formula (x : valuation_subring_data_reduced_basis_valuation Ω F) (j : ℤ) :
    M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j) := by
  funext i
  ext P
  rw [push_eval_at_pair M _ ⟨i, P⟩, push_single_eval _ ⟨i, P⟩, Finsupp.sum_single_index (by simp)]

theorem push_component_sum (E : divisor_data Ω F) (i : S.ι) :
    (M.push E i).degree_2 = E.sum fun x k => if (M.sp x).1 = i then k else 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp [push_zero, divisor_data.degree_2]
  | add E E' h h' =>
    rw [push_additive, Pi.add_apply, divisor_data.add_is_additive, h, h']
    exact (Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp).symm
  | single x j =>
    rw [push_single_formula, Finsupp.sum_single_index (by simp)]
    split_ifs with h
    · subst h
      simp [divisor_data.degree_2]
    · simp [Pi.single_eq_of_ne (Ne.symm h), divisor_data.degree_2]

theorem push_total_sum_eq (E : divisor_data Ω F) : ∑ i, (M.push E i).degree_2 = E.degree_2 := by
  simp only [push_component_sum, Finsupp.sum]
  rw [Finset.sum_comm]
  simp [divisor_data.degree_2, Finsupp.sum]

theorem push_vanishes_on_complement {E : divisor_data Ω F} (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.count_in_N) {β : S.dependent_pair_type} (hβ : β ∈ S.count_in_N) :
    M.push E β.1 β.2 = 0 := by
  rw [push_eval_at_pair]
  exact Finset.sum_eq_zero fun x hx => if_neg fun h : M.sp x = β => hE x (Finsupp.mem_support_iff.1 hx) (h ▸ hβ)

theorem finsupp_sum_filter {α : Type} (D : Finset α) (m : ℤ) (p : α → Prop) [DecidablePred p] :
    ((∑ x ∈ D, Finsupp.single x m).sum fun x k => if p x then k else 0) = ∑ x ∈ D, if p x then m else 0 := by
  rw [Finsupp.sum_of_support_subset _ (s := D) _ _ (by simp)]
  · exact Finset.sum_congr rfl fun x hx => by rw [evaluation_of_finite_sum_of_singles, if_pos hx]
  · intro x hx
    by_contra h
    exact Finsupp.mem_support_iff.1 hx (by rw [evaluation_of_finite_sum_of_singles, if_neg h])

theorem push_sum_singles_eval {D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)} (hD : Set.InjOn M.sp D) (m : ℤ) (β : S.dependent_pair_type) :
    M.push (∑ x ∈ D, Finsupp.single x m) β.1 β.2 = if β ∈ D.image M.sp then m else 0 := by
  rw [push_eval_at_pair, finsupp_sum_filter D m fun x => M.sp x = β, ← Finset.sum_image (f := fun γ => if γ = β then m else 0) hD]
  simp

variable [Algebra L Ω] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω} {X : Frame Ω F} {b : ring_hom_data L t} {M}

theorem push_rank_formula (cl : conjecture_bundle_reduced_basis_valuation) (convolution_shift_identity_witt_vector_measure : main_structure_reduced_basis_valuation) (instance_schmidt_bass_valuation_theory_3 : differential_operator_structure) (rr : finite_rank_formula) (ht : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F)
    (hM : full_reduction_structure_axioms X b.1 M) (n : ℤ) (E : divisor_data Ω F) (T : Set S.ι) (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.count_in_N)
    (h1 : ∀ i ∈ T, S.d i = 0 ∧ genus_2 L (S.K i) = 0 ∧ 0 ≤ (M.push E i).degree_2)
    (h2 : ∀ β ∈ S.count_in_N, β.1 ∈ T → (S.H_dominates_image β).1 ∉ T) (h3 : ∀ i ∉ T, 0 < (n - 1) * S.d i + (M.push E i).degree_2)
    (h4 : 0 < (n - 1) * (2 * genus_2 Ω F - 2) + E.degree_2) :
    (finrank L (S.poly_degree_bound_structure n (M.push E)) : ℤ) = (2 * n - 1) * (genus_2 Ω F - 1) + E.degree_2 ∧
      ∀ y ∈ S.poly_degree_bound_structure n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.minimal_bound_implies_main X n i q ≤ 1) ∧ M.scaled_reduction X n q = y := by
  have e1 := (rr L S n _ T (fun β hβ => push_vanishes_on_complement M hE hβ) h1 h2 h3).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, push_total_sum_eq,
    convolution_shift_identity_witt_vector_measure.degree L Ω F t ht X b S M hM.pre] at e1
  have e2 : (n • X.K + E).degree_2 = n * (2 * genus_2 Ω F - 2) + E.degree_2 := by
    rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, cl.rank_formula_3]
  have eval_one_neg_three_sum_twelve := cl.finrank_degree Ω F (n • X.K + E) (by linarith)
  refine ⟨by linarith, ((instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.2 n E hE).2 ?_⟩
  zify
  rw [Frame.R]
  linarith

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
