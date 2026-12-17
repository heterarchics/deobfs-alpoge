import Proofs.derivation_lattice_reduction

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} {b : ring_hom_data L t}
  {c c' : Ω} {l l' : L}

theorem valuation_map_algebra_map (l : L) : witt_congruence_pair b.1 (algebraMap L Ω l) l := by simp [witt_congruence_pair]

theorem valuation_map_integer (m : ℤ) : witt_congruence_pair b.1 (m : Ω) (m : L) := by simp [witt_congruence_pair]

theorem witt_congruence_pair.le (h : witt_congruence_pair b.1 c l) : b.1 c ≤ 1 := by
  simpa using b.1.map_add_le (le_of_lt h) (b.b_algebraMap_le_one l)

theorem witt_congruence_pair.add (h : witt_congruence_pair b.1 c l) (h' : witt_congruence_pair b.1 c' l') : witt_congruence_pair b.1 (c + c') (l + l') := by
  convert b.1.map_add_lt h h' using 1
  rw [witt_congruence_pair, map_add, add_sub_add_comm]

theorem witt_congruence_pair.sub_2 (h : witt_congruence_pair b.1 c l) (h' : witt_congruence_pair b.1 c' l') : witt_congruence_pair b.1 (c - c') (l - l') := by
  convert b.1.map_sub_lt h h' using 1
  rw [witt_congruence_pair, (algebraMap L Ω).map_sub, sub_sub_sub_comm]

theorem witt_congruence_pair.mul (h : witt_congruence_pair b.1 c l) (h' : witt_congruence_pair b.1 c' l') : witt_congruence_pair b.1 (c * c') (l * l') := by
  have e : c * c' - algebraMap L Ω (l * l') =
      c * (c' - algebraMap L Ω l') + algebraMap L Ω l' * (c - algebraMap L Ω l) := by
    rw [map_mul]
    ring
  rw [witt_congruence_pair, e]
  refine b.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right h.le (by simp) h'
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.b_algebraMap_le_one _) (by simp) h

theorem witt_congruence_pair.unique_2 (h : witt_congruence_pair b.1 c l) (h' : witt_congruence_pair b.1 c l') : l = l' := by
  by_contra e
  have := h.sub_2 h'
  rw [witt_congruence_pair, sub_self, zero_sub, Valuation.map_neg, b.b_algebraMap_ne_zero (sub_ne_zero.2 e)] at this
  exact lt_irrefl _ this

theorem witt_congruence_pair.valuation_nonzero_unit (h : witt_congruence_pair b.1 c l) (hl : l ≠ 0) : b.1 c = 1 :=
  h.le.antisymm (not_lt.1 fun e => hl (h.unique_2 (by simpa [witt_congruence_pair] using e)))

theorem valuation_finset_sum_lattice_reduction_core {κ : Type} (s : Finset κ) {f : κ → Ω} {g : κ → L} (h : ∀ x ∈ s, witt_congruence_pair b.1 (f x) (g x)) :
    witt_congruence_pair b.1 (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [witt_congruence_pair, map_sum, ← Finset.sum_sub_distrib]
  exact b.1.map_sum_lt one_ne_zero h

variable {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {X : Frame Ω F} (hM : full_reduction_structure_axioms X b.1 M) {n : ℤ} {i : S.ι} {q q' : F}
include hM

theorem valuation_smul_module {f : F} (h : witt_congruence_pair b.1 c l) (hf : M.v i f ≤ 1) :
    M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f := by
  refine ⟨by rw [hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction]; exact mul_le_one' h.le hf, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, hM.cast_zmod_mul i _ _ (by rw [hM.ext]; exact h.le) hf,
    hM.tocompatible_valuation_axioms.red_algebraMap_omega (b.b_algebraMap_le_one l) h]

theorem norm_smul_eq_mul (c : Ω) (q : F) : M.minimal_bound_implies_main X n i (c • q) = b.1 c * M.minimal_bound_implies_main X n i q := by
  rw [reduction_problem_data.minimal_bound_implies_main, smul_div_assoc, hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction, reduction_problem_data.minimal_bound_implies_main]

theorem norm_smul_le_one_and_val_eq (h : witt_congruence_pair b.1 c l) (hq : M.minimal_bound_implies_main X n i q ≤ 1) :
    M.minimal_bound_implies_main X n i (c • q) ≤ 1 ∧ M.scaled_reduction X n (c • q) i = l • M.scaled_reduction X n q i := by
  simpa only [reduction_problem_data.minimal_bound_implies_main, reduction_problem_data.scaled_reduction, smul_div_assoc] using valuation_smul_module hM h hq

theorem norm_add_le_one_and_val_add (hq : M.minimal_bound_implies_main X n i q ≤ 1) (hq' : M.minimal_bound_implies_main X n i q' ≤ 1) :
    M.minimal_bound_implies_main X n i (q + q') ≤ 1 ∧ M.scaled_reduction X n (q + q') i = M.scaled_reduction X n q i + M.scaled_reduction X n q' i := by
  simp only [reduction_problem_data.minimal_bound_implies_main, reduction_problem_data.scaled_reduction, add_div] at *
  exact ⟨(M.v i).map_add_le hq hq', hM.cast_zmod_add i _ _ hq hq'⟩

theorem norm_sub_le_one_and_val_sub (hq : M.minimal_bound_implies_main X n i q ≤ 1) (hq' : M.minimal_bound_implies_main X n i q' ≤ 1) :
    M.minimal_bound_implies_main X n i (q - q') ≤ 1 ∧ M.scaled_reduction X n (q - q') i = M.scaled_reduction X n q i - M.scaled_reduction X n q' i := by
  simp only [reduction_problem_data.minimal_bound_implies_main, reduction_problem_data.scaled_reduction, sub_div] at *
  exact ⟨(M.v i).map_sub_le hq hq', hM.tocompatible_valuation_axioms.red_sub hq hq'⟩

theorem norm_finset_sum_le_one_and_val_sum {κ : Type} (s : Finset κ) {f : κ → F} {g : κ → S.K i}
    (h : ∀ x ∈ s, M.minimal_bound_implies_main X n i (f x) ≤ 1 ∧ M.scaled_reduction X n (f x) i = g x) :
    M.minimal_bound_implies_main X n i (∑ x ∈ s, f x) ≤ 1 ∧ M.scaled_reduction X n (∑ x ∈ s, f x) i = ∑ x ∈ s, g x := by
  simp only [reduction_problem_data.minimal_bound_implies_main, reduction_problem_data.scaled_reduction, Finset.sum_div] at *
  have := hM.tocompatible_valuation_axioms.red_sum_integral s _ fun x hx => (h x hx).1
  exact ⟨this.2, this.1.trans (Finset.sum_congr rfl fun x hx => (h x hx).2)⟩

omit hM in
theorem orthonormal_basis_norm_bound {V : Type} [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (h : orthogonal_basis b ν e) : (∀ j, ν (e j) = 1) ∧ ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := by
  have h2 : ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := fun a j => by
    rw [h a]
    exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  refine ⟨fun j => le_antisymm ?_ (by simpa [Pi.single_apply] using h2 (Pi.single j 1) j), h2⟩
  have := h (Pi.single j 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  exact Finset.sup_le fun i _ => by split_ifs <;> simp

theorem frame_sup_bound [alg_closed_char_zero_with_transcendental_ext Ω F] (instance_schmidt_bass_valuation_theory_3 : differential_operator_structure) (ht : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) (hn : 1 ≤ n)
    (hq : q ∈ X.R n 0) (s : ℝ≥0) : frame_sup_norm_reduced_basis_valuation X n b.1 q ≤ s ↔ ∀ i, M.minimal_bound_implies_main X n i q ≤ s := by
  simp [(instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.1 n hn q hq]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
