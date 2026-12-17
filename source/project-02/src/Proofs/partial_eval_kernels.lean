import Mathlib

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.partial_evaluation_kernels

open MvPolynomial

variable {ι k : Type*} [Field k]

open scoped Classical in
def aeval_substitution_on_subset (p : ι → k) (S : Set ι) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => if i ∈ S then C (p i) else X i

theorem eval_comp_eval_subset (p : ι → k) {S T : Set ι}
    (h : S ⊆ T) : (aeval_substitution_on_subset p T).comp (aeval_substitution_on_subset p S) = aeval_substitution_on_subset p T := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ S
  · simp [aeval_substitution_on_subset, hi, h hi, MvPolynomial.algebraMap_eq]
  · simp [aeval_substitution_on_subset, hi]

theorem eval_ker_anti_mono_subset (p : ι → k) {S T : Set ι} (h : S ⊆ T) :
    RingHom.ker (aeval_substitution_on_subset p S) ≤ RingHom.ker (aeval_substitution_on_subset p T) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← eval_comp_eval_subset p h, AlgHom.comp_apply, hf, map_zero]

open scoped Classical in
theorem eval_var_sub_C_partial (p : ι → k) (S : Set ι) (i : ι) :
    aeval_substitution_on_subset p S (X i - C (p i)) = if i ∈ S then 0 else X i - C (p i) := by
  by_cases hi : i ∈ S <;> simp [aeval_substitution_on_subset, hi, MvPolynomial.algebraMap_eq]

theorem linear_polynomial_nonzero (c : k) (i : ι) : (X i - C c : MvPolynomial ι k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

theorem eval_univ_eq_eval (p : ι → k) (f : MvPolynomial ι k) :
    aeval_substitution_on_subset p Set.univ f = C (MvPolynomial.eval p f) := by
  have : aeval_substitution_on_subset p Set.univ = (Algebra.ofId k (MvPolynomial ι k)).comp (aeval p) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aeval_substitution_on_subset, MvPolynomial.algebraMap_eq]
  rw [this, AlgHom.comp_apply]
  simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]

theorem eval_ker_height_lower_bound [Fintype ι] (p : ι → k) :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval p)).height := by
  classical
  set e := Fintype.equivFin ι
  let S : ℕ → Set ι := fun j => {i | (e i : ℕ) < j}
  let Q : ℕ → PrimeSpectrum (MvPolynomial ι k) := fun j =>
    ⟨RingHom.ker (aeval_substitution_on_subset p (S j)), RingHom.ker_isPrime _⟩
  have hS : ∀ j, S j ⊆ S (j + 1) := fun j i hi => by
    simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega
  have reduce_polynomial_identity_to_S : ∀ j : Fin (Fintype.card ι), Q j < Q (j + 1) := by
    intro j
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (eval_ker_anti_mono_subset p (hS j)) fun heq => ?_
    have opaque_X_property_from_group_data : X (e.symm j) - C (p (e.symm j)) ∈ RingHom.ker (aeval_substitution_on_subset p (S (j + 1))) := by
      rw [RingHom.mem_ker, eval_var_sub_C_partial]
      simp [S]
    have hout : X (e.symm j) - C (p (e.symm j)) ∉ RingHom.ker (aeval_substitution_on_subset p (S j)) := by
      rw [RingHom.mem_ker, eval_var_sub_C_partial]
      simpa [S] using linear_polynomial_nonzero (p (e.symm j)) (e.symm j)
    exact hout (heq.ge opaque_X_property_from_group_data)
  let c : LTSeries (PrimeSpectrum (MvPolynomial ι k)) :=
    LTSeries.mk (Fintype.card ι) (fun j => Q j) (Fin.strictMono_iff_lt_succ.2 fun j => by
      simpa using reduce_polynomial_identity_to_S j)
  have hprime : (RingHom.ker (MvPolynomial.eval p)).IsPrime := RingHom.ker_isPrime _
  have hlast : c.last ≤ ⟨RingHom.ker (MvPolynomial.eval p), hprime⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    intro f hf
    have cover_by_balls_2 : S (Fintype.card ι) = Set.univ := Set.eq_univ_of_forall fun i => (e i).2
    have hf' : aeval_substitution_on_subset p (S (Fintype.card ι)) f = 0 := hf
    rw [cover_by_balls_2, eval_univ_eq_eval] at hf'
    rw [RingHom.mem_ker]
    simpa using hf'
  have := Order.length_le_height hlast
  rw [← PrimeSpectrum.height_eq_orderHeight] at this
  simpa [c] using this

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.partial_evaluation_kernels
