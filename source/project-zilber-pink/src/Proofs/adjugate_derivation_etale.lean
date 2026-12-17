module
public import Proofs.derivation_etale_smoothness
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace derivation_lift_etale_smooth

variable {k H ι : Type*} [Field k] [CommRing H] [Algebra k H] [Fintype ι] [DecidableEq ι]

private noncomputable def adjugate_derivation_combination_derivation_lift_etale_smooth (d : ι → Derivation k H H) (M : Matrix ι ι H) (w : H)
    (i : ι) : Derivation k H H :=
  w • ∑ a, M.adjugate i a • d a

private theorem adjugate_derivation_eval (d : ι → Derivation k H H) (M : Matrix ι ι H) (w : H)
    (i : ι) (y : H) :
    adjugate_derivation_combination_derivation_lift_etale_smooth d M w i y = w * M.adjugate.mulVec (fun a ↦ d a y) i := by
  simp [adjugate_derivation_combination_derivation_lift_etale_smooth, Matrix.mulVec, dotProduct, Derivation.smul_apply]

theorem exists_dual_derivations_derivation_lift_etale_smooth (s : Set H) (x : ι → Algebra.adjoin k s)
    (d : ι → Derivation k H H) (w : H) (hw : w ∈ Algebra.adjoin k s)
    (differentiability_of_matrix_determinant : w * (Matrix.of fun a j ↦ d a (x j)).det = 1)
    (hs : ∀ y ∈ s, ∀ i, ((Matrix.of fun a j ↦ d a (x j)).updateCol i fun a ↦ d a y).det ∈
      Algebra.adjoin k s) :
    ∃ E : ι → Derivation k (Algebra.adjoin k s) (Algebra.adjoin k s),
      ∀ i j, E i (x j) = if i = j then 1 else 0 := by
  set M : Matrix ι ι H := Matrix.of fun a j ↦ d a (x j)
  have hmaps : ∀ i, ∀ y ∈ Algebra.adjoin k s,
      adjugate_derivation_combination_derivation_lift_etale_smooth d M w i y ∈ Algebra.adjoin k s := by
    intro i y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [adjugate_derivation_eval, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
      exact Subalgebra.mul_mem _ hw (hs y hy i)
    | algebraMap r => rw [Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul a b ha' hb' ha hb =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha' hb) (Subalgebra.mul_mem _ hb' ha)
  let E : ι → Derivation k (Algebra.adjoin k s) (Algebra.adjoin k s) := fun i ↦ Derivation.mk'
    { toFun := fun c ↦ ⟨adjugate_derivation_combination_derivation_lift_etale_smooth d M w i c, hmaps i c c.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun r a ↦ Subtype.ext ((adjugate_derivation_combination_derivation_lift_etale_smooth d M w i).map_smul r a) }
    fun a b ↦ Subtype.ext (by simp [Derivation.leibniz])
  refine ⟨E, fun i j ↦ Subtype.ext ?_⟩
  change adjugate_derivation_combination_derivation_lift_etale_smooth d M w i (x j) = ((if i = j then 1 else 0 : Algebra.adjoin k s) : H)
  have hcol : M.adjugate.mulVec (fun a ↦ d a (x j)) i = (M.adjugate * M) i j := rfl
  rw [adjugate_derivation_eval, hcol, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp [differentiability_of_matrix_determinant]

theorem aeval_is_etale_derivation_lift_etale_smooth_3 [CharZero k] [IsDomain H] (s : Set H) (hfin : s.Finite)
    (x : ι → Algebra.adjoin k s)
    (d : ι → Derivation k H H) (w : H) (hw : w ∈ Algebra.adjoin k s)
    (differentiability_of_matrix_determinant : w * (Matrix.of fun a j ↦ d a (x j)).det = 1)
    (hs : ∀ y ∈ s, ∀ i, ((Matrix.of fun a j ↦ d a (x j)).updateCol i fun a ↦ d a y).det ∈
      Algebra.adjoin k s)
    (pred_trace : Algebra.trdeg k (Algebra.adjoin k s) ≤ Fintype.card ι) :
    (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] Algebra.adjoin k s).toRingHom.Etale := by
  obtain ⟨E, hE⟩ := exists_dual_derivations_derivation_lift_etale_smooth s x d w hw differentiability_of_matrix_determinant hs
  have : Algebra.FiniteType k (Algebra.adjoin k s) := Algebra.FiniteType.adjoin_of_finite hfin
  have hbasis := (derivations_imply_algebraic_independence_derivation_lift_etale_smooth x E hE)
    |>.isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by rw [Cardinal.mk_fintype]; simpa using pred_trace)
  exact aeval_is_etale_derivation_lift_etale_smooth_2 x E hE hbasis.isAlgebraic

end derivation_lift_etale_smooth
