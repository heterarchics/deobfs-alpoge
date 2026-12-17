import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace snoc_presentation_ideal_kernel

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

noncomputable def aeval_snoc_eval (q : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1 + 1)) A →ₐ[A] MvPolynomial (Fin (n + 1)) A :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) A) MvPolynomial.X q)

theorem aeval_snoc_rename_castSucc_id (q : MvPolynomial (Fin (n + 1)) A) (s : MvPolynomial (Fin (n + 1)) A) :
    aeval_snoc_eval q (rename Fin.castSucc s) = s := by
  rw [aeval_snoc_eval, aeval_rename]
  have h : (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) A) MvPolynomial.X q ∘
      Fin.castSucc) = MvPolynomial.X := by
    funext i; simp
  rw [h, aeval_X_left_apply]

theorem pderiv_aeval_snoc_Leibniz (q : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1 + 1)) A) :
    pderiv j (aeval_snoc_eval q p) = aeval_snoc_eval q (pderiv j.castSucc p) +
      aeval_snoc_eval q (pderiv (Fin.last _) p) * pderiv j q := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [aeval_snoc_eval]
  | add p r hp hr => simp only [map_add, hp, hr]; ring
  | mul_X p i h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h]
    induction i using Fin.lastCases with
    | last =>
      simp [aeval_snoc_eval]
      ring
    | cast k =>
      simp [aeval_snoc_eval, pderiv_X, Pi.single_apply]
      ring

theorem pderiv_last_rename_cast_succ_eq_zero (s : MvPolynomial (Fin (n + 1)) A) :
    pderiv (Fin.last (n + 1)) (rename Fin.castSucc s) = 0 := by
  classical
  induction s using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i h => simp [h, pderiv_X_of_ne (Fin.castSucc_lt_last i).ne]

noncomputable def snoc_relation_lift (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (q : MvPolynomial (Fin (n + 1)) A) : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1)) A :=
  Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) (fun k => rename Fin.castSucc (f k))
    (MvPolynomial.X (Fin.last _) - rename Fin.castSucc q)

theorem eval_rename_snoc_lift_commutes (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (q : MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1 + 1)) A) :
    aeval_snoc_eval q (jacobian_determinant_field_extension_valuation (snoc_relation_lift f q) p) = jacobian_determinant_field_extension_valuation f (aeval_snoc_eval q p) := by
  classical
  set M := (aeval_snoc_eval q).toRingHom.mapMatrix
    (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p (snoc_relation_lift f q) i)) with hM
  have det_bound_divisibility : aeval_snoc_eval q (jacobian_determinant_field_extension_valuation (snoc_relation_lift f q) p) = M.det := by
    rw [jacobian_determinant_field_extension_valuation, hM, ← RingHom.map_det]; rfl
  have hl : Fin.natAdd (n + 1) (0 : Fin 1) = Fin.last (n + 1) := rfl
  have hc : ∀ i : Fin (n + 1), Fin.castAdd 1 i = i.castSucc := fun _ => rfl
  have hlast : Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) p (snoc_relation_lift f q)
      (Fin.last (n + 1)) = MvPolynomial.X (Fin.last _) - rename Fin.castSucc q := by
    rw [← Fin.succ_last, Fin.cons_succ]; simp [snoc_relation_lift]
  have hrel : ∀ k : Fin n, Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) p (snoc_relation_lift f q)
      k.castSucc.succ = rename Fin.castSucc (f k) := by
    intro k; rw [Fin.cons_succ]; simp [snoc_relation_lift]
  have hC : ∀ j : Fin (n + 1), M (Fin.last (n + 1)) j.castSucc = - pderiv j q := by
    intro j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hlast, map_sub,
      pderiv_X_of_ne (Fin.castSucc_lt_last j).ne', pderiv_rename (Fin.castSucc_injective _)]
    simp [aeval_snoc_rename_castSucc_id]
  have hD : M (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hlast, map_sub,
      pderiv_X_self, pderiv_last_rename_cast_succ_eq_zero]
    simp
  rw [det_bound_divisibility, ← Matrix.det_submatrix_equiv_self finSumFinEquiv M,
    ← Matrix.fromBlocks_toBlocks (M.submatrix finSumFinEquiv finSumFinEquiv)]
  have blocks_eq : (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = 1 := by
    refine Matrix.ext fun a b => ?_
    fin_cases a; fin_cases b
    simpa [Matrix.toBlocks₂₂, hl] using hD
  rw [blocks_eq, Matrix.det_fromBlocks_one₂₂, jacobian_determinant_field_extension_valuation]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.sum_univ_one, hl, hc, hC]
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, Fin.cons_zero, pderiv_aeval_snoc_Leibniz, hM, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply]
    simp
  | succ k =>
    simp only [← Fin.succ_castSucc, hrel, Fin.cons_succ, hM, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply]
    simp [pderiv_rename (Fin.castSucc_injective _), pderiv_last_rename_cast_succ_eq_zero, aeval_snoc_rename_castSucc_id]

theorem aeval_snoc_comp_eq {B : Type} [CommRing B] [Algebra A B] (x : Fin (n + 1) → B) (b : B)
    (q : MvPolynomial (Fin (n + 1)) A) (hq : aeval x q = b) :
    aeval (R := A) (Fin.snoc (α := fun _ => B) x b) = (aeval x).comp (aeval_snoc_eval q) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last => simp [aeval_snoc_eval, hq]
  | cast k => simp [aeval_snoc_eval]

theorem span_relations_eq_ker_aeval_snoc {B : Type} [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (b : B) :
    Ideal.span (Set.range (snoc_relation_lift P.relation (P.σ b))) =
      RingHom.ker (aeval (R := A) (Fin.snoc (α := fun _ => B) P.val b)) := by
  have hq : aeval P.val (P.σ b) = b := P.aeval_val_σ b
  have hφ := aeval_snoc_comp_eq P.val b (P.σ b) hq
  set I := Ideal.span (Set.range (snoc_relation_lift P.relation (P.σ b))) with hI
  have hmem : ∀ k, snoc_relation_lift P.relation (P.σ b) k ∈ I := fun k => Ideal.subset_span ⟨k, rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ, AlgHom.comp_apply]
    induction k using Fin.lastCases with
    | last =>
      simp only [snoc_relation_lift, Fin.snoc_last, map_sub, aeval_snoc_rename_castSucc_id]
      simp [aeval_snoc_eval, hq]
    | cast k => simp [snoc_relation_lift, aeval_snoc_rename_castSucc_id]
  · intro p hp
    rw [RingHom.mem_ker, hφ, AlgHom.comp_apply] at hp
    have h1 : aeval_snoc_eval (P.σ b) p ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
      exact hp
    have h2 : Ideal.span (Set.range P.relation) ≤ I.comap (rename Fin.castSucc) := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      simpa [snoc_relation_lift] using hmem k.castSucc
    have hcomp : (Ideal.Quotient.mkₐ A I).comp ((rename Fin.castSucc).comp (aeval_snoc_eval (P.σ b))) =
        Ideal.Quotient.mkₐ A I := by
      refine MvPolynomial.algHom_ext fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        simp only [AlgHom.comp_apply, aeval_snoc_eval, aeval_X, Fin.snoc_last, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq, ← neg_sub, neg_mem_iff]
        simpa [snoc_relation_lift] using hmem (Fin.last n)
      | cast k => simp [aeval_snoc_eval]
    have h3 : p - rename Fin.castSucc (aeval_snoc_eval (P.σ b) p) ∈ I := by
      rw [← Ideal.Quotient.eq]
      simpa using (DFunLike.congr_fun hcomp p).symm
    simpa using I.add_mem h3 (h2 h1)

noncomputable def cast_succ_2 {B : Type} [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (b : B) :
    Algebra.Presentation A B (Fin (n + 1 + 1)) (Fin (n + 1)) where
  toGenerators := Algebra.Generators.ofSurjective (Fin.snoc (α := fun _ => B) P.val b) (by
    intro s
    refine ⟨rename Fin.castSucc (P.σ s), ?_⟩
    simp [aeval_rename, Function.comp_def])
  relation := snoc_relation_lift P.relation (P.σ b)
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    exact span_relations_eq_ker_aeval_snoc P b

end snoc_presentation_ideal_kernel

theorem implies_snoc_extension_preservation : implies_scheme_function_field_main_construction_4 := by
  intro _ A B _ _ _ δ n x b hx
  obtain ⟨P, hPx, hP⟩ := hx
  have complex_sign_to_zmod2 : (snoc_presentation_ideal_kernel.cast_succ_2 P b).val = Fin.snoc (α := fun _ => B) P.val b := rfl
  have hrel : (snoc_presentation_ideal_kernel.cast_succ_2 P b).relation =
      snoc_presentation_ideal_kernel.snoc_relation_lift P.relation (P.σ b) := rfl
  refine ⟨snoc_presentation_ideal_kernel.cast_succ_2 P b, by rw [complex_sign_to_zmod2, hPx], fun p => ?_⟩
  rw [complex_sign_to_zmod2, hrel, snoc_presentation_ideal_kernel.aeval_snoc_comp_eq P.val b _ (P.aeval_val_σ b), AlgHom.comp_apply,
    AlgHom.comp_apply, snoc_presentation_ideal_kernel.eval_rename_snoc_lift_commutes, hP]

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
