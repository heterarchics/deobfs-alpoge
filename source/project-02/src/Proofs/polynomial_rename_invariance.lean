module
public import Proofs.height_bound_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial Matrix Height
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)
open Fintype (card)

namespace variable_rename_invariance

theorem rename_preserves_variable_rename_invariance_2 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (rename E P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  classical
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem rename_preserves_total_degree_variable_rename_invariance {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    (rename E P).totalDegree = P.totalDegree := by
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]

theorem property_invariant_under_rename {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ}
    (h : MainHypothesis X b P) : MainHypothesis X b (rename E P) :=
  ⟨(rename_preserves_total_degree_variable_rename_invariance E P).le.trans h.1, (rename_preserves_variable_rename_invariance_2 E P).le.trans h.2⟩

theorem rename_coeff_eq {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) (d : τ →₀ ℕ) :
    (rename E P).coeff d = P.coeff (Finsupp.mapDomain E.symm d) := by
  conv_lhs => rw [show d = Finsupp.mapDomain E (Finsupp.mapDomain E.symm d) by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain _ E.injective _ _

theorem rename_preserves_core_condition {σ τ : Type} (E : σ ≃ τ) {κ m : ℕ} {J : ℝ} {t : τ → ℚ}
    (h : bounded_height_framework.height_bound_implications.Core.uniform_shift_bound_section_bundle_quotient κ m J t) : bounded_height_framework.height_bound_implications.Core.uniform_shift_bound_section_bundle_quotient κ m J (t ∘ E) := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  refine ⟨rename E.symm H, fun h0 => hH (rename_injective _ E.symm.injective (by simpa using h0)),
    ⟨(rename_preserves_total_degree_variable_rename_invariance E.symm H).le.trans hd, fun a => ?_⟩, ?_⟩
  · rw [rename_coeff_eq]
    exact hc _
  · have hc : (t ∘ E) ∘ E.symm = t := by
      funext i
      simp
    rw [aeval_rename, hc, ht]

theorem rename_partial_derivative {ι ι' : Type} (E : ι ≃ ι') (x : ι → ℚ) (P : MvPolynomial ι ℤ) (l : ι) :
    aeval (x ∘ E.symm) (pderiv (E l) (rename E P)) = aeval x (pderiv l P) := by
  have hc : (x ∘ E.symm) ∘ E = x := by
    funext i
    simp
  rw [pderiv_rename E.injective, aeval_rename, hc]

theorem rename_preserves_variable_rename_invariance_4 {ι ι' : Type} (E : ι ≃ ι') {q : ℕ} {x v : ι → ℚ}
    (h : One.padic_valuation_condition q (x ∘ E.symm) (v ∘ E.symm)) : One.padic_valuation_condition q x v := by
  obtain ⟨c, hc, hl⟩ := h
  exact ⟨c, hc, fun l => by simpa using hl (E l)⟩

theorem rename_preserves_variable_rename_invariance_5 {σ σ' ι ι' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ ≃ σ') (E : ι ≃ ι') {x : ι → ℚ} {V : Matrix σ ι ℚ} {G : ℝ}
    (h : One.green_function_bound x V G) : One.green_function_bound (x ∘ E.symm) (V.submatrix e.symm E.symm) G := by
  obtain ⟨S, o, o', hS, hG, hC⟩ := h
  refine ⟨S, o, o', hS, hG, fun C valuation_compat_4 => ?_⟩
  have det_bound_divisibility : (C.submatrix e e).det = C.det := det_submatrix_equiv_self e C
  have hmul : C * V.submatrix e.symm E.symm = (C.submatrix e e * V).submatrix e.symm E.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    ext a b
    simp
  obtain ⟨h1, h2⟩ := hC (C.submatrix e e) (by rwa [det_bound_divisibility])
  refine ⟨fun q hq => det_bound_divisibility ▸ h1 q fun a => rename_preserves_variable_rename_invariance_4 E ?_, fun hb => det_bound_divisibility ▸ h2 fun a l => ?_⟩
  · have := hq (e a)
    rw [hmul] at this
    convert this using 1
    funext l
    simp
  · have := hb (e a) (E l)
    rw [hmul] at this
    simpa using this

end variable_rename_invariance

open variable_rename_invariance in
theorem log_height_bound_statement_holds : variable_rename_invariance := by
  intro K k g κ m T hT σ ν _ _ _ _ X ρ x V J hs hr hK hX hρ det_ratio_eq hx hV h_good_limit_4 left_kernel_of_one_minus_eps hh hL
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨e'⟩ : Nonempty (ν ≃ Fin (card ν)) := ⟨Fintype.equivFin ν⟩
  let E : σ ⊕ ν ≃ Fin (card σ) ⊕ Fin (card ν) := Equiv.sumCongr e e'
  have hxE : (x ∘ E.symm) ∘ E = x := by
    funext l
    simp
  have key := hT (card σ) (card ν) X (fun i => rename E (ρ (e'.symm i))) (x ∘ E.symm)
    (V.submatrix e.symm E.symm) J hs hr hK hX
    (fun i => ⟨property_invariant_under_rename E (hρ _).1, by rw [aeval_rename, hxE]; exact (hρ _).2⟩) ?_
    (fun l => hx _) ⟨fun a b => ?_, fun a i => ?_⟩ left_kernel_of_one_minus_eps ?_ (rename_preserves_variable_rename_invariance_5 e E hL)
  · convert rename_preserves_core_condition e key using 2
    funext a
    simp [E]
  · unfold bounded_height_framework.V.four_distinct_indices.wit_jacobian_determinant at det_ratio_eq ⊢
    rw [AlgHom.map_det] at det_ratio_eq ⊢
    rw [← det_reindex_self e'] at det_ratio_eq
    convert det_ratio_eq using 2
    ext i j
    have hj : (Sum.inr j : Fin (card σ) ⊕ Fin (card ν)) = E (.inr (e'.symm j)) := by simp [E]
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, reindex_apply, submatrix_apply]
    rw [hj, rename_partial_derivative]
  · simp [E, hV, e.symm.injective.eq_iff]
  · rw [← h_good_limit_4 (e.symm a) (e'.symm i)]
    refine Fintype.sum_equiv E.symm _ _ fun l => ?_
    rw [submatrix_apply, ← rename_partial_derivative E x _ (E.symm l), Equiv.apply_symm_apply]
  · exact (Fintype.sum_equiv E.symm _ _ fun l => rfl).trans_le hh

end bounded_height_framework.V.height_bound_roth_theorem
