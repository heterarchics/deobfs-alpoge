module

public import Proofs.multivar_poly_vanishing

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private def option_erase_equiv {ι : Type} [DecidableEq ι] (T : Finset ι) {i : ι} (hi : i ∈ T) :
    Option (T.erase i) ≃ T where
  toFun o := o.elim ⟨i, hi⟩ fun l => ⟨l, Finset.mem_of_mem_erase l.2⟩
  invFun l := if h : l.1 = i then none else some ⟨l, Finset.mem_erase.2 ⟨h, l.2⟩⟩
  left_inv o := by
    rcases o with _ | ⟨l, hl⟩
    · simp
    · simp [Finset.ne_of_mem_erase hl]
  right_inv l := by
    by_cases h : l.1 = i
    · simp [h, Subtype.ext_iff]
    · simp [h]

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {σ σ' : Type} {g : ℕ} {f : σ → σ'} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem g_tightness_option_equiv {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : bounded_height_number_field_structure g P) : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ P) := by
  classical
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := P) (i := k)).trans hP.1, ?_⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans hP.1
  · set c := (optionEquivLeft ℤ σ P).coeff k
    have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k := fun a b h =>
      Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (some x)
    calc ∑ d ∈ c.support, (c.coeff d).natAbs
        = ∑ d ∈ c.support.image fun d => d.optionElim k, (P.coeff d).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => hinj h]
          exact Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
      _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
          refine Finset.sum_le_sum_of_subset fun d hd => ?_
          obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
          exact (mem_support_coeff_optionEquivLeft ℤ).1 hd'
      _ ≤ 2 ^ g := hP.2

private theorem option_equiv_eval_eq_aeval_ball_containment_transcendence {σ R : Type} [CommRing R] (w : σ → R) (x : R)
    (P : MvPolynomial (Option σ) ℤ) :
    eval_multivar_poly_at_point w x (optionEquivLeft ℤ σ P) = aeval (fun o => o.elim x w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval_multivar_poly_at_point, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => simp only [eval_multivar_poly_at_point, map_add, Polynomial.eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    simp only [eval_multivar_poly_at_point, map_mul, Polynomial.eval₂_mul] at hp ⊢
    rw [hp]
    rcases o with _ | s <;> simp

private theorem has_degree_bound_vanishing.injective_rename_preserves_bound_ball_containment_transcendence {τ τ' R : Type} [CommRing R] {g : ℕ} {f : τ → τ'}
    (hf : Function.Injective f) {w : τ' → R} {x : R} (h : has_degree_bound_vanishing g (w ∘ f) x) :
    has_degree_bound_vanishing g w x := by
  obtain ⟨ν, ⟨hd, hb⟩, ⟨k, hk⟩, h0⟩ := h
  refine ⟨ν.map (rename f).toRingHom, ⟨Polynomial.natDegree_map_le.trans hd, fun j => ?_⟩,
    ⟨k, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]
    exact height_rename_injective_number_field_approximation_and_witt_vectors hf (hb j)
  · rwa [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  · rw [eval_multivar_poly_at_point, Polynomial.eval₂_map, ← h0, eval_multivar_poly_at_point]
    congr 1
    exact RingHom.ext fun p => aeval_rename f w p

theorem main_result_ball_containment_transcendence_3 : elimination_step_ball_containment_transcendence := by
  intro ι F _ _ _ g T t hT
  induction T using Finset.strongInduction with
  | H T ih =>
  obtain ⟨H, hH, hb, h0⟩ := hT
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h0
    exact absurd (by rw [eq_C_of_isEmpty H, h0, map_zero]) hH
  set e := option_erase_equiv T hi
  set ν := optionEquivLeft ℤ _ (rename e.symm H)
  have term_fgsusk : bounded_univariate_poly_of_mv g ν := g_tightness_option_equiv (height_rename_injective_number_field_approximation_and_witt_vectors e.symm.injective hb)
  have hν : eval_multivar_poly_at_point (fun l : T.erase i => t l) (t i) ν = 0 := by
    rw [option_equiv_eval_eq_aeval_ball_containment_transcendence, aeval_rename, ← h0]
    congr 2
    funext l
    by_cases h : l.1 = i <;> simp [e, option_erase_equiv, h]
  by_cases hk : ∃ k, aeval (fun l : T.erase i => t l) (ν.coeff k) ≠ 0
  · exact ⟨i, hi, ν, term_fgsusk, hk, hν⟩
  push Not at hk
  obtain ⟨k, transition_matrix_existence⟩ : ∃ k, ν.coeff k ≠ 0 := by
    by_contra! h
    have h_nonneg_7 : ν = 0 := Polynomial.ext fun k => by rw [h, Polynomial.coeff_zero]
    exact hH (rename_injective _ e.symm.injective
      ((optionEquivLeft ℤ _).injective (h_nonneg_7.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  obtain ⟨j, hj, bounded_integral_power_and_root⟩ := ih _ (Finset.erase_ssubset hi) ⟨ν.coeff k, transition_matrix_existence, term_fgsusk.2 k, hk k⟩
  refine ⟨j, Finset.mem_of_mem_erase hj, has_degree_bound_vanishing.injective_rename_preserves_bound_ball_containment_transcendence
    (f := fun l : (T.erase i).erase j => (⟨l, Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase l.2,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase l.2)⟩⟩ : T.erase j))
    (fun a b h => Subtype.ext (congrArg Subtype.val h :)) bounded_integral_power_and_root⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
