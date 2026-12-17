module
public import Proofs.elimination_option_reduction
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace unit_variable_split

def mv_polynomial_split_unit {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)

theorem mv_polynomial_aeval_split_unit {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((mv_polynomial_split_unit p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp

theorem polynomial_injective_map_to_algebraic_closure {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h

end unit_variable_split

open unit_variable_split in
theorem option_elim_implies_elimination_option_elimination_reduction_3 : unit_variable_split := by
  intro kahler_diff_rank γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have triple_sum_card_le : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, bounded_height_number_field_structure g (rename sum_option_elim (Y i)) := fun i => polynomial_l1_norm_height.height_rename_injective_number_field_approximation_and_witt_vectors (hY i) _
  obtain ⟨μ, R, hμ, w_is_integral, hR, h_solution_exists⟩ := kahler_diff_rank (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename sum_option_elim (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) triple_sum_card_le hbounded
  have h_map_ne_zero_6 : (mv_polynomial_split_unit μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply w_is_integral
    rw [mv_polynomial_aeval_split_unit, h0]
    simp
  have h_split_unit_map_zero : ∀ r ∈ R, (mv_polynomial_split_unit r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [mv_polynomial_aeval_split_unit] at hr0
    exact polynomial_injective_map_to_algebraic_closure _ hr0
  have coefficients_realizable_as_mvpolynomials : bounded_univariate_poly_of_mv (bounded_height_framework.option_elimination_reduction.aux_bound_exp M g - 1) (mv_polynomial_split_unit μ) :=
    polynomial_l1_norm_height.g_tightness_option_equiv (polynomial_l1_norm_height.height_rename_injective_number_field_approximation_and_witt_vectors hμ _)
  by_cases hS : bounded_height_framework.option_elimination_reduction.fiber_nonempty_noether_lemma_and_nullstellensatz (fun i => rename sum_option_elim (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (bounded_height_framework.option_elimination_reduction.aux_bound_exp M g + 1),
        ((mv_polynomial_split_unit μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine h_map_ne_zero_6 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (bounded_height_framework.option_elimination_reduction.aux_bound_exp M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := mv_polynomial_split_unit μ)).trans coefficients_realizable_as_mvpolynomials.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have h_sum_elim_eq_2 : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [h_sum_elim_eq_2]
    refine (h_solution_exists (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [mv_polynomial_aeval_split_unit, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [mv_polynomial_aeval_split_unit, h_split_unit_map_zero r hr]
      simp
  · right
    refine ⟨mv_polynomial_split_unit μ, coefficients_realizable_as_mvpolynomials.1.trans (Nat.sub_le _ _),
      fun k => polynomial_l1_norm_height.poly_degree_monotone_algebraic_independence_bounding (Nat.sub_le _ _) (coefficients_realizable_as_mvpolynomials.2 k), h_map_ne_zero_6, ?_⟩
    intro y hy
    by_contra kernel_nonzero
    apply hS
    refine (h_solution_exists (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [mv_polynomial_aeval_split_unit, Polynomial.eval_map_algebraMap]
      exact kernel_nonzero
    · intro r hr
      rw [mv_polynomial_aeval_split_unit, h_split_unit_map_zero r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          sum_option_elim) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
