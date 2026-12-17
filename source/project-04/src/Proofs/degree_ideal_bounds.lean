import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
import Proofs.option_eval_ideal_tools
set_option autoImplicit false

open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open scoped Classical
noncomputable section
namespace effective_complexity_bounds.K
namespace ideal_generated_by_bounded_degree_elements_effective_complexity_bounds
variable {σ τ : Type} {g : ℕ}
theorem substitute_variable_on_X {P : MvPolynomial σ dual_algebraic_closure_Q} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (o : 1 ≤ g) (i : σ) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (g + 1) (X i * P) :=
  ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := h.1; omega), fun m => by
    rw [coeff_X_mul']
    split_ifs
    exacts [(h.2 _).mono g.le_succ, zero_valuation_bound (by omega)]⟩
theorem le_of_le_default (g : ℕ) : (g + 1) * (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ {j}, hilbert_function_degree_bounds.Le j (hilbert_function_degree_bounds.T 0 (U 0 g)) g := .le_of_le_R ((U_lower_bound 0 g).trans (hilbert_function_degree_bounds.shifted_iterate_le_self 0 _))
  bounded_le_U_succ 0 5 (.add (.mul (.add x .le_of_le_default) (.pow (.add x .le_of_le_default) x)) (.add (.add x x) .le_of_le_default))

theorem prime_ideal_cardinality_bound_polynomial_degree_and_ideal_tools (binomial_poly_def : ranking_property) (vanishing_ideal : effective_vanishing_ideal) (sigma_tendsto_at_top : height_reduction_statement) [Fintype σ] [Fintype τ] (a : card σ ≤ g) (b : card τ ≤ g) (H : σ → MvPolynomial τ dual_algebraic_closure_Q)
    (d : ∀ l, (H l).totalDegree ≤ g) (p : Ideal (MvPolynomial τ dual_algebraic_closure_Q)) [p.IsPrime] (hH : ∀ l, H l ∈ p)
    (det_of_composed_matrix : ∀ p' : Ideal (MvPolynomial τ dual_algebraic_closure_Q), p'.IsPrime → (∀ l, H l ∈ p') → p' ≤ p → p ≤ p') : ideal_generated_by_total_degree_bounded_elements (U 11 g) p := by
  obtain ⟨K, _, _, cl, -, -, un, -⟩ := sigma_tendsto_at_top dual_algebraic_closure_Q dual_algebraic_closure_Q
  obtain ⟨q, hq, q_bracket_bound, pm_identity⟩ := lift K H p hH det_of_composed_matrix
  have n := le_of_le_default g
  have s : ∀ l, card (H l).support ≤ (g + 1) ^ g := fun l =>
    (Fintype.card_coe _).trans_le ((support_card_le_bound (d l)).trans (Nat.pow_le_pow_right g.succ_pos b))
  have c : card (Σ l, (H l).support) ≤ g * (g + 1) ^ g := Fintype.card_sigma.trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun l _ => s l).trans (Nat.mul_le_mul_right _ a))
  rw [add_one_mul] at n
  have u : U 1 g ≤ U 1 (U 1 g) := U_lower_bound _ _
  have substitution_hom : ∀ l, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 (U 1 g)) (gen H l) := fun l =>
    ((binomial_poly_def K ((Σ l, (H l).support) ⊕ τ) (H l).support (U 1 g) (by have := s l; rw [Fintype.card_sum]; omega)).2.1 _ fun m =>
      (substitute_variable_on_X ((monomial_valuation_bound_effective_complexity_bounds (g := g + 2) (by omega) (one_valuation_bound (by omega)) (((le_totalDegree m.2).trans (d l)).trans (by omega))).multi_poly_index_map (by omega)
        Sum.inr_injective) (by omega) _).mono (by omega)).1
  have k := (vanishing_ideal K τ (Σ l, (H l).support) (U 1 (U 1 g)) (by omega) cl).1 {w | ∀ l, aeval w (gen H l) = 0}
    (fun u => algebraMap dual_algebraic_closure_Q K ((H u.1).coeff u.2)) un fun z z' e h l => (e _ (substitution_hom l)).1 (h l)
  simp only [Set.mem_setOf_eq, gen_aeval_eq] at k
  have e := (k.2 q (.inr hq)).1
  refine le_antisymm (fun P m => val_tendsto_inf (Ideal.span {P ∈ p | P.totalDegree ≤ U 11 g}) (fun f h μ => Ideal.subset_span ⟨pm_identity f h.1 μ, ?_⟩)
    (e.le (q_bracket_bound P m))) (Ideal.span_le.2 fun _ h => h.1)
  exact ((map_coeffs_totalDegree_le μ f).trans h.2).trans (lie_ideal_dimension_bounds (lie_ideal_dimension_bounds (c := 2) le_rfl))
end ideal_generated_by_bounded_degree_elements_effective_complexity_bounds
open ideal_generated_by_bounded_degree_elements_effective_complexity_bounds
theorem effective_algebraic_independence_consequence (binomial_poly_def : ranking_property) (cmp : property_closed_under_supremum) (vanishing_ideal : effective_vanishing_ideal) (h_effective_transcendence : effective_transcendence_bounds) (sigma_tendsto_at_top : height_reduction_statement) : effective_algebraic_independence := fun K σ κ _ _ _ _ g c a y i => by
  have n := (Nat.le_add_left _ _).trans (le_of_le_default g)
  have c' : card (κ ⊕ σ) ≤ g := by rw [Fintype.card_sum]; omega
  have : (witt_ideal dual_algebraic_closure_Q (Sum.elim y a)).IsPrime := RingHom.ker_isPrime _
  refine ⟨fun h => ?_, fun h => ?_, fun h r l m => ?_⟩
  · choose H H0 derivation_height_bounds matrix_degree_bounds_and_growth using fun l => (h l).2
    obtain ⟨L, _, _, -, _, _, -, gp⟩ := sigma_tendsto_at_top dual_algebraic_closure_Q K
    have ev : ∀ f, aeval (algebraMap K L ∘ Sum.elim y a) f = 0 ↔ aeval (Sum.elim y a) f = (0 : K) := fun f : MvPolynomial (κ ⊕ σ) dual_algebraic_closure_Q => by
      rw [show aeval (algebraMap K L ∘ Sum.elim y a) f = algebraMap K L (aeval (Sum.elim y a) f) from aeval_algebraMap_apply L _ f, map_eq_zero]
    have substitution_hom : ∀ l, monomial_product_eval_multilinear_expansion_and_weighted_bounds (U 1 g) (rename (option_inclusion_map l) (map (algebraMap ℤ dual_algebraic_closure_Q) (H l))) := fun l =>
      (((binomial_poly_def K (Option κ) Empty (g + 1) (by simp; omega)).2.2.1 _ (mv_poly_condition_monotone_bounded_ackermann_dependence_framework g.le_succ (derivation_height_bounds l))).mono (by omega)).multi_poly_index_map (by omega) (option_inclusion_injective l)
    obtain ⟨p, pp, s, le, hp⟩ := cmp L (κ ⊕ σ) Empty (U 1 g) (by rw [Fintype.card_empty]; omega)
      {w | ∀ l, aeval w (rename (option_inclusion_map l) (map (algebraMap ℤ dual_algebraic_closure_Q) (H l))) = 0} (algebraMap K L ∘ Sum.elim y a)
      (fun z z' e h l => (e _ (substitution_hom l)).1 (h l)) fun l => (ev _).2 ((rename_aeval_option_compat _ l _).trans ((aeval_map_algebraMap dual_algebraic_closure_Q _ _).trans (matrix_degree_bounds_and_growth l)))
    obtain ⟨z, rfl⟩ := (gp _).1 p pp
    have e : witt_ideal dual_algebraic_closure_Q z = witt_ideal dual_algebraic_closure_Q (Sum.elim y a) := le_antisymm (fun f m => (ev f).1 (le m)) (ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.min (z := Sum.elim y a) i
      (H := fun l => map (algebraMap ℤ dual_algebraic_closure_Q) (H l))
      (fun l e => H0 l (map_injective _ (algebraMap ℤ dual_algebraic_closure_Q).injective_int (e.trans (map_zero _).symm))) (witt_ideal dual_algebraic_closure_Q z) (hp z (independent_over_k.self z))
      fun f m => (ev f).1 (le m))
    have u : U 1 g ≤ U 20 (U 1 g) := U_lower_bound _ _
    exact ((h_effective_transcendence K (κ ⊕ σ) σ (U 20 (U 1 g)) (by omega)).1 (Sum.elim y a) a ⟨by omega, e ▸ s⟩
      fun l => variable_aeval_valuation_bound (Sum.elim y a) (by omega) (.inr l)).mono (lie_ideal_dimension_bounds (lie_ideal_dimension_bounds (c := 21) le_rfl))
  · choose H H0 spectral_sl2_analytic matrix_degree_bounds_and_growth using h
    have u : U 1 g ≤ U 11 g := U_monotone
    exact ((h_effective_transcendence K (κ ⊕ σ) σ (U 11 g) (by omega)).2.2.2.1 (Sum.elim y a) .inr (prime_ideal_cardinality_bound_polynomial_degree_and_ideal_tools binomial_poly_def vanishing_ideal sigma_tendsto_at_top (by omega) c' (fun l => rename (option_inclusion_map l) (H l))
      (fun l => (totalDegree_rename_le _ _).trans (spectral_sl2_analytic l)) _ (fun l => (rename_aeval_option_compat _ l _).trans (matrix_degree_bounds_and_growth l))
        fun p _ hH le => ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.min (z := Sum.elim y a) i H0 p hH le)).mono (lie_ideal_dimension_bounds le_rfl)
  · have s := (h_effective_transcendence K σ (Option κ) (U 1 g) (by rw [Fintype.card_option]; omega)).1 a (fun o => o.elim (a l) y) (h.mono (by omega)) (by
      rintro (_ | t)
      · exact variable_aeval_valuation_bound a (by omega) l
      · obtain ⟨j, e⟩ := r ⟨t, rfl⟩
        have := variable_aeval_valuation_bound a (g := U 1 g) (by omega) j
        rw [e] at this
        exact this)
    refine ⟨(by omega : card κ ≤ U 1 g).trans U_monotone, ex_pow_two_monotone (g := U 1 (U 35 (U 1 g))) (lie_ideal_dimension_bounds (lie_ideal_dimension_bounds (c := 36) le_rfl))
      ((binomial_poly_def K (Option κ) Empty (U 35 (U 1 g)) (by simpa using s.1)).2.2.2.2.2.1 _ (by_contra fun z => ?_))⟩
    refine (i.option_iff_transcendental (a l)).1 (algebraicIndependent_iff.2 fun P e => ?_) (isAlgebraic_adjoin_iff.1 (mem_adjoin_iff_is_algebraic.1 m))
    exact s.2.le (J := ⊥) (fun P e substitution_hom => by_contra fun n => z ⟨P, n, substitution_hom, e⟩) e

end effective_complexity_bounds.K
