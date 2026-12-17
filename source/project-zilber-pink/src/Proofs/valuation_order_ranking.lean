import Proofs.root_set_equivalence
import Proofs.iterated_sumset_closure

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.NonnegMulHom
open Polynomial
open scoped Classical
attribute [-instance] instDecidableEqProd

variable {K K' Γ Γ' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {v' : Valuation K' Γ'}
theorem index_type_constructor (twisted_coeval_term : ∃ ρ, 1 < v ρ) (exists_rho_gt_one : ∃ ρ, 1 < v' ρ) : arithmetical_definability.Core (v · ≤ v ·) (v' · ≤ v' ·) := fun d S fin h b => by
  lift S to Finset (K × K') using fin
  have l' := rational_num_bound d
  have c := lift_equiv (S := S) (P := fun k x => x ∈ arithmetical_definability.definable_x (k + 1) (S : Set (K × K'))) (fun _ => arithmetical_definability.lift_to_extended_index) ⟨arithmetical_definability.c_i_nonzero, arithmetical_definability.main_result_step_two, arithmetical_definability.neg_2 arithmetical_definability.main_result_step_two⟩
    fun _ _ _ p q => ⟨arithmetical_definability.add p q, arithmetical_definability.mul p q⟩
  obtain ⟨b', g⟩ := alternating_form twisted_coeval_term exists_rho_gt_one (S := S) (d := d + 1 + (d + 1)) (fun x p y q => h x (arithmetical_definability.up (c _ x p) l') y (arithmetical_definability.up (c _ y q) l')) b
  have e : ∀ f ∈ arithmetical_definability.is_mvpolynomial_family d (arithmetical_definability.definable_x 0 (S : Set (K × K'))), f.eval (b, b') ∈ T (insert (b, b') S) (d + 1 + (d + 1)) := fun f p => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
    refine mono (height_sum_le_bounded_arithmetic_instances_3 fun i m => mul (k := d) ?_ (mono (pow (k := 0) (lift_to_extended_index (Finset.mem_insert_self _ _)) i)
      (by have := Finset.mem_range.1 m; omega))) (by rw [Finset.card_range])
    rcases p.2 i with e | e | e
    exacts [e ▸ integrable_zero_2, e ▸ one_2, lift_to_extended_index (Finset.mem_insert_of_mem e)]
  exact ⟨b', by rintro _ ⟨f, p, rfl⟩ _ ⟨f', q, rfl⟩; exact g _ (e f p) _ (e f' q)⟩
omit [IsAlgClosed K] in
theorem nat_literal_bound : arithmetical_definability.respects_quadratic_scaling (v · ≤ v ·) := ⟨by simp, fun x y z o => by simp [mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.2 o) 2)]⟩
omit [IsAlgClosed K] in
theorem twisted_coeval_term {O : ValuationSubring K} (h : O ≠ ⊤) : ∃ ρ, 1 < O.valuation ρ := by_contra fun q =>
  h (eq_top_iff.2 fun x _ => (O.valuation_le_one_iff x).1 (not_lt.1 fun l => q ⟨x, l⟩))
theorem field_base_ranking_condition : fast_growing_bounds_algebraic.K.bounded_equivalence_extension_on_valuation_subrings := arithmetical_definability.k_holds_valuation_eval_degree_root_set (T := valuation_subring_relation) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => nat_literal_bound (v := w.1.valuation))
  fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => index_type_constructor (twisted_coeval_term w.2) (twisted_coeval_term w'.2)

end fast_growing_bounds_algebraic.NonnegMulHom
