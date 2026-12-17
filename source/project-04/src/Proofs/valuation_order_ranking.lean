import Proofs.root_set_equivalence
import Proofs.iterated_sumset_closure

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.iterated_sumset_valuation_filtration
open Polynomial
open scoped Classical
attribute [-instance] instDecidableEqProd

variable {K K' Γ Γ' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] {v : Valuation K Γ} {v' : Valuation K' Γ'}
theorem combined_construction (comap_uniformizer_surjectivity : ∃ ρ, 1 < v ρ) (exists_rho_gt_one : ∃ ρ, 1 < v' ρ) : arithmetical_definability.Core (v · ≤ v ·) (v' · ≤ v' ·) := fun d S fin h b => by
  lift S to Finset (K × K') using fin
  have l' := le_of_le_default d
  have c := ite_one_zero (S := S) (P := fun k x => x ∈ arithmetical_definability.epsilon_closure (k + 1) (S : Set (K × K'))) (fun _ => arithmetical_definability.pair_def) ⟨arithmetical_definability.linear_bound_13b_plus_1, arithmetical_definability.computable_add_self, arithmetical_definability.rel_neg_x arithmetical_definability.computable_add_self⟩
    fun _ _ _ p q => ⟨arithmetical_definability.add p q, arithmetical_definability.mul p q⟩
  obtain ⟨b', g⟩ := arbitrary_element_extension comap_uniformizer_surjectivity exists_rho_gt_one (S := S) (d := d + 1 + (d + 1)) (fun x p y q => h x (arithmetical_definability.up (c _ x p) l') y (arithmetical_definability.up (c _ y q) l')) b
  have e : ∀ f ∈ arithmetical_definability.poly_bounded_coeff_valuation_eval_degree_root_set d (arithmetical_definability.epsilon_closure 0 (S : Set (K × K'))), f.eval (b, b') ∈ T (insert (b, b') S) (d + 1 + (d + 1)) := fun f p => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
    refine mono (growth_bound_finset_sum fun i m => mul (k := d) ?_ (mono (pow (k := 0) (pair_def (Finset.mem_insert_self _ _)) i)
      (by have := Finset.mem_range.1 m; omega))) (by rw [Finset.card_range])
    rcases p.2 i with e | e | e
    exacts [e ▸ zero_2, e ▸ one_2, pair_def (Finset.mem_insert_of_mem e)]
  exact ⟨b', by rintro _ ⟨f, p, rfl⟩ _ ⟨f', q, rfl⟩; exact g _ (e f p) _ (e f' q)⟩
omit [IsAlgClosed K] in
theorem coepp_transfer : arithmetical_definability.respects_quadratic_scaling (v · ≤ v ·) := ⟨by simp, fun x y z o => by simp [mul_le_mul_iff_left₀ (pow_pos (v.pos_iff.2 o) 2)]⟩
omit [IsAlgClosed K] in
theorem comap_uniformizer_surjectivity {O : ValuationSubring K} (h : O ≠ ⊤) : ∃ ρ, 1 < O.valuation ρ := by_contra fun q =>
  h (eq_top_iff.2 fun x _ => (O.valuation_le_one_iff x).1 (not_lt.1 fun l => q ⟨x, l⟩))
theorem field_base_ranking_condition : fast_growing_bounds_algebraic.K.bounded_equivalence_extension_on_valuation_subrings := arithmetical_definability.main_result_effective_bounds_proofs (T := valuation_subring_relation) (fun w : {O : ValuationSubring ℂ // O ≠ ⊤} => coepp_transfer (v := w.1.valuation))
  fun w w' : {O : ValuationSubring ℂ // O ≠ ⊤} => combined_construction (comap_uniformizer_surjectivity w.2) (comap_uniformizer_surjectivity w'.2)

end fast_growing_bounds_algebraic.iterated_sumset_valuation_filtration
