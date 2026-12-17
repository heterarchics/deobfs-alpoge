import Proofs.valuation_covering_conditions
import Proofs.valuation_power_bounds

set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_power_bounds_4.W
open MvPolynomial IntermediateField Set
theorem iterate_eval (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) (shift_deriv : derivation_approximation_framework.derivation_vanishing_on_adjoin_derivation_approximation_framework) : transcendence_main_conjectures.W.valuation_encard_bound := by
  intro k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval ι _ x top s y i _ rel sub
  have poly := fun (tb : IsTranscendenceBasis k y) θ (m : θ ∈ Submodule.span k (range x)) => (rel (Fintype.card (Option σ)) (by
      choose J left_kernel_of_one_minus_eps using range_subset_iff.1 sub
      rw [Fintype.card_option]
      exact Nat.succ_le_succ (Fintype.card_le_of_injective J fun a b e => tb.1.injective ((left_kernel_of_one_minus_eps a).symm.trans ((congrArg x e).trans (left_kernel_of_one_minus_eps b)))))
    ((fun o : Option σ => o.elim θ y) ∘ (Fintype.equivFin _).symm) (fun j => by
      rw [Function.comp_apply]
      cases (Fintype.equivFin (Option σ)).symm j with
      | none => exact m
      | some a => exact Submodule.subset_span (sub ⟨a, rfl⟩))
    fun q => (AlgebraicIndependent.option_iff.1 ((algebraicIndependent_equiv _).1 q)).2 (tb.isAlgebraic.1 θ)).elim fun A h =>
      opt (A := rename (Fintype.equivFin (Option σ)).symm A) (s := s) (θ := θ) (y := y) ((map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).2 h.1)
        ((totalDegree_rename_le _ _).trans h.2.1) ((aeval_rename _ _ _).trans h.2.2)
  refine ⟨?_, fun O π d u => ?_⟩
  · rcases eq_empty_or_nonempty {O | derivation_approximation_framework.transcendence_basis_special_element k O y i} with e | ⟨O, d⟩
    · simp [e]
    obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
    exact (encard_cover_bound fun O d => (exists_polynomial_extending_derivations k K fg σ O y i d).1.imp fun _ h => h.2).trans (Nat.cast_le.2 l)
  obtain ⟨_, l⟩ := dim top d.1 (poly d.1)
  have scaled_chain_ratio_function := top_index d u l
  have box_power : ∀ p ≠ (0 : MvPolynomial σ k), ∀ n, p.totalDegree ≤ n → O.valuation π ^ (s * n) ≤ O.valuation (aeval y p) := fun p p0 n h => by
    obtain ⟨a, la, e⟩ := to_fin_conversion y i _ p p0 (Nat.lt_succ_self _)
    rw [e O d, pow_mul]
    exact (pow_le_pow_left' scaled_chain_ratio_function n).trans (pow_le_pow_right_of_le_one' d.2.1.le (la.trans h))
  refine ⟨fun p p0 => box_power p p0 _ le_rfl, fun a a0 => (le_total 1 (O.valuation (x a))).elim (pow_le_one' u.2.1.le _).trans fun q => ?_, fun w hw => ?_⟩
  · obtain ⟨Q, vandermonde_and_nonvanishing, -, c, e⟩ := poly d.1 _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨m, n, t, m0, -, t0, -, e⟩ := pair_satisfies O d.1.1 vandermonde_and_nonvanishing a0 e
    exact (box_power _ m0 s (c m)).trans (e.le.trans ((mul_le_of_le_one_left' (valuation_of_eval_bounded_by_one d _)).trans ((pow_le_pow_right_of_le_one' q t0).trans_eq (pow_one _))))
  · obtain ⟨height_data_distance, -, -, up, -⟩ := valuation_extension_property_instance k K fg σ O y i d
    obtain ⟨-, D', f', c, derivation_value_valuation_bound⟩ := delta_integrality_discriminant.full_closure_structure_instance lifted_char_poly_eval shift_deriv teichmuller_rep_eval (up π u) (by rwa [Function.update_self])
    have e := delta_integrality_discriminant.injective_update f'.dual i (y i)
    rw [Function.update_idem, Function.update_eq_self] at e
    have a := (O.valuation_le_one_iff _).2 (delta_integrality_discriminant.mod_index (D := D') w 1 fun a b => (one_mul (D' a (w b))).symm ▸ derivation_value_valuation_bound a _ (hw b))
    have b := delta_integrality_discriminant.drop height_data_distance.2 (derivation_value_valuation_bound i) u (by simpa using f'.dual i i) ((pow_le_pow_right_of_le_one' u.2.1.le s.le_succ).trans scaled_chain_ratio_function) d.2.1
    simp only [Pi.one_apply, Finset.prod_const_one, one_mul] at a
    rw [c w, c y, e, map_mul, map_mul, map_mul, map_pow, mul_left_comm]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' a).trans b)
end transcendence_main_conjectures.valuation_power_bounds_4.W
