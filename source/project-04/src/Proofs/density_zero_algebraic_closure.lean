import Proofs.valuation_divisibility_scheme
import Proofs.transcendence_basis_transfer_2

set_option autoImplicit false
namespace transcendence_main_conjectures.module_membership_psi.C
open IntermediateField derivation_approximation_framework transcendence_main_conjectures.valuation_axioms_and_properties Set

theorem density_zero_filter_implies_algebraic_closure (sigma_tendsto_at_top : derivation_approximation_framework.height_reduction_statement) (h : height_data_structure_ultrafilter_limit_independence) : algebraic_closure_property_valuation_divisibility_property_scheme := by
  intro n k K _ _ _ _ z D fg property_transfer_to_module tb du gt m hm
  have e : ∀ m g, descent_data_frobenius_lifting D (fun _ => 1) m g ↔ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
      ∃ u : Fin n → O, O.valuation g ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m := fun m g => forall₃_congr fun O _ _ => by
    simp only [ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    exact ⟨fun p => (IsDiscreteValuationRing.exists_irreducible O).elim p, fun p _ _ => p⟩
  have e' : ∀ g, GT.integrality_condition_valuation_transcendence D m g ↔ descent_data_frobenius_lifting D (fun _ => 1) m g := fun g => Iff.trans (forall₃_congr fun O _ _ => exists_comm.trans (exists_congr fun u => by
    rw [← map_pow, O.valuation_le_iff]
    exact exists_congr fun _ => eq_comm)) (e m g).symm
  simp only [e']
  obtain ⟨l, -, g, degree_bound_s, q⟩ := (sigma_tendsto_at_top k K fg (Fin n) z D ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ _ z).1 gt
  have s : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → descent_data_frobenius_lifting D (fun _ => 1) l (a * g) := fun a p => (e l _).2 fun O d c => by
    obtain ⟨u, u1, primrec_snd_unpair⟩ := (q O ⟨d, c⟩).smul (γ' := 1) (mul_inv_le_one_of_le₀ (p O) zero_le)
    exact ⟨fun i => ⟨u i, u1 i⟩, primrec_snd_unpair.trans_eq (one_mul _)⟩
  refine h n k K z D fg property_transfer_to_module tb du (fun _ => 1) ∅ (fun _ _ => rfl) ⟨l, ⟨fun a => (tb.isAlgebraic.1 a).tower_top_of_subalgebra_le (B := (ratio_field_of_valuation_conditions D (fun _ => 1) l).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin _ _ ⟨_, _, s _ (valuation_le_height z · i), s 1 fun O => (map_one _).trans_le (height_one_le_derivation_approximation_framework z O), ?_⟩))⟩⟩ m hm
  rw [one_mul, mul_div_cancel_right₀ _ degree_bound_s]

end transcendence_main_conjectures.module_membership_psi.C
