import Proofs.measurable_closure_axioms
import Proofs.measurable_composition_laws

set_option autoImplicit false
noncomputable section
namespace derivation_frame_existence.primcodable_structure
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure measurability_and_transfer
namespace bounded_rational_combination
variable (K : full_closure_structure) (V : valuation_closure_property) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {J κ : Γ.α → Type} [∀ a, has_injective_code (J a)] [∀ a, Fintype (J a)] [∀ a, has_injective_code (κ a)]
  {b c N : Γ.α → ℕ} {Y : ∀ a, J a → ℂ} {z Q : ∀ a, Fin (c a) → ℂ}
include K

theorem if_then_pick {h : ∀ a, Fin (c a) → κ a → ℂ} {k : ∀ a, Fin (c a) → κ a}
    (hh : vec_2 Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) (hk : flatness_data Γ k) : vec_2 Γ fun a j => h a j (k a j) :=
  measurable_dependent_composition_criterion K fun _ _ m _ hj => (analytic_apply_shift K m hh (vec_val_pair K hj (measurable_apply_x K (value_function_pullback_along_sigma K m hk :) hj :) :) :)

include V
theorem valuation_and_sum_condition (t : adic_completion_fundamentals Γ J) (hb : prime_ideal_with_homogeneous_conditions Γ b) (hc : prime_ideal_with_homogeneous_conditions Γ c) (hN : prime_ideal_with_homogeneous_conditions Γ N) (hY : vec_2 Γ Y) (hz : vec_2 Γ z) (hQ : vec_2 Γ Q) :
    formula_in_context Γ fun a => (∀ j, Val (b a) (Y a) (Q a j)) ∧ (N a : ℂ) = ∑ j, z a j * Q a j := by
  have s1 := forall_measurable K (filtered_measure K hc) (Φ := fun a j => Val (b a) (Y a) (Q a j)) fun Δ σ m j hj =>
    (V Δ (fun e => J (σ e)) (indexed_family_pullback_along_sigma K m t) (fun e => b (σ e)) (fun e => Y (σ e)) (fun e => Q (σ e) (j e)) (natural_transform_pullback_morphism K m hb)
      (analytic_shift_preservation K m hY :) (analytic_apply_shift K m hQ hj :)).1
  have s2 := eq K (matrix_power K hN) (sum_is_type_fn K (filtered_measure K hc) (sigma_fst_U K hz hQ))
  exact and_of_pred K s1 s2

theorem exists_bounded_rational_combination (t : adic_completion_fundamentals Γ J) (hb : prime_ideal_with_homogeneous_conditions Γ b) (hc : prime_ideal_with_homogeneous_conditions Γ c) (hY : vec_2 Γ Y) (hz : vec_2 Γ z) :
    formula_in_context Γ fun a => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j :=
  bounded_nat_quantifier_transfer K hb (Φ := fun a N => 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j)
    fun _ σ m N hN => and_of_pred K (nat_val_le_is_prop K (const_nat_is_pred 1) hN :) (a2_2 K (filtered_measure K (natural_transform_pullback_morphism K m hc))
      (Φ := fun e Q => (∀ j, Val (b (σ e)) (Y (σ e)) (Q j)) ∧ (N e : ℂ) = ∑ j, z (σ e) j * Q j) fun _ _ m' _ hQ =>
        (valuation_and_sum_condition K V (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') t :) (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K m m') hb) (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K m m') hc) (natural_transform_pullback_morphism K m' hN) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K m m') hY :)
          (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K m m') hz :) hQ :))
end bounded_rational_combination

theorem implication_chain_computable_height_bounds_4_3 : full_closure_structure → uniform_bound_properties → valuation_closure_property → indexed_family_closure := by
  intro K _ V Γ ι _ _ t κ _ _ b c y h h' u hb hc hy hh hh'
  refine forall_measurable K (morphism_to_option_family K u hc) (Φ := fun a k => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ,
    (∀ j, Val (b a) (Sum.elim (y a) (Sum.elim (fun j => h a j (k j)) fun j => h' a j (k j))) (Q j)) ∧
      (N : ℂ) = ∑ j, h a j (k j) * Q j) fun Δ σ m k hk => ?_
  have f := filtered_measure K (natural_transform_pullback_morphism K m hc)
  have z := bounded_rational_combination.if_then_pick K (h := fun e => h (σ e)) (analytic_shift_preservation K m hh :) hk
  have z' := bounded_rational_combination.if_then_pick K (h := fun e => h' (σ e)) (analytic_shift_preservation K m hh' :) hk
  have s := bounded_rational_combination.exists_bounded_rational_combination K V (sup_over_finset K (indexed_family_pullback_along_sigma K m t) (sup_over_finset K f f)) (natural_transform_pullback_morphism K m hb) (natural_transform_pullback_morphism K m hc)
    (tuple_l_a_P_Q_R K (indexed_family_pullback_along_sigma K m t) (analytic_shift_preservation K m hy :) (tuple_l_a_P_Q_R K f z z')) z
  exact s

end derivation_frame_existence.primcodable_structure
