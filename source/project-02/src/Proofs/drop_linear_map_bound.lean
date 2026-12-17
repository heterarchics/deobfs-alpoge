import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

namespace bounded_height_framework.reduced_basis_valuation

open Module
open scoped NNReal

namespace drop_function_lattice

theorem drop_zero_rank_eq_one {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν : V → ℝ≥0) {r : ℕ}
    (e : Fin r → V) (hr : r = 0) : atom_2 Ω ν e = 1 := by
  subst hr
  simp [atom_2]

theorem drop_bot_eq_zero {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) :
    drop ν ν' (⊥ : Submodule Ω V) = 0 := by
  unfold drop
  rw [drop_zero_rank_eq_one ν _ (finrank_bot Ω V), drop_zero_rank_eq_one ν' _ (finrank_bot Ω V), sub_self]

theorem root_bound_with_factor_two (hN : valuation_lattice_structure_implication) {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [AddCommGroup V'] [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
    (f : V →ₗ[Ω] V') (W : Submodule Ω V) (φ : ℝ≥0) (hW : has_orthogonal_basis b ν W) (hW' : has_orthogonal_basis b ν' (W.map f))
    (hφ : 0 < φ) (hle : ∀ v ∈ W, ν' (f v) ≤ φ * ν v) :
    neg_log (atom_2 Ω (derivation_quotient_rule_derivation_quotient_extension ν f W) (lift_to_extended_index (W.map f))) + finrank Ω (W.map f) * neg_log φ ≤
      neg_log (atom_2 Ω ν' (lift_to_extended_index (W.map f))) := by
  obtain ⟨hq, hex⟩ := (hN Ω V V' b).valuation_preserved_2 ν f W hW
  have key : ∀ y ∈ W.map f, φ⁻¹ * ν' y ≤ derivation_quotient_rule_derivation_quotient_extension ν f W y := by
    intro y hy
    obtain ⟨v, frame_derivative_formula, rfl, h_val_pos⟩ := hex y hy
    rw [← h_val_pos, inv_mul_le_iff₀ hφ]
    exact hle v frame_derivative_formula
  have h := (hN Ω V' V' b).lattice_valuation_bound (derivation_quotient_rule_derivation_quotient_extension ν f W) ν' (W.map f) ⊥ φ⁻¹ hq hW' bot_le (inv_pos.mpr hφ) key
  rw [drop_bot_eq_zero, finrank_bot, valuation_inv_reduced_basis_valuation] at h
  simp only [drop] at h
  push_cast at h
  linarith

end drop_function_lattice

open drop_function_lattice in
theorem prop_m_holds_reduced_basis_valuation : prop_m_reduced_basis_valuation := by
  intro hN hM _ hB hQ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' f W φ hν hν' hφ phi_comp_i_eq_s hle
  have hML := hM L Ω t hb
  obtain ⟨hμ, h_mu_exists_2⟩ := hQ L Ω t hb V V' V'' ν f W hν
  have hfin : FiniteDimensional Ω (W.map f) := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, homogeneous_submodule_as_span⟩ := basis_linear_independent_and_spans (W.map f)
  have mu_factor : admissible_norm (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (Submodule.span Ω (Set.range (lift_to_extended_index (W.map f)))) := by
    rw [homogeneous_submodule_as_span]; exact hμ
  have h_admissible_norm : admissible_norm ν' (Submodule.span Ω (Set.range (lift_to_extended_index (W.map f)))) := by
    rw [homogeneous_submodule_as_span]; exact hν'
  have h1 := (hB L Ω t hb V' V' V'' (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) _ _ mu_factor hi).1
  have h2 := (hB L Ω t hb V' V' V'' ν' _ _ h_admissible_norm hi).1
  have h_remaining_assumption : finite_dg_structure fun b : ring_hom_data L t => (finrank Ω (W.map f) : ℝ) * neg_log (φ b) :=
    finite_dg_structure.map₂ hML.both (fun x _ => (finrank Ω (W.map f) : ℝ) * x) (by simp) phi_comp_i_eq_s phi_comp_i_eq_s
  have hsum : finite_dg_structure fun b : ring_hom_data L t =>
      neg_log (atom_2 Ω (derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (lift_to_extended_index (W.map f))) + (finrank Ω (W.map f) : ℝ) * neg_log (φ b) :=
    finite_dg_structure.map₂ hML.both (fun x y => x + y) (by simp) h1 h_remaining_assumption
  have hmono := hML.integral_axioms_2.mono hML.both hsum h2 fun b =>
    root_bound_with_factor_two hN b.1 (ν b) (ν' b) f W (φ b) (hν.1 b) (hν'.1 b) (hφ b) (hle b)
  have bound_add_diophantine_approximation_bounds_7 := hML.integral_axioms_2.add _ _ h1 h_remaining_assumption
  have aeval_homogeneous_scaling_span_integrality_transcendence := hML.integral_axioms_2.smul (finrank Ω (W.map f) : ℝ) _ phi_comp_i_eq_s
  rw [← h_mu_exists_2]
  unfold volume_of_submodule
  have e1 : (step_mean fun b : ring_hom_data L t =>
      neg_log (atom_2 Ω (derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (lift_to_extended_index (W.map f))) + (finrank Ω (W.map f) : ℝ) * neg_log (φ b)) =
      step_mean (fun b : ring_hom_data L t => neg_log (atom_2 Ω (derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (lift_to_extended_index (W.map f)))) +
        (finrank Ω (W.map f) : ℝ) * step_mean (fun b : ring_hom_data L t => neg_log (φ b)) := by
    rw [← aeval_homogeneous_scaling_span_integrality_transcendence]
    exact bound_add_diophantine_approximation_bounds_7
  linarith

end bounded_height_framework.reduced_basis_valuation
