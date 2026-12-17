module
public import Proofs.sieve_component_reduction
public import Proofs.additive_combinatorics_sieve_15
public import Proofs.weight_perturbation_bounds
public import Proofs.crt_decomposition_fibers

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

theorem main_construction_data_additive_combinatorics_sieve.fiberwise_independence_transfer {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S G : ℝ} (hreg : ultrafilter_growth_data ω S G) {q₁ : ℕ} [NeZero q₁]
    (h_good_regime : parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q₁)) {Z : saturation_set → ZMod q₁} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) {V₂ : saturation_set → ℤ} (hV₂ : Loc V₂)
    {f g : Nat.Primes → ℝ → ℝ≥0} (h_bounded_cond : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)))
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → saturation_set → ZMod ((P : ℕ) ^ 1)),
      valid_modular_assignment (delta_i S) (Sum.elim E E') (Sum.elim (fun _ => inv_apply_2 Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (pair_height_add (fun o (_ : Unit) => inv_apply_2 Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.approximation_with_fixed_radius ω S 1 (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
      (Sum.elim (fun _ => inv_apply_2 Z) (fun _ => V₂)) B e) :
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have card_u_le_card_z : proper_analytic_action_data fun o (_ : Unit) => Z o := equiv_preserves_valid_config one_point_weighted_sum_probabilistic_independence_bounds (Equiv.funUnique Unit (ZMod q₁)).symm
  have hypotheses_imply_all_satisfying : chain_and_tails_property ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) (fun _ => inv_apply_2 Z) :=
    field_ext_transfer_bound hS h_bounded_cond h_good_regime (X := fun _ => Z) card_u_le_card_z
  have h_local_dependence : Loc (inv_apply_2 Z) := one_point_weighted_sum_probabilistic_independence_bounds.1.pair_relation_base fun ω ω' e => by simp [inv_apply_2, e]
  have main_theorem_conjugation_vanishing : chain_and_tails_property ω S 1 (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
      (Sum.elim (fun _ => inv_apply_2 Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact h_local_dependence
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by nlinarith [hreg.2.1, hreg.1, pow_pos (by linarith [hreg.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg main_theorem_conjugation_vanishing hypotheses_imply_all_satisfying hind (by linarith) (by linarith)
  exact main_construction_data_additive_combinatorics_sieve.from_field_galois_approximation h_bounded_cond (X := fun _ => Z) card_u_le_card_z h1

end additive_combinatorics_sieve
