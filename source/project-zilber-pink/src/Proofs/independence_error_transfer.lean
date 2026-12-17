module
public import Proofs.rational_approx_existence
public import Proofs.field_galois_approximation_transfer
public import Proofs.field_ext_decoding_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_construction_data_additive_combinatorics_sieve.fiberwise_independence_transfer {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G)
    {β : L ≃ₐ[ℚ] L} {q₁ : ℕ} [NeZero q₁] (h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q₁)) {Z : saturation_set → uniform_ball w.D q₁}
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z) {V₂ : saturation_set → 𝓞 L} (hV₂ : Loc V₂) {f g : Nat.Primes → ℝ → ℝ≥0}
    (h_bounded_cond : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)))
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → saturation_set → ZMod ((P : ℕ) ^ 1)),
      w.valid_modular_assignment P 1 (delta_i S) (Sum.elim E E') (Sum.elim (fun _ => w.twisted_module_map β Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (pair_height_add (fun o (_ : Unit) => w.twisted_module_map β Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.approximation_with_fixed_radius ω S 1 (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
      (Sum.elim (fun _ => w.twisted_module_map β Z) (fun _ => V₂)) B e) :
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) β (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have card_u_le_card_z : proper_analytic_action_data fun o (_ : Unit) => Z o := equiv_preserves_valid_config one_point_weighted_sum_probabilistic_independence_bounds (Equiv.funUnique Unit (uniform_ball w.D q₁)).symm
  have hypotheses_imply_all_satisfying : w.chain_and_tails_property ω S 1 (fun P (_ : Unit) => zero_or_gamma_selector (f P)) (fun _ => w.twisted_module_map β Z) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.field_ext_transfer_bound w hS hreg.2.1 h_bounded_cond h_good_regime (X := fun _ => Z) card_u_le_card_z
  have h_local_dependence : Loc (w.twisted_module_map β Z) := one_point_weighted_sum_probabilistic_independence_bounds.1.pair_relation_base fun ω ω' e => by simp [main_construction_data_additive_combinatorics_sieve.twisted_module_map, e]
  have main_theorem_conjugation_vanishing : w.chain_and_tails_property ω S 1 (fun P => Sum.elim (fun (_ : Unit) => zero_or_gamma_selector (f P)) (fun (_ : Unit) => zero_or_gamma_selector (g P)))
      (Sum.elim (fun _ => w.twisted_module_map β Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact h_local_dependence
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by
    nlinarith [hreg.1.2.1, hreg.1.1, pow_pos (by linarith [hreg.1.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg main_theorem_conjugation_vanishing hypotheses_imply_all_satisfying hind (by linarith) (by linarith)
  exact main_construction_data_additive_combinatorics_sieve.from_field_galois_approximation h_bounded_cond hreg.2.1 (X := fun _ => Z) card_u_le_card_z h1

end additive_combinatorics_sieve.Field.field_galois_approximation
