module

public import Proofs.field_structure_predicates
public import Proofs.gluon_element_bounds
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exceptional_set_bound_measure_distance_cardinality_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) (α : κ) :
    probability_x (fun o => compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α)) o ≠ compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) ≤ sc.τ / 4 := by
  have hc : extend_family_by_positions w X pos W (pos α) = w.elementary_row_map 1 (X (pos α)) (w.twisted_module_map 1 (W α)) := by
    unfold extend_family_by_positions
    split_ifs with h
    · rw [show h.choose = α from hG.inj h.choose_spec]
    · exact absurd ⟨α, rfl⟩ h
  have h_ratio_le : proper_analytic_action_data (pair_height_add (X (pos α)) (W α)) := by
    let f : ((∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) × (κ → uniform_ball w.D ω)) →+ uniform_ball w.D (algebraic_closure_Q_in_C (pos α)) × uniform_ball w.D ω :=
      ((Pi.evalAddMonoidHom (fun γ => uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos α)).comp (AddMonoidHom.fst _ _)).prod
        ((Pi.evalAddMonoidHom (fun _ : κ => uniform_ball w.D ω) α).comp (AddMonoidHom.snd _ _))
    have hf : Function.Surjective f := by
      rintro ⟨x, y⟩
      refine ⟨(Function.update 0 (pos α) x, Function.update 0 α y), ?_⟩
      simp [f]
    exact proper_analytic_action_data.comp hG.proper_analytic_action_13 (surjective_add_hom_is_measurable f hf)
  have boolean_component_weight := gluon_element_construction.off_diagonal_bound w h_ratio_le 1
  simp only [Int.cast_one, one_mul, Int.natAbs_one, Nat.cast_one, mul_one] at boolean_component_weight
  have hQ : (0 : ℝ) < algebraic_closure_Q_in_C (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : (Fintype.card w.D : ℝ) * ω / algebraic_closure_Q_in_C (pos α) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ hQ]
    have := hG.side α
    linarith only [this]
  refine le_trans ?_ (boolean_component_weight.trans hb)
  unfold probability_x
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro he
  apply ho
  simp only [compose_projection_inclusion, hc, he, map_add]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
