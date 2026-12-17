module

public import Proofs.field_structure_module_gen
public import Proofs.gluon_element_construction
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exceptional_set_bound_measure_distance_cardinality_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → product_finite_type → vec_mod_q w.D ω} (hG : field_structure_predicates K reindexed_Q a Λ X pos ω W) (α : κ) :
    probability_x (fun o => compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α)) o ≠ compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) ≤ sc.τ / 4 := by
  have hc : extend_family_by_positions w X pos W (pos α) = w.elementary_row_map 1 (X (pos α)) (w.twisted_module_map 1 (W α)) := by
    unfold extend_family_by_positions
    split_ifs with h
    · rw [show h.choose = α from hG.inj h.choose_spec]
    · exact absurd ⟨α, rfl⟩ h
  have h_ratio_le : uniform_random_variable (shifted_pair (X (pos α)) (W α)) := by
    let f : ((∀ γ, vec_mod_q w.D (reindexed_Q γ)) × (κ → vec_mod_q w.D ω)) →+ vec_mod_q w.D (reindexed_Q (pos α)) × vec_mod_q w.D ω :=
      ((Pi.evalAddMonoidHom (fun γ => vec_mod_q w.D (reindexed_Q γ)) (pos α)).comp (AddMonoidHom.fst _ _)).prod
        ((Pi.evalAddMonoidHom (fun _ : κ => vec_mod_q w.D ω) α).comp (AddMonoidHom.snd _ _))
    have hf : Function.Surjective f := by
      rintro ⟨x, y⟩
      refine ⟨(Function.update 0 (pos α) x, Function.update 0 α y), ?_⟩
      simp [f]
    exact uniform_random_variable.comp hG.proper_analytic_action_22 (surjective_add_hom_is_measurable f hf)
  have boolean_component_weight := gluon_element_construction.off_diagonal_bound w h_ratio_le 1
  simp only [Int.cast_one, one_mul, Int.natAbs_one, Nat.cast_one, mul_one] at boolean_component_weight
  have hQ : (0 : ℝ) < reindexed_Q (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : (Fintype.card w.D : ℝ) * ω / reindexed_Q (pos α) ≤ sc.τ / 4 := by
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
