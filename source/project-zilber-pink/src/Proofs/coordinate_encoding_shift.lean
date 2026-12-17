import Proofs.approximation_framework
import Proofs.encoding_approx_entropy
import Proofs.coordinate_dependence_reindex

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E

namespace row_operation_property
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def update_add_function (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def split_at_alpha (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def update_at_point (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ := fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def foldr_update (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (update_at_point α (0, c.2)), c.2)

theorem update_at_point_inverse (α : σ) (x : σ → ℤ) : update_at_point α (split_at_alpha α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [update_at_point, split_at_alpha]
  · simp [update_at_point, split_at_alpha, hβ]

theorem encoding_commutes_with_shift (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    split_at_alpha α (update_add_function α f x) = foldr_update α f (split_at_alpha α x) := by
  refine Prod.ext ?_ ?_
  · show update_add_function α f x α = x α + f (update_at_point α (0, fun b => x b))
    rw [update_add_function, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [update_at_point, hi']
  · funext b
    show update_add_function α f x b = x b
    rw [update_add_function, Function.update_of_ne b.2]

theorem transport_inequality_under_encoding (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    trace_sequence μ ν ≤ trace_sequence (μ.map (split_at_alpha α)) (ν.map (split_at_alpha α)) := by
  haveI : IsProbabilityMeasure (μ.map (split_at_alpha α)) := pushforward_preserves_probability_measure Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (split_at_alpha α)) := pushforward_preserves_probability_measure Measurable.of_discrete
  have h := total_variation_map_leq (μ.map (split_at_alpha α)) (ν.map (split_at_alpha α)) (update_at_point α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : update_at_point α ∘ split_at_alpha α = id := funext fun x => update_at_point_inverse α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem pi_measure_map_decomposition (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)).map (split_at_alpha α) =
      (uniform_measure_on_symmetric_interval (z α)).prod (Measure.pi fun b : {b // b ≠ α} => uniform_measure_on_symmetric_interval (z b)) := by
  have h := pi_measure_box.pi_measure_split_coordinate (fun β => uniform_measure_on_symmetric_interval (z β)) α (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)).map (fun x => x α) = uniform_measure_on_symmetric_interval (z α) :=
    (measurePreserving_eval (fun β => uniform_measure_on_symmetric_interval (z β)) α).map_eq
  have h2 : (Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => uniform_measure_on_symmetric_interval (z b) :=
    pi_measure_box.pi_measure_map_embedding_pi_measure_box_3 (fun β => uniform_measure_on_symmetric_interval (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem pi_measure_concentrates_on_l1_ball {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => uniform_measure_on_symmetric_interval (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => uniform_measure_on_symmetric_interval (w b)) (pi_measure_box.uniform_on_box_large_values_zero (w b))]
  simp

end row_operation_property
open row_operation_property

theorem approximation_update_dependent_function_encoding_approximation_entropy : approximation_update_dependent_function_approximation_framework := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := measurable_indexed_local_process h.1
  have valuation_bound_submodule_2 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (probabilistic_independence_bounds.Loc.iInf_mem_x h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have analyticity_hyp_2 : measure_m_equals_opaque_constant (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) = (measure_m_equals_opaque_constant Z).map (update_add_function α f) := by
    unfold measure_m_equals_opaque_constant
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [update_add_function]
    · simp [update_add_function, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (measure_m_equals_opaque_constant Z) := pushforward_preserves_probability_measure hl
  haveI : IsProbabilityMeasure ((measure_m_equals_opaque_constant Z).map (update_add_function α f)) :=
    pushforward_preserves_probability_measure Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)).map (update_add_function α f)) :=
    pushforward_preserves_probability_measure Measurable.of_discrete
  rw [analyticity_hyp_2]
  have h1 : trace_sequence ((measure_m_equals_opaque_constant Z).map (update_add_function α f)) ((Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)).map (update_add_function α f)) ≤ π :=
    (total_variation_map_leq _ _ _).trans h.2
  have h2 : trace_sequence ((Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)).map (update_add_function α f)) (Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (transport_inequality_under_encoding α _ _).trans ?_
    have e : ((Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)).map (update_add_function α f)).map (split_at_alpha α) =
        ((Measure.pi fun β => uniform_measure_on_symmetric_interval (z β)).map (split_at_alpha α)).map (foldr_update α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (encoding_commutes_with_shift α f hf)
    rw [e, pi_measure_map_decomposition]
    have hb : (Measure.pi fun b : {b // b ≠ α} => uniform_measure_on_symmetric_interval (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 := pi_measure_concentrates_on_l1_ball _
    have hs := prod_map_swap_bound (uniform_measure_on_symmetric_interval (z α)) (uniform_measure_on_symmetric_interval (z α)) (Measure.pi fun b : {b // b ≠ α} => uniform_measure_on_symmetric_interval (z b))
      (fun w x => x + f (update_at_point α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) := fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (update_at_point α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [update_at_point, (Real.exp_pos _).le]
          · simpa [update_at_point, hβ] using hw' ⟨β, hβ⟩
        refine (transport_shift_bound_measure_minkowski_constructions (z α) (f (update_at_point α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (total_variation_triangle_inequality _ _ _).trans (add_le_add h1 h2)

end bounded_height_framework.E.tree_node_tree_pullback_submodule
