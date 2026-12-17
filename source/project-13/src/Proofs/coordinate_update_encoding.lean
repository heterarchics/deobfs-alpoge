import Proofs.approximation_framework
import Proofs.encoding_approx_entropy
import Proofs.reindex_depends_on

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.tree_node_tree_pullback_submodule
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E

namespace encoding_shift_transport
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def update_add_function (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def split_at_alpha (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def atom_with_mapped_list (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def shift_value_at_alpha (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (atom_with_mapped_list α (0, c.2)), c.2)

theorem update_at_point_inverse (α : σ) (x : σ → ℤ) : atom_with_mapped_list α (split_at_alpha α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [atom_with_mapped_list, split_at_alpha]
  · simp [atom_with_mapped_list, split_at_alpha, hβ]

theorem encoding_commutes_with_shift (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    split_at_alpha α (update_add_function α f x) = shift_value_at_alpha α f (split_at_alpha α x) := by
  refine Prod.ext ?_ ?_
  · show update_add_function α f x α = x α + f (atom_with_mapped_list α (0, fun b => x b))
    rw [update_add_function, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [atom_with_mapped_list, hi']
  · funext b
    show update_add_function α f x b = x b
    rw [update_add_function, Function.update_of_ne b.2]

theorem total_variation_monotone_under_map (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    total_variation_distance μ ν ≤ total_variation_distance (μ.map (split_at_alpha α)) (ν.map (split_at_alpha α)) := by
  haveI : IsProbabilityMeasure (μ.map (split_at_alpha α)) :=
      pushforward_preserves_probability_measure Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (split_at_alpha α)) :=
      pushforward_preserves_probability_measure Measurable.of_discrete
  have h := total_variation_map_le (μ.map (split_at_alpha α)) (ν.map (split_at_alpha α)) (atom_with_mapped_list α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : atom_with_mapped_list α ∘ split_at_alpha α = id := funext fun x => update_at_point_inverse α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem pi_measure_map_factorization (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (split_at_alpha α) =
      (eventually_height_and_prime_bounds_3 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => eventually_height_and_prime_bounds_3 (z b)) := by
  have h := pi_measure_box.pi_measure_map_split (fun β => eventually_height_and_prime_bounds_3 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (fun x => x α) = eventually_height_and_prime_bounds_3 (z α) :=
    (measurePreserving_eval (fun β => eventually_height_and_prime_bounds_3 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => eventually_height_and_prime_bounds_3 (z b) :=
    pi_measure_box.pi_measure_map_embedding_pi_measure_box_2 (fun β => eventually_height_and_prime_bounds_3 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem pi_measure_concentrates_on_l1_ball {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => eventually_height_and_prime_bounds_3 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => eventually_height_and_prime_bounds_3 (w b)) (pi_measure_box.uniform_on_box_complement_zero (w b))]
  simp

end encoding_shift_transport
open encoding_shift_transport

theorem perturbation_bound_trivial : perturbation_bound_approximation_framework := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := measurable_locally_constant_family h.1
  have valuation_bound_submodule_2 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (probabilistic_independence_bounds.Loc.Sub_prod h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have analyticity_hyp : C_measure_equals (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (C_measure_equals Z).map (update_add_function α f) := by
    unfold C_measure_equals
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [update_add_function]
    · simp [update_add_function, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (C_measure_equals Z) := pushforward_preserves_probability_measure hl
  haveI : IsProbabilityMeasure ((C_measure_equals Z).map (update_add_function α f)) :=
    pushforward_preserves_probability_measure Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (update_add_function α f)) :=
    pushforward_preserves_probability_measure Measurable.of_discrete
  rw [analyticity_hyp]
  have h1 : total_variation_distance ((C_measure_equals Z).map (update_add_function α f)) ((Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (update_add_function α f)) ≤ π :=
    (total_variation_map_le _ _ _).trans h.2
  have h2 : total_variation_distance ((Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (update_add_function α f))
      (Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (total_variation_monotone_under_map α _ _).trans ?_
    have e : ((Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (update_add_function α f)).map (split_at_alpha α) =
        ((Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (split_at_alpha α)).map (shift_value_at_alpha α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (encoding_commutes_with_shift α f hf)
    rw [e, pi_measure_map_factorization]
    have hb : (Measure.pi fun b : {b // b ≠ α} => eventually_height_and_prime_bounds_3 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            pi_measure_concentrates_on_l1_ball _
    have hs := total_variation_prod_map_bound (eventually_height_and_prime_bounds_3 (z α)) (eventually_height_and_prime_bounds_3 (z α))
        (Measure.pi fun b : {b // b ≠ α} => eventually_height_and_prime_bounds_3 (z b))
      (fun w x => x + f (atom_with_mapped_list α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (atom_with_mapped_list α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [atom_with_mapped_list, (Real.exp_pos _).le]
          · simpa [atom_with_mapped_list, hβ] using hw' ⟨β, hβ⟩
        refine (kl_shift_bound (z α) (f (atom_with_mapped_list α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (total_variation_triangle _ _ _).trans (add_le_add h1 h2)

end bounded_height_framework.E.tree_node_tree_pullback_submodule
