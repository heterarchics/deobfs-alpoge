import Proofs.gaussian_measure_approximation_2
import Proofs.local_approximation
import Proofs.reindex_depends_on
import Proofs.uniform_measure_variation
import Proofs.pi_measure_box_reindex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.UniformSpace.Uniformizable

open MeasureTheory
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

def entropy_update_bound_multivariate_polynomial_homogeneous : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_field_index)
  (z : σ → ℝ) (π : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z
      (π + 2 * N / Real.exp (z α))

def entropy_swap_bound : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → integer_field_index)
  (z : σ → ℝ) (π : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ,
  gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (linear_combination_update_multivariate_polynomial_homogeneous Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

private theorem total_variation_distance_invariant_under_equivalence {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ B) :
    total_variation_distance μ ν ≤ total_variation_distance (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    total_variation_map_le (μ.map e) (ν.map e) e.symm

private theorem pi_measure_split_at {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℝ)
    (α : σ) : (Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (Equiv.funSplitAt α ℤ) =
      (eventually_height_and_prime_bounds_3 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => eventually_height_and_prime_bounds_3 (z b)) := by
  have h := pi_measure_box.pi_measure_map_split (fun β => eventually_height_and_prime_bounds_3 (z β)) α (Subtype.val : {b // b ≠ α} → σ)
    fun b => b.2
  have h' : (Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => eventually_height_and_prime_bounds_3 (z b) :=
    pi_measure_box.pi_measure_map_embedding_pi_measure_box_2 _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => eventually_height_and_prime_bounds_3 (z β)) α).map_eq, h'] at h
  exact h

private theorem exponential_tail_measure_zero {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => eventually_height_and_prime_bounds_3 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => eventually_height_and_prime_bounds_3 (w b)) (pi_measure_box.uniform_on_box_complement_zero (w b))]
  simp

theorem entropy_update_bound_proved : entropy_update_bound_multivariate_polynomial_homogeneous := by
  intro σ _ _ Z z π h α f hf N hN
  have valuation_bound_submodule_2 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => eventually_height_and_prime_bounds_3 (z β)
  set s := Equiv.funSplitAt α ℤ
  set g : (σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α + f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (probabilistic_independence_bounds.Loc.Sub_prod h.1).comp fun v : σ → ℤ => v β + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl := measurable_locally_constant_family h.1
  have analyticity_hyp : gaussian_measure_on_integer_field (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (gaussian_measure_on_integer_field Z).map g := by
    rw [gaussian_measure_on_integer_field, gaussian_measure_on_integer_field, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  have hshift : total_variation_distance (P.map g) P ≤ 2 * N / Real.exp (z α) := by
    have hsg : (P.map g).map s = (P.map s).map fun c => (c.1 + f (s.symm (0, c.2)), c.2) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext v
      refine Prod.ext ?_ (funext fun b => ?_)
      · simp only [Function.comp_apply, g, s, Equiv.funSplitAt_apply, Function.update_self]
        congr 1
        refine hf fun β hβ => ?_
        simp [Set.mem_compl_singleton_iff.mp hβ]
      · simp [g, s, Function.update_of_ne b.2]
    refine (total_variation_distance_invariant_under_equivalence _ _ s).trans ?_
    rw [hsg, pi_measure_split_at]
    have hs := total_variation_prod_map_bound (eventually_height_and_prime_bounds_3 (z α)) (eventually_height_and_prime_bounds_3 (z α))
      (Measure.pi fun b : {b // b ≠ α} => eventually_height_and_prime_bounds_3 (z b)) (fun w x => x + f (s.symm (0, w)))
      {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (kl_shift_bound (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [exponential_tail_measure_zero, add_zero] at hs
  have : IsProbabilityMeasure (gaussian_measure_on_integer_field Z) := by unfold gaussian_measure_on_integer_field; infer_instance
  rw [analyticity_hyp]
  exact (total_variation_triangle _ _ _).trans (add_le_add ((total_variation_map_le _ _ _).trans h.2) hshift)

theorem entropy_swap_bound_proved : entropy_swap_bound := by
  intro σ _ _ Z z π h α γ kernel_nonzero χ
  have key := entropy_update_bound_proved Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr kernel_nonzero.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) fun v boolean_component_weight => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (boolean_component_weight γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [linear_combination_update_multivariate_polynomial_homogeneous] using key

end multivariate_polynomial_homogeneous
