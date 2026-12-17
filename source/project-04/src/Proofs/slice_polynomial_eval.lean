import Proofs.sum_sq_norms_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {n : ℕ}

def unit_graph_submodule (a : complex_vector_main_multivariable_approximation (n + 1)) (z : complex_vector_main_multivariable_approximation n) : complex_vector_main_multivariable_approximation (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * z i) z

theorem cons_polynomial_eval_tail (a : complex_vector_main_multivariable_approximation (n + 1)) (z : complex_vector_main_multivariable_approximation n) : Fin.tail (unit_graph_submodule a z) = z := by
  simp [unit_graph_submodule]

theorem cons_polynomial_eval_differentiable_first (a : complex_vector_main_multivariable_approximation (n + 1)) : Differentiable ℂ (unit_graph_submodule a) := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [unit_graph_submodule, Fin.cons_zero]; fun_prop
  · simp only [unit_graph_submodule, Fin.cons_succ]; fun_prop

theorem cons_polynomial_eval_differentiable_second (z : complex_vector_main_multivariable_approximation n) : Differentiable ℂ fun a : complex_vector_main_multivariable_approximation (n + 1) => unit_graph_submodule a z := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [unit_graph_submodule, Fin.cons_zero]; fun_prop
  · simp only [unit_graph_submodule, Fin.cons_succ]; fun_prop

theorem cons_polynomial_eval_single_zero_recovers (ξ : complex_vector_main_multivariable_approximation (n + 1)) : unit_graph_submodule (Pi.single 0 (ξ 0)) (Fin.tail ξ) = ξ := by
  simp [unit_graph_submodule]

theorem cons_polynomial_eval_additive_second (a : complex_vector_main_multivariable_approximation (n + 1)) (u v : complex_vector_main_multivariable_approximation n) (s : ℂ) : unit_graph_submodule a (u + s • v) =
    unit_graph_submodule a u + s • (Fin.cons (∑ i : Fin n, a i.succ * v i) v : complex_vector_main_multivariable_approximation (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [unit_graph_submodule, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc, mul_left_comm]
  · simp [unit_graph_submodule]

theorem slice_norm_monotone (a : complex_vector_main_multivariable_approximation (n + 1)) (z : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation z ≤ squared_norm_sum_main_multivariable_approximation (unit_graph_submodule a z) := by
  simp [unit_graph_submodule, squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ]

theorem slice_norm_bounded_by_constant (a : complex_vector_main_multivariable_approximation (n + 1)) : ∃ K ≥ (1 : ℝ), ∀ z, 1 + squared_norm_sum_main_multivariable_approximation (unit_graph_submodule a z) ≤ K * (1 + squared_norm_sum_main_multivariable_approximation z) := by
  refine ⟨1 + squared_norm_sum_main_multivariable_approximation a, by linarith [cone_squared_norm_nonnegativity a], fun z => ?_⟩
  have h1 : ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ≤
      ∑ j : Fin (n + 1), ‖a j‖ * (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j := by
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans ?_
    simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le (a (Fin.succ i)) (z i))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖)
    (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ)
  have h3 : ∑ j, (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j ^ 2 = 1 + squared_norm_sum_main_multivariable_approximation z := by
    simp [squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ]
  have h4 : squared_norm_sum_main_multivariable_approximation (unit_graph_submodule a z) = ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ^ 2 + squared_norm_sum_main_multivariable_approximation z := by
    simp [unit_graph_submodule, squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ]
  have h5 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [h3] at h5
  rw [h4]
  change _ ≤ squared_norm_sum_main_multivariable_approximation a * _ at h5
  linarith

variable {X : Type} (U : structure_with_polynomial_data X (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1))

theorem slice_discriminant_eval_covering_map_analytic_foundations (z : complex_vector_main_multivariable_approximation n) : MvPolynomial.eval z (U.slice a).Δ = MvPolynomial.eval (unit_graph_submodule a z) U.Δ := by
  have : ∀ j, MvPolynomial.eval z ((Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n,
      MvPolynomial.C (a i.succ) * MvPolynomial.X i) MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) j) =
      unit_graph_submodule a z j := Fin.cases (by simp [unit_graph_submodule]) (by simp [unit_graph_submodule])
  change MvPolynomial.eval z (MvPolynomial.aeval _ U.Δ) = _
  induction U.Δ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, this]

theorem slice_domain_characterization (x : X) : x ∈ (U.slice a).Ω ↔ x ∈ U.Ω ∧ unit_graph_submodule a ((U.slice a).p x) = U.p x := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (congrFun h 0).symm⟩
  have : unit_graph_submodule a ((U.slice a).p x) = Fin.cons (U.p x 0) (Fin.tail (U.p x)) := by
    rw [h]; rfl
  rw [this, Fin.cons_self_tail]

theorem slice_commutes (z : complex_vector_main_multivariable_approximation n) : (U.slice a).fiber_of_p z = U.fiber_of_p (unit_graph_submodule a z) := by
  ext x
  simp only [structure_with_polynomial_data.fiber_of_p, mem_inter_iff, slice_domain_characterization, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, h'⟩, rfl⟩
    exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩
    have : (U.slice a).p x = z := by
      change Fin.tail (U.p x) = z
      rw [h', cons_polynomial_eval_tail]
    exact ⟨⟨h, by rw [this, h']⟩, this⟩

theorem slice_preserves_covering_map_analytic_foundations [TopologicalSpace X] {O : Set (complex_vector_main_multivariable_approximation (n + 1))} {σ : complex_vector_main_multivariable_approximation (n + 1) → X} (h : U.local_section O σ) :
    (U.slice a).local_section (unit_graph_submodule a ⁻¹' O) (σ ∘ unit_graph_submodule a) := by
  have hc := (cons_polynomial_eval_differentiable_first a).continuous
  refine ⟨h.1.preimage hc, h.2.1.comp hc.continuousOn fun _ hz => hz, fun z hz => ?_⟩
  have : σ (unit_graph_submodule a z) ∈ (U.slice a).fiber_of_p z := by
    rw [slice_commutes]
    exact h.2.2 _ hz
  exact this

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
