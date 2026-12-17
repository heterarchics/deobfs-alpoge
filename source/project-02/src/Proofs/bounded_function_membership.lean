import Proofs.projection_analyticity
import Proofs.separable_discriminant_topology

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.analytic_root_trivialization
open submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem bounded_function_membership {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {V : structure_with_polynomial_data X n} {f : X → ℂ}
    {F : ι → X → ℂ} (hf : V.monodromy_around_circle f) (hF : ∀ i, V.polynomial_growth_holomorphic (F i)) (h : ∀ x ∈ V.Ω, ‖f x‖ ≤ ∑ i, ‖F i x‖) :
    V.polynomial_growth_holomorphic f := by
  obtain ⟨a, C, -, hb⟩ := analytic_on_uniform_growth_bound hF
  refine ⟨hf, a, Fintype.card ι * C, fun x hx => (mul_le_mul_of_nonneg_left (h x hx) (by positivity)).trans ?_⟩
  rw [Finset.mul_sum, mul_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i x hx

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : structure_with_polynomial_data B 1} {u : B → integral_data k d} {Q : MvPolynomial (Fin 2) ℂ}

theorem polynomial_times_function_membership {f : B → ℂ} (hf : U.polynomial_growth_holomorphic f)
    (h : (discriminant_root_set U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).monodromy_around_circle fun z => f z.1) :
    (discriminant_root_set U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).polynomial_growth_holomorphic fun z => f z.1 := by
  obtain ⟨a, C, hC, hb⟩ := (analytic_on_growth_bound_eventually hf).exists
  obtain ⟨K, hK, hQ⟩ := submodule_generation_predicate.mvpoly_complex_growth_bound Q
  refine analytic_on_of_growth_bound h (a := a) (m := a * (U.Δ.totalDegree + 1) + Q.totalDegree * a) (C := C * K ^ a) fun z hz => ?_
  have h1 := hb z.1 hz.1
  have h2 := projection_degree_bound ![U.p z.1 0, z.2.1]
  have h3 := hQ ![U.p z.1 0, z.2.1]
  have h4 := cone_squared_norm_nonnegativity (U.p z.1)
  rw [projection_first_component] at h2
  have h5 := h4.trans h2
  change ‖MvPolynomial.eval ![U.p z.1 0, z.2.1] (_ * _)‖ ^ a * ‖f z.1‖ ≤ _ * (1 + squared_norm_sum_main_multivariable_approximation ![U.p z.1 0, z.2.1]) ^ _
  rw [map_mul, eval_rename_projection, projection_first_component, norm_mul, mul_pow, mul_right_comm, pow_add, mul_mul_mul_comm, pow_mul _ _ a,
    ← mul_pow]
  exact mul_le_mul (h1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

theorem coordinate_function_membership {Δ : MvPolynomial (Fin 2) ℂ} (hk : 0 < k) (h : (discriminant_root_set U u Δ).monodromy_around_circle fun z => z.2.2)
    (hu : ∀ p, (discriminant_root_set U u Δ).polynomial_growth_holomorphic fun z => (u z.1).1 p) : (discriminant_root_set U u Δ).polynomial_growth_holomorphic fun z => z.2.2 := by
  have hT : (discriminant_root_set U u Δ).polynomial_growth_holomorphic fun z => z.2.1 :=
    regular_function_eq_on (mvpoly_eval_preserves_differentiability (MvPolynomial.X 1)) fun z _ => MvPolynomial.eval_X 1
  refine bounded_function_membership (ι := Option (Option (configuration_type_transcendence_size_parameter_2 k))) (F := fun o z => o.elim 1 fun o =>
    o.elim (z.2.1 ^ (k + 1)) fun p => (u z.1).1 p * z.2.1 ^ (p.1.1 : ℕ)) h ?_ fun z hz => ?_
  · rintro (_ | _ | p)
    exacts [regular_constant_function 1, power_of_bounded_function_is_bounded hT _, bounded_product_v2 (hu p) (power_of_bounded_function_is_bounded hT _)]
  · simpa [Fintype.sum_option] using discriminant_fiber_algebra.root_norm_bound_discriminant_fiber_algebra hk hz.2.2

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.analytic_root_trivialization
