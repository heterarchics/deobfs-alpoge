import Proofs.root_separation
import Proofs.compact_discriminant_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.log_sum_asymptotic_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem sum_over_nth_roots_log_bound {e : ℕ} (he : 0 < e) {u : ℂ → ℝ} {a c : ℝ}
    (hu : ∀ᶠ s in 𝓝[≠] (0 : ℂ), |u s - a * Real.log (‖s‖ ^ 2)| ≤ c) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), |∑ s ∈ Polynomial.nthRootsFinset e t, u s - a * Real.log (‖t‖ ^ 2)| ≤ e * c := by
  obtain ⟨ρ, hA, hρ⟩ := ((punctured_disk_root_topology.punctured_ball_eventually_subset he hu).and self_mem_nhdsWithin).exists
  filter_upwards [punctured_disk_root_topology.punctured_ball_in_punctured_nhds one_pos hρ] with t ht
  have hcard := punctured_disk_root_topology.nth_roots_finset_card_punctured_disk_root_topology he ht.1
  have coroot_commutes_with_other_e : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have hsum : a * Real.log (‖t‖ ^ 2) = ∑ s ∈ Polynomial.nthRootsFinset e t, a * Real.log (‖s‖ ^ 2) := by
    rw [Finset.sum_congr rfl (g := fun _ => a * Real.log (‖t‖ ^ 2) / e) fun s hs => by
      rw [← (Polynomial.mem_nthRootsFinset he t).1 hs, norm_pow, pow_right_comm, Real.log_pow _ e]
      field_simp]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ coroot_commutes_with_other_e]
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ c fun s hs => hA ?_).trans_eq ?_)
  · have hs' := (Polynomial.mem_nthRootsFinset he t).1 hs
    refine ⟨fun h0 => ht.1 (by rw [← hs', h0, zero_pow he.ne']), ?_⟩
    rw [← norm_pow, hs']
    simpa using ht.2
  · rw [hcard, nsmul_eq_mul]

theorem asymptotic_log_sum_bound (h : C.chart_parametrization_condition β e σ r) {φ : X → ℝ} {a : Fin k → ℝ}
    (ha : ∀ i, log_growth_condition_height_bound_conjectures_3 (σ i) φ (a i)) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) : ∃ c, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
    |∑ᶠ x ∈ C.fiber_of_p (fun _ => branch_map b 1 t), φ x - (∑ i with β i = b, a i) * Real.log (‖t‖ ^ 2)| ≤ c := by
  choose c hc using ha
  refine ⟨∑ i with β i = b, e i * c i, ?_⟩
  filter_upwards [punctured_disk_root_topology.punctured_ball_in_punctured_nhds one_pos h.1,
    eventually_all.2 fun i => sum_over_nth_roots_log_bound (h.2.2.1 i).1 (hc i)] with t ht hi
  rw [punctured_disk_root_topology.finsum_roots_decomposition h hb ht, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)

theorem compact_uniform_bound_log_sum_asymptotic_bounds (sh : covering_basic_properties) (hC : C.valid_branch_chart) {K : Set ℂ} (hK : IsCompact K)
    (hΔ : ∀ z ∈ K, MvPolynomial.eval (fun _ => z) C.Δ ≠ 0) {φ : X → ℝ} (hφ : ContinuousOn φ C.Ω) :
    ∃ c, ∀ z ∈ K, |∑ᶠ x ∈ C.fiber_of_p (fun _ => z), φ x| ≤ c :=
  hK.exists_bound_of_continuousOn ((fiberwise_sum_continuous sh hC hφ).comp
    (f := fun (z : ℂ) (_ : Fin 1) => z) (by fun_prop) hΔ)

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.log_sum_asymptotic_bounds
