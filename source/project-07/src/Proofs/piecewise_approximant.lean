module

public import Proofs.orthogonal_family_decomposition
public import Proofs.stein_distance_perturbation
import Proofs.congruence_mod_componentwise
import Proofs.kernel_distance_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace ultrafilter_growth_data
variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem existence_of_piecewise_approximant {Z Z₂ : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (h₂ : R.indexed_family_independence Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.sub_module_monotone_structure (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → indexed_integer_family_abbrev, (∀ α, R.sub_module_monotone_structure (Q α) (Z α) (Z₃ α) ∧ R.sub_module_monotone_structure (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.indexed_family_independence (s.piecewise Z₃ Z) z ∧ R.indexed_family_independence (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, geometric_decay_term_power_sum_bounds, morphism_evaluation_at_points, h_decay⟩ := kernel_distance_bounds.exists_coupling_piecewise h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨geometric_decay_term_power_sum_bounds α, kernel_distance_bounds.relation_transitive_kernel_distance_bounds (kernel_distance_bounds.relation_symmetric_kernel_distance_bounds (hc α)) (geometric_decay_term_power_sum_bounds α)⟩,
    fun s => ⟨morphism_evaluation_at_points s s.subset_univ, h_decay s s.subset_univ⟩⟩

end ultrafilter_growth_data

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)

theorem distance_bound_for_approximants_indexed_family_kernel {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → indexed_integer_family_abbrev}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) → W.good_function_structure_probabilistic_independence_bounds 𝔖 P → (∀ α, tower_data_probabilistic_independence_bounds R 𝔖 (z α)) → R.indexed_family_independence Z z →
      R.indexed_family_independence Z₂ z → (∀ α, R.sub_module_monotone_structure (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (lifted_indicator o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (lifted_indicator o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [kernel_distance_bounds.asymptotic_delta_existence (32 * R.n * T * W.total_scale) (64 * R.n ^ 2 * W.total_scale)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.total_scale))) hη] with r ⟨δ, h_delta_nonneg, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, geometric_decay_term_power_sum_bounds, hC⟩ := ultrafilter_growth_data.existence_of_piecewise_approximant h h₂ _ (fun α => inductive_step_and_zeta_orthogonality.eventually_pow_le_exp_bound hP (h.2.1 α) (k α)) hc
  have h_delta_prime_bound : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.total_scale ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.total_scale)) = √(Fintype.card σ * (T ^ 2 * W.total_scale)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := kernel_distance_bounds.composite_distance_bound W hP hg hz o k (fun s => (hC s).1) (fun α => (geometric_decay_term_power_sum_bounds α).1) hk h_delta_nonneg h_delta_prime_bound (by positivity) he
  have right := kernel_distance_bounds.composite_distance_bound W hP hg hz o k (fun s => (hC s).2) (fun α => (geometric_decay_term_power_sum_bounds α).2) hk h_delta_nonneg h_delta_prime_bound (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp

end cone_framework
end entropy_decomposition_determinant.measure_minkowski_constructions
