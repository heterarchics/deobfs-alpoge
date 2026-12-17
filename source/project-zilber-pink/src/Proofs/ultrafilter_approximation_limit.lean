module

public import Proofs.indexed_family_kernel_bounds
public import Proofs.stein_inequality_bounds
import Proofs.mixed_remainder_truncation
import Proofs.kernel_distance_telescoping

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace ultrafilter_growth_data
variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_compatible_approximation_ultrafilter_limit_independence {Z Z₂ : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (h₂ : R.indexed_family_independence Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.SubmoduleRelation (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → indexed_integer_family_abbrev, (∀ α, R.SubmoduleRelation (Q α) (Z α) (Z₃ α) ∧ R.SubmoduleRelation (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.indexed_family_independence (s.piecewise Z₃ Z) z ∧ R.indexed_family_independence (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, hC, h1, h2⟩ := kernel_distance_bounds.existence_of_interpolating_function_kernel_distance_bounds h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨hC α, kernel_distance_bounds.congruence_transitive (kernel_distance_bounds.congruence_symmetric (hc α)) (hC α)⟩,
    fun s => ⟨h1 s s.subset_univ, h2 s s.subset_univ⟩⟩

end ultrafilter_growth_data

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)

theorem dist_bound_eventually_indexed_family_kernel {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → indexed_integer_family_abbrev},
      (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) → W.good_function_structure_probabilistic_independence_bounds 𝔖 P → (∀ α, flat_sequence R 𝔖 (z α)) →
      R.indexed_family_independence Z z → R.indexed_family_independence Z₂ z → (∀ α, R.SubmoduleRelation (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (indicator_offset_lift o fun α => k α)))
        (W.ν (.fin P) (W.K Z₂ (indicator_offset_lift o fun α => k α))) ≤ ε * r := by
  classical
  set N : ℝ := (Fintype.card σ : ℝ)
  have hη : 0 < ε / (2 * N + 1) := by positivity
  filter_upwards [kernel_distance_bounds.exists_delta_quadratic_bound (32 * R.n * T * W.total_scale) (64 * R.n ^ 2 * W.total_scale)
    (M := √(N * (T ^ 2 * W.total_scale))) (by positivity) hη] with r ⟨δ, h_delta_nonneg_3, hδ, he⟩
  intro o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  have left_kernel_of_one_minus_eps := (R.left_kernel_of_one_minus_eps.eventually (eventually_ge_atTop 0)).filter_mono R.hU
  obtain ⟨Z₃, hc₃, h_z3_ne_top⟩ := ultrafilter_growth_data.exists_compatible_approximation_ultrafilter_limit_independence h h₂ (fun α i => P i ^ k α) (fun α => by
    filter_upwards [inductive_step_and_zeta_orthogonality.power_exp_bound_inductive_step_and_zeta_orthogonality hP (h.2.1 α) ⌊r * T⌋₊, hP, left_kernel_of_one_minus_eps] with i hi hPi _
    have hp := (Finset.mem_filter.1 hPi).2.pos
    have := Nat.pow_le_pow_right hp (Nat.le_floor (hk α))
    exact ⟨Nat.one_le_pow _ _ hp, le_trans (by gcongr) hi.2⟩) hc
  have hs : √(N * ((r * T) ^ 2 * W.total_scale)) = √(N * (T ^ 2 * W.total_scale)) * r := by
    rw [show N * ((r * T) ^ 2 * W.total_scale) = N * (T ^ 2 * W.total_scale) * r ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hN : 2 * N * (ε / (2 * N + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have := add_le_add (kernel_distance_bounds.dist_bound_via_exponent_weighted_kernels W hP hg hz o k (fun s => (h_z3_ne_top s).1)
    (fun α => (hc₃ α).1) hk h_delta_nonneg_3 (by linarith) (by positivity) (hs ▸ he))
    (kernel_distance_bounds.dist_bound_via_exponent_weighted_kernels W hP hg hz o k (fun s => (h_z3_ne_top s).2) (fun α => (hc₃ α).2) hk h_delta_nonneg_3
    (by linarith) (by positivity) (hs ▸ he))
  exact (dist_triangle_right _ _ _).trans
    (this.trans (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]))

end cone_framework
end entropy_decomposition_determinant.measure_minkowski_constructions
