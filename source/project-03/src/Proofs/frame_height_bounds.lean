module
public import Proofs.frame_embedding_norm
public import Proofs.root_bound_power_sums

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

private theorem exists_local_root_selection_with_bound {D n : ℕ} {u : K} (hu : η.frame_condition_D D u) (hn : η.intermediate_bound ≤ n) :
    ∃ (z : Fin η.intermediate_bound → ℂ) (a₀ : Fin η.intermediate_bound), η.matrix_max_abs_entry v B u = ‖z a₀‖ ∧ (∀ a, ‖z a‖ ≤ ‖z a₀‖) ∧
      ∀ j, j < η.intermediate_bound → ∀ M : ℝ, (∀ i, v ((η.trace_polynomial (u ^ (j + 1))).coeff i) ≤ M) →
        ‖∑ a, z a ^ (j + 1)‖ ≤ (n * D + 1) * M := by
  obtain ⟨φ₀, hφ₀, hsup⟩ := η.frame_sup_norm_attained (v := v) (B := B) u
  have hmem := hφ₀
  simp only [morphism_group, Set.mem_iUnion, Set.mem_Iic, exists_prop] at hmem
  obtain ⟨j₀, sieve_bound, h_mem_snd⟩ := hmem
  obtain ⟨φ, hrange, hφ⟩ := frame_factorization_theorem η v.embedding (liouville_fractional_sequence_transcendental j₀)
  obtain ⟨a₀, ha₀⟩ : φ₀ ∈ Set.range φ := hrange ▸ h_mem_snd
  have h_cone_admissibility : ∀ a, φ a ∈ η.morphism_group v B := fun a =>
    Set.mem_biUnion (Set.mem_Iic.2 sieve_bound) (hrange ▸ Set.mem_range_self a)
  refine ⟨fun a => φ a u, a₀, by simp only [hsup, ha₀], fun a => ?_, fun j hj M hM => ?_⟩
  · simp only [ha₀, ← hsup]
    exact frame_sup_norm_bound (h_cone_admissibility a) u
  have hb := hu.pow (j + 1)
  have hsum : ∑ a, φ a u ^ (j + 1) = ((η.trace_polynomial (u ^ (j + 1))).map v.embedding).eval (pair_index_to_nat j₀) := by
    rw [eval_map, (hφ _ hb.1).1]
    simp only [map_pow]
  rw [hsum]
  have total_coeff_degree : (j + 1) * D ≤ n * D := Nat.mul_le_mul_right _ (by omega)
  push_cast [← Nat.cast_mul]
  refine eval_bound_via_coeff_bound ((natDegree_map_le).trans (hb.poly_degree_bound_Frame.trans total_coeff_degree)) (fun i => ?_) j₀
  rw [coeff_map, InfinitePlace.norm_embedding_eq]
  exact hM i

theorem frame_height_upper_bound {D n : ℕ} {u : K} (hu : η.frame_condition_D D u) (hn : η.intermediate_bound ≤ n) {A : ℝ}
    (h : ∀ j, j < η.intermediate_bound → ∀ i, v ((η.trace_polynomial (u ^ (j + 1))).coeff i) ≤ A) :
    η.matrix_max_abs_entry v B u ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * A)) := by
  obtain ⟨z, a₀, hsup, -, hp⟩ := exists_local_root_selection_with_bound (v := v) (B := B) hu hn
  have hA : 0 ≤ A := (AbsoluteValue.nonneg _ _).trans (h 0 η.degree_positive_Frame 0)
  rw [hsup]
  refine (root_bound_from_power_sums z (A := (n * D + 1) * A) (fun j hj => ?_) a₀).trans ?_
  · exact hp j (by simpa using hj) A (h j (by simpa using hj))
  rw [Fintype.card_fin]
  gcongr
  norm_num

theorem frame_height_bound_with_delta {D n : ℕ} {u : K} (hu : η.frame_condition_D D u) (hn : η.intermediate_bound ≤ n) {δ : ℝ}
    (h : ∀ j, j < η.intermediate_bound → ∀ i, v ((η.trace_polynomial (u ^ (j + 1))).coeff i) ≤ δ * η.matrix_max_abs_entry v B u ^ j) :
    η.matrix_max_abs_entry v B u ≤ (n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * δ) := by
  obtain ⟨z, a₀, hsup, hmax, hp⟩ := exists_local_root_selection_with_bound (v := v) (B := B) hu hn
  have hδ : 0 ≤ δ := (AbsoluteValue.nonneg _ _).trans ((h 0 η.degree_positive_Frame 0).trans (by simp))
  rw [hsup]
  refine (max_root_bound z a₀ hmax (δ := (n * D + 1) * δ) (fun j hj => ?_)).trans ?_
  · have hj' : j < η.intermediate_bound := by simpa using hj
    refine (hp j hj' _ (h j hj')).trans (le_of_eq ?_)
    rw [← hsup]; ring
  rw [Fintype.card_fin]
  gcongr
  norm_num

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
