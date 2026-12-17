module
public import Proofs.energy_cone_scaling_bounds
public import Proofs.matrix_map_step_indicator
public import Proofs.relation_map_invariance
public import Proofs.polynomial_coeff_identities
import Proofs.submodule_relation_lattice

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]


theorem binomial_diagonal_one (J : ℕ) : identity_matrix_exponential_sum_lattice_energy J J = 1 := by
  ext r i
  simp [identity_matrix_exponential_sum_lattice_energy, Matrix.one_apply, Fin.ext_iff]

theorem binomial_recurrence {J N : ℕ} (h : J ≤ N) : identity_matrix_exponential_sum_lattice_energy J (N + 1) = identity_matrix_exponential_sum_lattice_energy N (N + 1) * identity_matrix_exponential_sum_lattice_energy J N := by
  ext r i
  simp only [identity_matrix_exponential_sum_lattice_energy, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro j _ hj
    have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [hji]
  · simp

theorem binomial_column_identity (N : ℕ) : identity_matrix_exponential_sum_lattice_energy N (N + 1) = bidiagonal_matrix (1 : ℤ) 1 N - bidiagonal_matrix (1 : ℤ) 0 N := by
  ext r i
  simp [identity_matrix_exponential_sum_lattice_energy, bidiagonal_matrix]

theorem rank_mul_eq_mul_rank {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrix_map_int_to_ring 𝔽 (s * t) = matrix_map_int_to_ring 𝔽 s * matrix_map_int_to_ring 𝔽 t :=
  Matrix.map_mul (f := Int.castRingHom 𝔽)

theorem graded_step_one_bound (G : growth_data_exponential_sum_lattice_energy M) (N : ℕ) :
    (G.S N).map (matrix_map_int_to_ring 𝔽 (identity_matrix_exponential_sum_lattice_energy N (N + 1))) ≤ G.S (N + 1) := by
  have h0 : (G.S N).map (matrix_map_int_to_ring 𝔽 (bidiagonal_matrix (1 : ℤ) 0 N)) ≤ G.S (N + 1) := by
    have e := G.noetherian_eventually_exact_vanishing N 0
    simp only [neg_zero] at e
    rw [← e]
    exact inf_le_left
  have h1 : (G.S N).map (matrix_map_int_to_ring 𝔽 (bidiagonal_matrix (1 : ℤ) 1 N)) ≤ G.S (N + 1) := by
    have e := G.noetherian_eventually_exact_vanishing N (-1)
    simp only [neg_neg] at e
    rw [← e]
    exact inf_le_left
  have hc : matrix_map_int_to_ring 𝔽 (identity_matrix_exponential_sum_lattice_energy N (N + 1)) = matrix_map_int_to_ring 𝔽 (bidiagonal_matrix (1 : ℤ) 1 N) - matrix_map_int_to_ring 𝔽 (bidiagonal_matrix (1 : ℤ) 0 N) := by
    rw [binomial_column_identity]
    ext r i
    simp [matrix_map_int_to_ring]
  rw [hc]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le] at h0 h1 ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matrix_vec_mul_sub]
  exact (G.S (N + 1)).1.sub_mem (h1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩)) (h0 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, hx, rfl⟩))

theorem graded_step_general_bound (G : growth_data_exponential_sum_lattice_energy M) (J : ℕ) :
    ∀ N, J ≤ N → (G.S J).map (matrix_map_int_to_ring 𝔽 (identity_matrix_exponential_sum_lattice_energy J N)) ≤ G.S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : matrix_map_int_to_ring 𝔽 (identity_matrix_exponential_sum_lattice_energy J J) = 1 := by
      rw [binomial_diagonal_one]
      ext r i
      simp [matrix_map_int_to_ring, Matrix.one_apply]
    rw [h1, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  | succ N h_commute ih =>
    rw [binomial_recurrence h_commute, rank_mul_eq_mul_rank, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ih).trans (graded_step_one_bound G N)

theorem monotone_in_submodule_exponential_sum_lattice_energy {S S' : M.Sub ι} (h : S ≤ S') : step_indicator_diff_orthogonal_pair_lattice_steps b n E S ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E S' :=
  inf_le_inf_left _ ((ring_like_structure_on_relation.strict_mono_iff (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.stab_preserved_under.monotone h))

theorem lower_bound_exponential_sum_lattice_energy (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.power_2 (-E) T.o) (G : growth_data_exponential_sum_lattice_energy M) (v : ℤ) {P : ℕ} (hP : 0 < P) (J k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s * (J * G.rk - G.dg) ≤
      (T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (k + J))).map (remainder_matrix (arithmetic_polynomial v P J) J (k + J)))
        (T.power_2 s (n.pow (Fin J)))).toReal := by
  obtain ⟨-, hRI, -, -⟩ := bezout_identities v P J k
  have hle : step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S J) ≤ (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (k + J))).map (remainder_matrix (arithmetic_polynomial v P J) J (k + J)) := by
    calc step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S J)
        = ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S J)).map (identity_matrix_exponential_sum_lattice_energy J (k + J))).map (remainder_matrix (arithmetic_polynomial v P J) J (k + J)) := by
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hRI, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
      _ ≤ (step_indicator_diff_orthogonal_pair_lattice_steps b n E ((G.S J).map (matrix_map_int_to_ring 𝔽 (identity_matrix_exponential_sum_lattice_energy J (k + J))))).map
            (remainder_matrix (arithmetic_polynomial v P J) J (k + J)) :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (map_le_exponential_sum_lattice_energy b hE hn _ _)
      _ ≤ (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (k + J))).map (remainder_matrix (arithmetic_polynomial v P J) J (k + J)) :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (monotone_in_submodule_exponential_sum_lattice_energy b (graded_step_general_bound G J (k + J) (by omega)))
  have ideal_restriction_norm_bound : ENNReal.ofReal (s * finite_strict_complete_distance.is_pow_of_succ (G.S J)) ≤
      T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (k + J))).map (remainder_matrix (arithmetic_polynomial v P J) J (k + J))) (T.power_2 s (n.pow (Fin J))) := by
    rw [← rel_energy_scaled_power b hE hn hon n_le_e (G.S J) hs]
    exact entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_monotone_left _ hle _
  have bound_monotone_exponent : T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (k + J))).map (remainder_matrix (arithmetic_polynomial v P J) J (k + J)))
      (T.power_2 s (n.pow (Fin J))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E ((G.S (k + J)).map
      (matrix_map_int_to_ring 𝔽 (remainder_matrix (arithmetic_polynomial v P J) J (k + J))))) (T.power_2 s (n.pow (Fin J)))) ?_ ?_
    · rw [rel_energy_scaled_power b hE hn hon n_le_e _ hs]
      exact ENNReal.ofReal_ne_top
    · exact entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_monotone_left _ (map_le_exponential_sum_lattice_energy b hE hn _ _) _
  calc s * (J * G.rk - G.dg) ≤ s * finite_strict_complete_distance.is_pow_of_succ (G.S J) := mul_le_mul_of_nonneg_left (G.lift_bound J) hs
    _ ≤ (ENNReal.ofReal (s * finite_strict_complete_distance.is_pow_of_succ (G.S J))).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono bound_monotone_exponent ideal_restriction_norm_bound

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
