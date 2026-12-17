module
public import Proofs.height_limit_bound
public import Proofs.step_function_matrix_poly

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations Polynomial

variable {𝔽 : Type} [Field 𝔽]

structure subspace_embedding (M : finite_strict_complete_distance.{0} 𝔽) (T : ring_like_structure_on_relation) where
  stab_preserved_under : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), T.is_admissible_sub (stab_preserved_under S) ∧ T.rank_in_subset (stab_preserved_under S) = finite_strict_complete_distance.is_pow_of_succ S
  bot : ∀ {ι : Type} [Fintype ι], stab_preserved_under (⊥ : M.Sub ι) = ⊥
  sum_submodule : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    stab_preserved_under (S.sum_submodule S' : M.Sub (ι ⊕ κ)) = (stab_preserved_under S).sum_submodule (stab_preserved_under S')
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    stab_preserved_under (S ⊓ S'.preimage_2 (matrix_map_int_to_ring 𝔽 t)) = stab_preserved_under S ⊓ (stab_preserved_under S').preimage_2 t
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (stab_preserved_under S).map t ≤ stab_preserved_under (S.map (matrix_map_int_to_ring 𝔽 t))

structure growth_data_exponential_sum_lattice_energy (M : finite_strict_complete_distance.{0} 𝔽) where
  S : ∀ N : ℕ, M.Sub (Fin N)
  fib : ℤ → M.Sub Unit
  rk : ℝ
  dg : ℝ
  log_bound_by_cubic : ∀ N : ℕ, finite_strict_complete_distance.is_pow_of_succ (S N) ≤ N * rk
  lift_bound : ∀ N : ℕ, N * rk - dg ≤ finite_strict_complete_distance.is_pow_of_succ (S N)
  h_log_cubed_diff : ∀ N : ℕ, finite_strict_complete_distance.is_pow_of_succ (S (N + 1)) - finite_strict_complete_distance.is_pow_of_succ (S N) ≤ rk
  noetherian_eventually_exact_vanishing : ∀ (N : ℕ) (u : ℤ), S (N + 1) ⊓ (⊥ : M.Sub Unit).preimage_2 (matrix_map_int_to_ring 𝔽 (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1))) =
    (S N).map (matrix_map_int_to_ring 𝔽 (bidiagonal_matrix (1 : ℤ) (-u) N))
  finitely_many_eventually_all : ∀ (N : ℕ) (u : ℤ), (S N).map (matrix_map_int_to_ring 𝔽 (row_vector_from_pair ((u, 1) : ℤ × ℤ) N)) ≤ fib u
  norm_of_eq_step_size : ∀ u : ℤ, finite_strict_complete_distance.is_pow_of_succ (fib u) = rk

variable {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation}

def step_indicator_diff_orthogonal_pair_lattice_steps (b : subspace_embedding M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : T.Sub ι :=
  n.pow ι ⊓ T.power_2 (-E) (b.stab_preserved_under S)

def twisted_rel_value (b : subspace_embedding M T) (n : T.Sub Unit) (E : ℝ) {ι : Type} [Fintype ι] (S : M.Sub ι) : ℝ :=
  (T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E S) (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E S)).toReal

def lam (b : subspace_embedding M T) (n : T.Sub Unit) (E : ℝ) (G : growth_data_exponential_sum_lattice_energy M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  (T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N)).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) N)) (T.power_2 t n)).toReal

def delta_i (b : subspace_embedding M T) (n : T.Sub Unit) (E : ℝ) (G : growth_data_exponential_sum_lattice_energy M) (N : ℕ) (u : ℤ) (t : ℝ) : ℝ :=
  t * G.rk - lam b n E G N u t

def arithmetic_polynomial (v : ℤ) (P J : ℕ) : ℤ[X] := ∏ j : Fin J, (X - C (v + (P : ℤ) * (j : ℕ)))

def remainder_matrix (b : ℤ[X]) (J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) %ₘ b).coeff r

def quotient_matrix (b : ℤ[X]) (k N : ℕ) : Matrix (Fin k) (Fin N) ℤ := fun r i => (X ^ (i : ℕ) /ₘ b).coeff r

def identity_matrix_exponential_sum_lattice_energy (J N : ℕ) : Matrix (Fin N) (Fin J) ℤ := fun r i => if (r : ℕ) = i then 1 else 0

def power_matrix_exponential_sum_lattice_energy (v : ℤ) (P J N : ℕ) : Matrix (Fin J) (Fin N) ℤ := fun j i => (v + (P : ℤ) * (j : ℕ)) ^ (i : ℕ)

def p_pow_j_factorial (P J : ℕ) : ℕ := P ^ (J - 1) * (J - 1).factorial

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
