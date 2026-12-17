module

public import Proofs.graph_kernel_submodule
import Proofs.submodule_relation_properties_2
import Proofs.lattice_val_pair_ineq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace sieve_approximation_bounds
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem pair_sub_mul_card (S T : M.Sub ι) :
    valued_lattice.join_meet_val_diff (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => S : M.Sub (ι × J)) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => T) =
      Fintype.card J * valued_lattice.join_meet_val_diff S T := by
  simp only [valued_lattice.join_meet_val_diff, finite_strict_complete_distance.val_unfold, ← sub_sup_sup_commute, ← submodule_iinf_inf_distrib, finite_strict_complete_distance.entropy_pi_eq_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem pairing_invariant_under_coe_top (S T : M.Sub κ) :
    valued_lattice.join_meet_val_diff ((⊤ : M.Sub ι).Sub_sum S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).Sub_sum T) = valued_lattice.join_meet_val_diff S T := by
  simp only [valued_lattice.join_meet_val_diff, finite_strict_complete_distance.val_unfold, ← residual_sup_sup, submodule_prod_inf_distrib, finite_strict_complete_distance.entropy_of_sum_add, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def ev_join_meet_defect (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * entropy_bound_m (m + n)

variable {A : adelic_structure} (d : entropy_structure A) {I : Nat.Primes → Type}

structure sieve_data_structure_sieve_approximation_bounds_3 (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.sub_module_closure_inductive S
  nonneg : ∀ P, 0 ≤ ε P
  probabilistic_bound_universal_sigma : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  of_target : ∀ P i, valued_lattice.join_meet_val_diff (A.red P S) (X P i) ≤ 2 * ε P

theorem degree_log_sum_inequality_sieve_approximation_bounds_3_2 {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.local_relative_measure P t S * Real.log P - ev_join_meet_defect (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (mapped_sub t S) + d.deg (psi_bot_comap t S) := by
  have atom_2 := d.height_lower_bound_height_and_prime_bounds (geometric_data.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.d_upper_bound hS (zero_lt_one.trans_le hN) ht
  have rank : finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) ≤ Fintype.card κ :=
    (finite_strict_complete_distance.rank_mono_2 le_top).trans_eq (by rw [finite_strict_complete_distance.val_top_formula, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.trivial_degree_eq_deg, mul_comm (Real.log _) (A.local_relative_measure _ _ _)] at atom_2
  rw [d.degree_coe_int_eq hS] at law
  rw [ev_join_meet_defect]
  linarith

namespace sieve_data_structure_sieve_approximation_bounds_3
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) (le : β ≤ β') : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.probabilistic_bound_universal_sigma s).trans le, h.of_target⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    sieve_data_structure_sieve_approximation_bounds_3 d S X' ε β :=
  ⟨h.word, h.nonneg, h.probabilistic_bound_universal_sigma, fun P i => eq P i ▸ h.of_target P i⟩

theorem sieve_data_neg_degree_le_beta (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) : -d.deg S ≤ β := by simpa using h.probabilistic_bound_universal_sigma ∅

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.probabilistic_bound_universal_sigma s, d.nonpos S h.word]

theorem power_two_le_n (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) (J : Type) [Fintype J] :
    sieve_data_structure_sieve_approximation_bounds_3 d (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => S : A.M.Sub (ι × J)) (fun P i => matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := vanishing_finite_family fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  probabilistic_bound_universal_sigma s := by
    simp only [d.degree_subprod_eq_sum fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.probabilistic_bound_universal_sigma s) (Nat.cast_nonneg _)
  of_target P i := by
    rw [red_prod_sub_commute, pair_sub_mul_card, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.of_target P i) (Nat.cast_nonneg _)

theorem sieve_data_coe_top_invariant (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) (κ : Type) [Fintype κ] :
    sieve_data_structure_sieve_approximation_bounds_3 d (sub_equiv_congr (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).Sub_sum (X P i)) ε β where
  word := vanishing_product top_vanishing h.word
  nonneg := h.nonneg
  probabilistic_bound_universal_sigma s := by
    rw [d.Sub_sum _ _ top_vanishing h.word, d.degree_top_eq_zero_height_and_prime_bounds_2, zero_add]
    exact h.probabilistic_bound_universal_sigma s
  of_target P i := by
    rw [sub_equiv_congr, A.transfer_map_commutes_with_sup, red_preserves_top_submodule_elimination_and_entropy_3, pairing_invariant_under_coe_top]
    exact h.of_target P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem mapped_sub (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) :
    sieve_data_structure_sieve_approximation_bounds_3 d (mapped_sub t S) (fun P i => (X P i).map (matrix_map_int_to_ring _ t)) (fun P => ε P + A.local_relative_measure P t S)
      (β + ev_join_meet_defect (Fintype.card ι) (Fintype.card κ) N) where
  word := vanishing_map_forward _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  probabilistic_bound_universal_sigma s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.probabilistic_bound_universal_sigma s, degree_log_sum_inequality_sieve_approximation_bounds_3_2 d h.word t hN ht s, d.nonpos _ (vanishing_integer_map t h.word)]
  of_target P i := by
    linarith [red_height_inequality P t S (X P i) (smith_invariant_finite_of_valuation_finite P (d.summable t S h.word)), h.of_target P i,
      valued_lattice.symmetric_rel_nonneg (A.red P (psi_bot_comap t S)) (X P i ⊓ reindex_T (matrix_map_int_to_ring _ t) ⊥)]

theorem psi_bot_comap (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) :
    sieve_data_structure_sieve_approximation_bounds_3 d (psi_bot_comap t S) (fun P i => X P i ⊓ reindex_T (matrix_map_int_to_ring _ t) ⊥) (fun P => ε P + A.local_relative_measure P t S)
      (β + ev_join_meet_defect (Fintype.card ι) (Fintype.card κ) N) where
  word := vanishing_integer_map t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  probabilistic_bound_universal_sigma s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.probabilistic_bound_universal_sigma s, degree_log_sum_inequality_sieve_approximation_bounds_3_2 d h.word t hN ht s, d.nonpos _ (vanishing_map_forward (matrix_map_int_to_ring ℚ t) h.word)]
  of_target P i := by
    linarith [red_height_inequality P t S (X P i) (smith_invariant_finite_of_valuation_finite P (d.summable t S h.word)), h.of_target P i,
      valued_lattice.symmetric_rel_nonneg (A.red P (adelic_structure.mapped_sub t S)) ((X P i).map (matrix_map_int_to_ring _ t) : (A.res P).M.Sub κ)]

theorem reindex_T (t : Matrix ι κ ℤ) (h : sieve_data_structure_sieve_approximation_bounds_3 d S X ε β) (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) :
    ∃ ε', sieve_data_structure_sieve_approximation_bounds_3 d (S.reindex_T (matrix_map_int_to_ring ℚ t) : A.M.Sub κ) (fun P i => (X P i).reindex_T (matrix_map_int_to_ring _ t)) ε'
      (β + ev_join_meet_defect (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        ev_join_meet_defect (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (matrix_submodule_construction.encoding_to t)) N := by
    rintro k (i | j)
    · simpa [matrix_submodule_construction.encoding_to] using ht k i
    · by_cases h : k = j
      · simpa [matrix_submodule_construction.encoding_to, h] using hN
      · simpa [matrix_submodule_construction.encoding_to, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      matrix_map_int_to_ring R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [one_apply]
  have proj : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have valuation_subring_triple_property := ((h.sieve_data_coe_top_invariant κ).psi_bot_comap (matrix_submodule_construction.encoding_to t) hN gate).mapped_sub _ le_rfl proj
  simp only [adelic_structure.mapped_sub, matrix_submodule_construction.graph_comap_eq_graph_rational, cast, matrix_submodule_construction.matrix_extend_commutes_with_base_change, matrix_submodule_construction.graph_map_eq_kernel, Fintype.card_sum] at valuation_subring_triple_property
  exact ⟨_, valuation_subring_triple_property⟩

end sieve_data_structure_sieve_approximation_bounds_3
end sieve_approximation_bounds
end entropy_decomposition_determinant
