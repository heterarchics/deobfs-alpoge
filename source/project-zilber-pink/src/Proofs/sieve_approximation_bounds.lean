module

public import Proofs.matrix_submodule_rank_2
import Proofs.submodule_relation_props
import Proofs.modular_lattice_metric_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace sieve_approximation_bounds
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem sub_pair_card_scaling (S T : M.Sub ι) :
    valued_lattice.D1_lt_d (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => S : M.Sub (ι × J)) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => T) =
      Fintype.card J * valued_lattice.D1_lt_d S T := by
  simp only [valued_lattice.D1_lt_d, ← pi_sup_distrib, ← pi_inf_distrib, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring
theorem sub_inl_pairing_invariance (S T : M.Sub κ) :
    valued_lattice.D1_lt_d ((⊤ : M.Sub ι).sum_submodule S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).sum_submodule T) = valued_lattice.D1_lt_d S T := by
  simp only [valued_lattice.D1_lt_d, ← tensor_sup_distrib, tensor_inf_distrib, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.rank_direct_sum_additive, sup_idem, inf_idem]
  ring
end Sums

def lift_scale_factor (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * entropy_bound_m (m + n)

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {I : Nat.Primes → Type}

structure sub_approximation_data (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) :
    Prop where
  word : A.sub_module_closure_inductive S
  nonneg : ∀ P, 0 ≤ ε P
  sum_of_ratios_bound : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  Z_satisfies_relation : ∀ P i, valued_lattice.D1_lt_d (A.red P S) (X P i) ≤ 2 * ε P

theorem degree_log_sum_inequality_sieve_approximation_bounds_3_3 {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.local_relative_measure P t S * Real.log P - lift_scale_factor (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (g_S_bound t S) + d.deg (equiv_extension_pointwise_iff t S) := by
  have atom_2 := d.degree_lower_bound_partial_sum (geometric_data.triv A) t hS s (Finset.disjoint_empty_right _)
  simp only [d.trivial_degree_equals_deg] at atom_2
  have law := d.height_upper_bound_height_and_prime_bounds hS (zero_lt_one.trans_le hN) ht
  rw [d.height_coe_integer_matrix hS] at law
  have rank : finite_strict_complete_distance.theta_log_map (g_S_bound t S) ≤ Fintype.card κ :=
    (finite_strict_complete_distance.rank_monotone_in_naturals le_top).trans_eq (by rw [finite_strict_complete_distance.rank_top_formula, A.mass, mul_one])
  simp only [lift_scale_factor, mul_comm (A.local_relative_measure _ _ _)]
  linarith [mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)]
namespace sub_approximation_data
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : sub_approximation_data d S X ε β) (le : β ≤ β') : sub_approximation_data d S X ε β' := by
  exact ⟨h.word, h.nonneg, fun s => (h.sum_of_ratios_bound s).trans le, h.Z_satisfies_relation⟩
theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : sub_approximation_data d S X ε β)
    (eq : ∀ P i, X' P i = X P i) :
    sub_approximation_data d S X' ε β := by
  exact ⟨h.word, h.nonneg, h.sum_of_ratios_bound, fun P i => by rw [eq]; exact h.Z_satisfies_relation P i⟩
theorem lower_bound_degree (h : sub_approximation_data d S X ε β) : -d.deg S ≤ β := by
  simpa using h.sum_of_ratios_bound ∅
theorem sum_beta_bound (h : sub_approximation_data d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.sum_of_ratios_bound s, d.nonpos S h.word]
theorem nsmul_2 (h : sub_approximation_data d S X ε β) (J : Type) [Fintype J] :
    sub_approximation_data d (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => S : A.M.Sub (ι × J)) (fun P i => matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) := by
  have c0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  refine ⟨sub_preserves fun _ => h.word, fun P => mul_nonneg c0 (h.nonneg P), fun s => ?_,
    fun P i => ?_⟩
  · simp only [d.degree_subprod_eq_sum fun _ => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (h.sum_of_ratios_bound s) c0]
  · rw [red_commutes_with_sigma_map, sub_pair_card_scaling]
    nlinarith [mul_le_mul_of_nonneg_left (h.Z_satisfies_relation P i) c0]
theorem top_submodule_preservation (h : sub_approximation_data d S X ε β) (κ : Type) [Fintype κ] :
    sub_approximation_data d (finsum_is_O_of_each_is_O (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).sum_submodule (X P i)) ε β := by
  refine ⟨good_closed_under_sum_type top_submodule_is_good h.word, h.nonneg, fun s => ?_, fun P i => ?_⟩
  · rw [d.sum_submodule _ _ top_submodule_is_good h.word, d.degree_top_eq_zero_height_and_prime_bounds_2, zero_add]
    exact h.sum_of_ratios_bound s
  · simp only [finsum_is_O_of_each_is_O, A.dual_map_preserves_submodule_join, red_top_is_top_ring_hom_reduction_properties, sub_inl_pairing_invariance]
    exact h.Z_satisfies_relation P i
variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem g_S_bound (h : sub_approximation_data d S X ε β) (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) :
    sub_approximation_data d (g_S_bound t S) (fun P i => (X P i).map (matrix_map_int_to_ring _ t)) (fun P => ε P + A.local_relative_measure P t S)
      (β + lift_scale_factor (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨good_closed_under_matrix_map _ h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sum_of_ratios_bound s, degree_log_sum_inequality_sieve_approximation_bounds_3_3 d h.word t hN ht s, d.nonpos _ (good_closed_under_integer_matrix t h.word)]
  · refine (le_add_of_nonneg_right (valued_lattice.dist_nonneg_modular_lattice_metric _ _)).trans ((red_triangle_inequality P t S (X P i)
      (bilinear_pairing_finite P (d.summable t S h.word))).trans ?_)
    linarith [h.Z_satisfies_relation P i]
theorem equiv_extension_pointwise_iff (h : sub_approximation_data d S X ε β) (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) :
    sub_approximation_data d (equiv_extension_pointwise_iff t S) (fun P i => X P i ⊓ preimage_2 (matrix_map_int_to_ring _ t) ⊥) (fun P => ε P + A.local_relative_measure P t S)
      (β + lift_scale_factor (Fintype.card ι) (Fintype.card κ) N) := by
  refine ⟨good_closed_under_integer_matrix t h.word, fun P => add_nonneg (h.nonneg P) ENNReal.toReal_nonneg,
    fun s => ?_, fun P i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sum_of_ratios_bound s, degree_log_sum_inequality_sieve_approximation_bounds_3_3 d h.word t hN ht s, d.nonpos _ (good_closed_under_matrix_map (matrix_map_int_to_ring ℚ t) h.word)]
  · refine (le_add_of_nonneg_left (valued_lattice.dist_nonneg_modular_lattice_metric _ _)).trans ((red_triangle_inequality P t S (X P i)
      (bilinear_pairing_finite P (d.summable t S h.word))).trans ?_)
    linarith [h.Z_satisfies_relation P i]
private theorem from_cols_identity_sieve_data_lemmas (R : Type) [CommRing R] [DecidableEq κ] :
    matrix_map_int_to_ring R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := by
  ext k (j | j) <;> simp [Matrix.one_apply]
theorem preimage_2 (t : Matrix ι κ ℤ) (h : sub_approximation_data d S X ε β) (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) :
    ∃ ε', sub_approximation_data d (S.preimage_2 (matrix_map_int_to_ring ℚ t) : A.M.Sub κ) (fun P i => (X P i).preimage_2 (matrix_map_int_to_ring _ t)) ε'
      (β + lift_scale_factor (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        lift_scale_factor (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have h2 := ((h.top_submodule_preservation κ).equiv_extension_pointwise_iff (matrix_submodule_construction.matrix_injection t) hN (by
    rintro k (i | j)
    · simpa [matrix_submodule_construction.matrix_injection] using ht k i
    · simp [matrix_submodule_construction.matrix_injection, Matrix.one_apply]
      split_ifs <;> simp [hN, zero_le_one.trans hN])).g_S_bound (fromCols (1 : Matrix κ κ ℤ) 0) le_rfl (by
    rintro k (j | j) <;> simp [Matrix.one_apply]
    split_ifs <;> simp)
  rw [matrix_submodule_construction.eq_matrix_submodule_construction, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, from_cols_identity_sieve_data_lemmas, matrix_submodule_construction.graph_inl_map_top,
    Fintype.card_sum] at h2
  refine ⟨_, h2.congr fun P i => ?_⟩
  rw [matrix_submodule_construction.map_commutes_with_adjugate, from_cols_identity_sieve_data_lemmas]
  exact (matrix_submodule_construction.graph_inl_map_top _ _).symm
end sub_approximation_data
end sieve_approximation_bounds
end entropy_decomposition_determinant
