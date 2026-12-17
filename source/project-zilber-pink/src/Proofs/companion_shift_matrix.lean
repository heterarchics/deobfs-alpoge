module
public import Proofs.twisted_subspace_growth
public import Proofs.matroid_field_bridge
public import Proofs.rank_filtration_monotone

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

def shift_matrix_upper {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) A :=
  fun j k => if (j : ℕ) < k then a ^ ((k : ℕ) - j - 1) else 0
def companion_matrix_row {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
  fun i k => if (i : ℕ) = 0 then a ^ (k : ℕ) else 0

theorem companion_shift_identity {A : Type} [CommRing A] (a : A) (N : ℕ) :
    bidiagonal_matrix (1 : A) (-a) N * shift_matrix_upper a N + companion_matrix_row a N = 1 := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, bidiagonal_matrix, shift_matrix_upper, companion_matrix_row, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Fin.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun n => if i = n + 1 then (if n < k then a ^ (k - n - 1) else 0) else 0),
    Fin.sum_univ_eq_sum_range (fun n => if i = n then -a * (if n < k then a ^ (k - n - 1) else 0) else 0)]
  rcases i with _ | m
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp [show 0 < N by omega, pow_succ]
      ring
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_one_ne_zero, ite_false,
      add_zero]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + 1 + t + 1 - m - 1 = t + 1 by omega, show m + 1 + t + 1 - (m + 1) - 1 = t by omega]
      simp [show m < N by omega, show m + 1 < N by omega, show m < m + 1 + t + 1 by omega,
        pow_succ]
      split_ifs with hh
      · omega
      · ring
    · subst h
      simp [show m < N by omega]
    · simp [show ¬ m < k by omega, show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem companion_annihilates {A : Type} [CommRing A] (a : A) (N : ℕ) :
    row_vector_from_pair (a, 1) (N + 1) * bidiagonal_matrix (1 : A) (-a) N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, bidiagonal_matrix, row_vector_from_pair, one_pow, mul_one, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ)+1 then a ^ n else 0),
    Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ) then a ^ n * -a else 0)]
  have := j.isLt
  simp only [Finset.sum_ite_eq', Finset.mem_range, show (j : ℕ) + 1 < N + 1 by omega,
    show (j : ℕ) < N + 1 by omega, ite_true]
  ring

theorem companion_kernel_inclusion {A : Type} [CommRing A] {W : Type} [AddCommGroup W] [Module A W] (a : A) (N : ℕ)
    (x : Fin (N + 1) → W) (hx : multiplicative_action_instance W (row_vector_from_pair (a, 1) (N + 1)) x = 0) : multiplicative_action_instance W (companion_matrix_row a N) x = 0 := by
  funext i
  rw [mulVec_apply_x, Pi.zero_apply]
  have h := congrFun hx ()
  rw [mulVec_apply_x, Pi.zero_apply] at h
  by_cases hi : (i : ℕ) = 0
  · simpa [companion_matrix_row, row_vector_from_pair, hi] using h
  · simp [companion_matrix_row, hi]

theorem int_to_field_companion_map {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    matrix_map_int_to_ring 𝔽 (row_vector_from_pair ((u, 1) : ℤ × ℤ) N) = row_vector_from_pair ((u : 𝔽), 1) N := by
  ext _ i
  simp [matrix_map_int_to_ring, row_vector_from_pair]

theorem int_to_field_shift_map {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    matrix_map_int_to_ring 𝔽 (bidiagonal_matrix (1 : ℤ) (-u) N) = bidiagonal_matrix (1 : 𝔽) (-(u : 𝔽)) N := by
  ext i j
  simp only [matrix_map_int_to_ring, bidiagonal_matrix, Matrix.map_apply]
  split_ifs <;> simp

theorem lattice_basis_dim_increment_bound {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (𝔟 : integral_element_structure M) (N : ℕ) :
    finite_strict_complete_distance.theta_log_map (𝔟.b (N + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b N) ≤ 𝔟.rank_in_subset := by
  have hp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hmono : Monotone fun e : ℕ => finite_strict_complete_distance.theta_log_map (𝔟.b (e + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b e) := by
    intro m n hmn
    simp only [← integral_element_structure.rank_increment_formula 𝔟 hp]
    exact finite_strict_complete_distance.val_strictMono_x.monotone (integral_element_structure.evaluation_mono 𝔟 hp (Nat.succ_le_succ hmn))
  exact hmono.ge_of_tendsto 𝔟.tendsto_b_step_to_step_size N

theorem basis_first_element_norm_nonpos {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (𝔟 : integral_element_structure M) : finite_strict_complete_distance.theta_log_map (𝔟.b 0) ≤ 0 := by
  have h := finite_strict_complete_distance.val_strictMono_x.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  rw [finite_strict_complete_distance.rank_top_formula] at h
  simpa using h

theorem basis_nth_element_norm_upper_bound {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (𝔟 : integral_element_structure M) (N : ℕ) :
    finite_strict_complete_distance.theta_log_map (𝔟.b N) ≤ N * 𝔟.rank_in_subset := by
  induction N with
  | zero => simpa using basis_first_element_norm_nonpos 𝔟
  | succ n ih =>
    have h := lattice_basis_dim_increment_bound 𝔟 n
    push_cast
    linarith

theorem basis_nth_element_norm_lower_bound {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) (N : ℕ) :
    N * 𝔟.rank_in_subset - 𝔟.digit_weighted_with_piecewise_gamma ≤ finite_strict_complete_distance.theta_log_map (𝔟.b N) := by
  have h1 : (N : ℝ) * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (𝔟.b N) ≤ 𝔟.digit_weighted_with_piecewise_gamma := le_ciSup h N
  linarith

theorem basis_succ_meet_map_relation {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (𝔟 : integral_element_structure M) (N : ℕ) (u : ℤ) :
    𝔟.b (N + 1) ⊓ (⊥ : M.Sub Unit).preimage_2 (matrix_map_int_to_ring 𝔽 (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1))) =
      (𝔟.b N).map (matrix_map_int_to_ring 𝔽 (bidiagonal_matrix (1 : ℤ) (-u) N)) := by
  rw [int_to_field_companion_map, int_to_field_shift_map]
  apply le_antisymm
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    have hx2 : x ∈ (𝔟.b (N + 1)).1 ⊓ ((⊥ : M.Sub Unit).preimage_2 (row_vector_from_pair ((u : 𝔽), 1) (N + 1))).1 := by
      rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier]
      exact hx
    obtain ⟨hxS, h_mem_inf⟩ := Submodule.mem_inf.mp hx2
    have hxe := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mp h_mem_inf
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at hxe
    have h_t_mem_invariant := 𝔟.sat 1 (-(u : 𝔽)) N (by simp [Prod.ext_iff])
    have key : multiplicative_action_instance M.W (bidiagonal_matrix (1 : 𝔽) (-(u : 𝔽)) N * shift_matrix_upper (u : 𝔽) N + companion_matrix_row (u : 𝔽) N) x = x := by
      rw [companion_shift_identity]
      simp
    rw [matrix_to_linear_map_add, LinearMap.add_apply, companion_kernel_inclusion _ _ x hxe, add_zero, ← witt_matrix_action_mul] at key
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨_, ?_, key⟩
    rw [← h_t_mem_invariant]
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mpr ?_
    rw [key]
    exact hxS
  · refine le_inf (𝔟.sat.mul 1 (-(u : 𝔽)) N) ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, companion_annihilates, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]
    exact le_top

theorem basis_map_le_fibonacci_bound {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (𝔟 : integral_element_structure M) (N : ℕ) (u : ℤ) :
    (𝔟.b N).map (matrix_map_int_to_ring 𝔽 (row_vector_from_pair ((u, 1) : ℤ × ℤ) N)) ≤ 𝔟.box_sum_over_finite_set ((u : 𝔽), 1) := by
  rw [int_to_field_companion_map]
  exact le_iSup (fun e => (𝔟.b e).map (row_vector_from_pair ((u : 𝔽), 1) e)) N

theorem basis_construction_existence {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    ∃ G : growth_data_exponential_sum_lattice_energy M, G.S = 𝔟.b ∧ (∀ u : ℤ, G.fib u = 𝔟.box_sum_over_finite_set ((u : 𝔽), 1)) ∧ G.rk = 𝔟.rank_in_subset ∧ G.dg = 𝔟.digit_weighted_with_piecewise_gamma :=
  ⟨{ S := 𝔟.b
     fib := fun u => 𝔟.box_sum_over_finite_set ((u : 𝔽), 1)
     rk := 𝔟.rank_in_subset
     dg := 𝔟.digit_weighted_with_piecewise_gamma
     log_bound_by_cubic := basis_nth_element_norm_upper_bound 𝔟
     lift_bound_2 := basis_nth_element_norm_lower_bound 𝔟 h
     h_log_cubed_diff := lattice_basis_dim_increment_bound 𝔟
     noetherian_eventually_exact_vanishing := basis_succ_meet_map_relation 𝔟
     eigenvalue_bound_integer_matrix := basis_map_le_fibonacci_bound 𝔟
     norm_of_eq_step_size := fun _ => integral_element_structure.norm_of_eq_step_size 𝔟 (by simp [Prod.ext_iff]) }, rfl, fun _ => rfl, rfl, rfl⟩

theorem matrix_integer_to_field_compatibility {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (toF (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t : Matrix κ ι O) : Matrix κ ι 𝔽) = matrix_map_int_to_ring 𝔽 t := by
  ext i j
  simp [toF, tomain_hypotheses_bundle_automorphic_transfer_framework_2, matrix_map_int_to_ring]

theorem p_adic_basis_index_existence {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : finite_strict_complete_distance.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : additive_combinatorics_sieve.Field.field_bridge_data 𝔽 O M P 𝔓) :
    ∃ ib : subspace_embedding M B.T, ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ib.conjugate_tau S = B.conjugate_tau S := by
  refine ⟨{ conjugate_tau := B.conjugate_tau, pure := B.approx_dual_basis, bot := ?_, sum_submodule := B.sub_module_cond, comap := ?_, map := ?_ },
    fun _ _ _ => rfl⟩
  · intro ι _
    have h := B.approx_dual_basis (⊥ : M.Sub ι)
    rw [finite_strict_complete_distance.rank_bot_zero] at h
    exact (ring_like_structure_on_relation.is_admissible_sub.antitone_eq_of_le ring_like_structure_on_relation.bottom_is_valid.1 h.1 bot_le (by rw [h.2, ring_like_structure_on_relation.bottom_is_valid.2])).symm
  · intro ι κ _ _ t S S'
    have h := B.image_intersection (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) S S'
    rw [matrix_integer_to_field_compatibility, B.matrix_sub_bound, OrderIso.apply_symm_apply] at h
    exact h
  · intro ι κ _ _ t S
    have h := B.op_commutes_with (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t) S
    rw [matrix_integer_to_field_compatibility, B.iso_map, OrderIso.apply_symm_apply] at h
    exact h

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
