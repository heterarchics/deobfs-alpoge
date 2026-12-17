import Proofs.root_of_unity_valuation
import Proofs.rational_matrix_clearable

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework)
variable {g r : ℕ}

def reindex_family_via_equiv_structure_transfer_via_reindexing {R : Type} (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R) (j k : Fin r) : matrix_over g R := of fun i i' => P (i, j) (i', k)
lemma block_matrix_mul_left_commute {R : Type} [CommRing R] (A : matrix_over g R) (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R) (p q : fin_g_coproduct g × Fin r) :
    (extract_witness_from_existential_bounded_field_degree_framework (Fin r) A * P) p q = (A * reindex_family_via_equiv_structure_transfer_via_reindexing P p.2 q.2) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, reindex_family_via_equiv_structure_transfer_via_reindexing, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma block_matrix_mul_right_commute {R : Type} [CommRing R] (A : matrix_over g R) (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R) (p q : fin_g_coproduct g × Fin r) :
    (P * extract_witness_from_existential_bounded_field_degree_framework (Fin r) A) p q = (reindex_family_via_equiv_structure_transfer_via_reindexing P p.2 q.2 * A) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, reindex_family_via_equiv_structure_transfer_via_reindexing, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
lemma matrix_eq_of_eq_mod_all_n {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℤ} (h : ∀ N : ℕ, 0 < N →
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B) : A = B := by
  ext i j
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (A i j) (B i j) ((B i j - A i j).natAbs + 1)).1
    (congrFun (congrFun (h ((B i j - A i j).natAbs + 1) (Nat.succ_pos _)) i) j)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by rw [Int.natAbs_natCast]; omega)
  omega

theorem ev_equals_valuation_of_delta (p_adic_main_theorem : automorphism_inverse_symplectic_matrix_quadratic_form_bounds) : derivation_eval_structure.conjugation_matrix_compatibility := by
  intro g r σ τ τ' u D P mk ⟨zero_pos_def, p1, p2, two_pow_le_ack_three⟩
  obtain ⟨⟨u', -, hu⟩, hφ⟩ := p_adic_main_theorem g σ τ τ' u mk
  have inv : ∀ N : ℕ, 0 < N → (Int.castRingHom (ZMod N)).mapMatrix (u N) *
      (Int.castRingHom (ZMod N)).mapMatrix (u' N) = 1 := fun N triangular_action_conditions =>
    mul_eq_one_comm.1 (by rw [← map_mul, matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds.1 (hu N triangular_action_conditions), map_one])
  have : ∀ j k, ∃ B : matrix_over g ℤ, cast_to_complex τ' * toR (omega_is_good B) = toR (omega_is_good B) * cast_to_complex τ' ∧
      ∀ N : ℕ, 0 < N → approx_mod_integer N (u N * reindex_family_via_equiv_structure_transfer_via_reindexing P j k) (B * u N) := fun j k => by
    obtain ⟨φ', ⟨e, A, B, e0, hA, hB, hc⟩, cm⟩ := hφ (omega_is_good (reindex_family_via_equiv_structure_transfer_via_reindexing P j k)) (by
      ext i i'
      have := congrFun (congrFun two_pow_le_ack_three (i, j)) (i', k)
      rw [block_matrix_mul_left_commute, block_matrix_mul_right_commute] at this
      exact this)
    have modular_e4 : (e : ℚ) ≠ 0 := by exact_mod_cast e0.ne'
    obtain rfl : A = (e : ℤ) • reindex_family_via_equiv_structure_transfer_via_reindexing P j k := Matrix.map_injective (Int.cast_injective (α := ℚ))
      (hA.trans (int_to_rat_smul (e : ℤ) _).symm)
    obtain ⟨C, rfl⟩ := (equiv_mod_iff_map_eq (N := e) (A := B) (B := 0)).1 (by
      have z : approx_mod_integer e ((e : ℤ) • reindex_family_via_equiv_structure_transfer_via_reindexing P j k) 0 := equiv_mod_iff_map_eq.2 ⟨_, (zero_add _).symm⟩
      rw [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds, ← mul_one ((Int.castRingHom (ZMod e)).mapMatrix B), ← inv e e0, ← mul_assoc, ← map_mul,
        ← matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds.1 (hc e e0), map_mul, matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds.1 z, map_zero, mul_zero, zero_mul])
    rw [zero_add] at hB hc
    rw [int_to_rat_smul, Int.cast_natCast] at hB
    refine ⟨C, by rwa [smul_right_injective _ modular_e4 hB], fun N triangular_action_conditions => ?_⟩
    have h1 : approx_mod_integer N (u (e * N) * reindex_family_via_equiv_structure_transfer_via_reindexing P j k) (C * u (e * N)) := fun a b => by
      have := hc (e * N) (Nat.mul_pos e0 triangular_action_conditions) a b
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
      exact Int.dvd_of_mul_dvd_mul_left (by omega) this
    rw [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds, map_mul, map_mul] at h1 ⊢
    rwa [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds.1 (mk.galois_equivariant_pair_implies_approx_sequence N _ (Nat.mul_pos e0 triangular_action_conditions) (Dvd.intro_left e rfl))]
  choose B bound_iterated k_leq_R_bound using this
  obtain ⟨P', hP⟩ : ∃ P' : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ, ∀ j k, reindex_family_via_equiv_structure_transfer_via_reindexing P' j k = B j k :=
    ⟨of fun p q => B p.2 q.2 p.1 q.1, fun _ _ => rfl⟩
  have dvd_map : ∀ N : ℕ, 0 < N → number_theoretic_transfer.p_adic_valuation_bound_spectral_decomposition_core N (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (u N) * P - P' * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (u N)) := fun N triangular_action_conditions p q => by
    rw [Matrix.sub_apply, block_matrix_mul_left_commute, block_matrix_mul_right_commute, hP]; exact k_leq_R_bound _ _ N triangular_action_conditions _ _
  have main_result_diagonalization_polynomial_relations : ∀ (N : ℕ) (A : matrix_over g ℤ), (Int.castRingHom (ZMod N)).mapMatrix (extract_witness_from_existential_bounded_field_degree_framework (Fin r) A) =
      extract_witness_from_existential_bounded_field_degree_framework (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix A) := fun N A => blockDiagonal_map _ _ (map_zero _)
  have key : ∀ N : ℕ, 0 < N → ∃ (U : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) (ZMod N)) (k : ℤ), IsUnit U ∧
      U * (Int.castRingHom (ZMod N)).mapMatrix P = (Int.castRingHom (ZMod N)).mapMatrix P' * U ∧
      Uᵀ * (Int.castRingHom (ZMod N)).mapMatrix (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) * U =
        k • (Int.castRingHom (ZMod N)).mapMatrix (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) := fun N triangular_action_conditions => by
    obtain ⟨k, -, hk⟩ := mk.mul N triangular_action_conditions
    refine ⟨(Int.castRingHom (ZMod N)).mapMatrix (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (u N)), k,
      IsUnit.of_mul_eq_one (extract_witness_from_existential_bounded_field_degree_framework (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix (u' N))) ?_, ?_, ?_⟩
    · rw [main_result_diagonalization_polynomial_relations, extract_witness_from_existential_bounded_field_degree_framework, extract_witness_from_existential_bounded_field_degree_framework, ← blockDiagonal_mul]
      simp only [inv N triangular_action_conditions]; exact blockDiagonal_one
    · rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      ext p q; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_map N triangular_action_conditions p q)
    · rw [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds, map_mul, map_mul, map_zsmul] at hk
      rw [main_result_diagonalization_polynomial_relations, main_result_diagonalization_polynomial_relations, extract_witness_from_existential_bounded_field_degree_framework, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
      exact congrArg _ (funext fun _ => hk)
  refine ⟨P', ⟨zero_pos_def, matrix_eq_of_eq_mod_all_n fun N triangular_action_conditions => ?_, matrix_eq_of_eq_mod_all_n fun N triangular_action_conditions => ?_, ?_⟩, dvd_map⟩
  · obtain ⟨U, k, h1, h2, -⟩ := key N triangular_action_conditions
    refine h1.mul_right_cancel ?_
    rw [map_mul, map_zsmul, smul_mul_assoc, mul_assoc, ← h2, ← mul_assoc, ← h2, mul_assoc, ← map_mul, p1, map_zsmul,
      mul_smul_comm]
  · obtain ⟨U, k, h1, h2, h3⟩ := key N triangular_action_conditions
    have t : ∀ X : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ, (Int.castRingHom (ZMod N)).mapMatrix Xᵀ =
      ((Int.castRingHom (ZMod N)).mapMatrix X)ᵀ := fun _ => rfl
    have q := congrArg (Int.castRingHom (ZMod N)).mapMatrix p2
    rw [map_mul, map_mul, t] at q ⊢
    refine h1.mul_right_cancel (((isUnit_transpose _).2 h1).mul_left_cancel ?_)
    generalize (Int.castRingHom (ZMod N)).mapMatrix P = X at h2 q
    generalize (Int.castRingHom (ZMod N)).mapMatrix P' = X' at h2
    generalize (Int.castRingHom (ZMod N)).mapMatrix (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) = W at h3 q
    calc Uᵀ * (X'ᵀ * W * U) = (X' * U)ᵀ * W * U := by simp only [transpose_mul, mul_assoc]
      _ = Xᵀ * (Uᵀ * W * U) := by rw [← h2]; simp only [transpose_mul, mul_assoc]
      _ = Uᵀ * W * U * X := by rw [h3, mul_smul_comm, smul_mul_assoc, q]
      _ = Uᵀ * (W * X' * U) := by rw [mul_assoc, h2]; simp only [mul_assoc]
  · change _ * _ = _ * _
    ext p q
    have := congrFun (congrFun (bound_iterated p.2 q.2) p.1) q.1
    rw [← hP] at this
    rw [block_matrix_mul_left_commute, block_matrix_mul_right_commute]; exact this

theorem prop_ext_implies_conjugation_compatibility : derivation_eval_structure.ext_implies_conjugation_matrix_compatibility := fun E => ev_equals_valuation_of_delta E.fr.symplectic_inverse

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
