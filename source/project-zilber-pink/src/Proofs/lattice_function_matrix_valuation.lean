import Proofs.submodular_summability_bounds

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms Matrix

private theorem int_matrix_map_mul_matrix_valuation_lattice_height (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem int_matrix_map_one_matrix_valuation_lattice_height (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matrix_map_int_to_ring R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem ring_hom_map_matrix_id {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 F) t) = matrix_map_int_to_ring F t := by
  ext k i
  simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring]

variable {A₀ : matroid_structure_entropy_decomposition_determinant_3} {F : Type} [Field F] [NumberField F]

private theorem matrix_form_nonneg (B : structure_tate_data A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.delta_i t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem lattice_map_le_map_of_transformed (B : structure_tate_data A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.conjugate_tau ℓ S).map t ≤ B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring F t)) :=
  calc (B.conjugate_tau ℓ S).map t = B.op ℓ (matrix_map_int_to_ring (𝓞 F) t) (B.conjugate_tau ℓ S) := (B.op_matrix_map_eq ℓ t _).symm
    _ ≤ B.conjugate_tau ℓ (S.map (quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 F) t))) := B.tate_data ℓ _ S
    _ = B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring F t)) := by rw [ring_hom_map_matrix_id]

private theorem map_le_mapped (B : structure_tate_data A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring F u)) ≤ (B.conjugate_tau ℓ S).map u := by
  have h := lattice_map_le_map_of_transformed B ℓ v (S.map (matrix_map_int_to_ring F u))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← int_matrix_map_mul_matrix_valuation_lattice_height, hvu, int_matrix_map_one_matrix_valuation_lattice_height, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at h
  calc B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring F u)) = ((B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring F u))).map v).map u := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, huv, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ (B.conjugate_tau ℓ S).map u := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono u h

private def apply_equiv_x : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def minus_endomorphism : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem swap_block_matrix_inv_mul_eq_one : minus_endomorphism * apply_equiv_x = 1 := by simp [apply_equiv_x, minus_endomorphism, fromBlocks_multiply]

private theorem swap_block_matrix_mul_inv_eq_one : apply_equiv_x * minus_endomorphism = 1 := by simp [apply_equiv_x, minus_endomorphism, fromBlocks_multiply]

private theorem swap_block_matrix_col_decomp : left_inclusion_matrix Unit Unit * apply_equiv_x = fromCols 1 1 := by
  ext k (i | i) <;> simp [apply_equiv_x, mul_apply, left_inclusion_matrix]

private theorem swap_block_matrix_map_eq_self (R : Type) [CommRing R] : matrix_map_int_to_ring R apply_equiv_x = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [apply_equiv_x, matrix_map_int_to_ring]

private theorem int_matrix_map_from_cols (R : Type) [CommRing R] :
    matrix_map_int_to_ring R (fromCols (1 : Matrix Unit Unit ℤ) 1) = (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [matrix_map_int_to_ring]

private theorem matrix_map_linear_action {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W] (x : Unit → W) :
    multiplicative_action_instance W (matrix_map_int_to_ring R (right_inclusion_matrix Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [mulVec_apply_x, right_inclusion_matrix, matrix_map_int_to_ring]

private theorem lattice_function_join_decomposition (B : structure_tate_data A₀ F) (S S' : B.M.Sub Unit) :
    ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x)).map (matrix_map_int_to_ring F (left_inclusion_matrix Unit Unit)) = S ⊔ S' := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← int_matrix_map_mul_matrix_valuation_lattice_height, swap_block_matrix_col_decomp, int_matrix_map_from_cols, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self,
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]

private theorem lattice_function_meet_decomposition (B : structure_tate_data A₀ F) (S S' : B.M.Sub Unit) :
    ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x)).preimage_2 (matrix_map_int_to_ring F (right_inclusion_matrix Unit Unit)) = S ⊓ S' := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun y => by
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_membership, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matrix_map_linear_action, swap_block_matrix_map_eq_self,
    block_diag_matrix_vec, gl_rep_one, graded_map_preserves_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem local_height_bound_by_global_height (B : structure_tate_data A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x)) ≠ ∞) :
    B.prime_join_defect ℓ S S' ≤ (B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x))).toReal := by
  have hle : (B.conjugate_tau ℓ ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x))).map (left_inclusion_matrix Unit Unit) ≤ B.conjugate_tau ℓ S ⊔ B.conjugate_tau ℓ S' :=
    calc (B.conjugate_tau ℓ ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x))).map (left_inclusion_matrix Unit Unit)
        ≤ ((B.conjugate_tau ℓ (S.sum_submodule S')).map apply_equiv_x).map (left_inclusion_matrix Unit Unit) :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (map_le_mapped B ℓ swap_block_matrix_inv_mul_eq_one swap_block_matrix_mul_inv_eq_one _)
      _ = B.conjugate_tau ℓ S ⊔ B.conjugate_tau ℓ S' := by
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, swap_block_matrix_col_decomp, B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  unfold structure_tate_data.local_relation_at_prime at h ⊢
  rw [lattice_function_join_decomposition] at h ⊢
  exact ENNReal.toReal_mono h (distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ hle)

private theorem relation_bound_via_step (B : structure_tate_data A₀ F) (S S' : B.M.Sub Unit)
    (h : B.global_relation_ennreal (left_inclusion_matrix Unit Unit) ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x)) ≠ ∞) :
    B.exists_isometry_embedding_qbar_to_C S S' ≤ B.delta_i (left_inclusion_matrix Unit Unit) ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x)) := by
  have fin : ∀ ℓ : Nat.Primes, B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.prime_join_defect ℓ S S' ≤
      Real.log ℓ * (B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.sum_submodule S').map (matrix_map_int_to_ring F apply_equiv_x))).toReal := fun ℓ =>
    mul_le_mul_of_nonneg_left (local_height_bound_by_global_height B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have house_nonneg_house_function_and_theta_polynomials : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.prime_join_defect ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le house_nonneg_house_function_and_theta_polynomials hle) hsum

private theorem matrix_max_abs_entry_le_one : matrix_max_abs_entry apply_equiv_x ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [apply_equiv_x]

private theorem row_support_log_sum_bound : row_support_log_sum apply_equiv_x ≤ Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : apply_equiv_x = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := integer_matrix_height_bounds.sparse_matrix_log_bound (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := integer_matrix_height_bounds.sparse_matrix_log_bound (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, integer_matrix_height_bounds.fromRows_additive_matrix_word_quotient_entropy]
  exact_mod_cast add_le_add h₁ h₂

theorem submodular_like_inequality_main : submodular_like_inequality := by
  intro A S S' hS hS'
  have hX : A.B.sub_module_closure_inductive (S.sum_submodule S') := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule hS hS'
  have h_g_le_x : A.B.sub_module_closure_inductive ((S.sum_submodule S').map (matrix_map_int_to_ring A.F apply_equiv_x)) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ hX
  have inj : Function.Injective apply_equiv_x.mulVec := fun x y e => by
    have := congrArg minus_endomorphism.mulVec e
    simpa [mulVec_mulVec, swap_block_matrix_inv_mul_eq_one] using this
  have h_zero_locus_prop := A.dg.g_S_bound apply_equiv_x _ hX inj
  have h_k_g_snd := A.dg.cut _ h_g_le_x
  rw [lattice_function_join_decomposition, lattice_function_meet_decomposition] at h_k_g_snd
  rw [A.dg.sum_submodule _ _ hS hS'] at h_zero_locus_prop
  have h_measure_bound_3 := matrix_form_nonneg A.B apply_equiv_x (S.sum_submodule S')
  have h_val_bound_6 := relation_bound_via_step A.B S S' (A.dg.summable (left_inclusion_matrix Unit Unit) _ h_g_le_x)
  have hnorm : Real.log (matrix_max_abs_entry apply_equiv_x) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast matrix_max_abs_entry_le_one)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (S.sum_submodule S')) hnorm
  have hrows := row_support_log_sum_bound
  have log_three_n_bounds : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have log_deriv_ratio_identity : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have h_log_two_lt := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at h_k_g_snd
  simp only [masking_structure.degree_2]
  push_cast at h_k_g_snd
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.matrix_valuation_lattice_height
