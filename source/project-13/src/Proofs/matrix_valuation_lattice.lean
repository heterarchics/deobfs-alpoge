import Proofs.submodular_modular_symbol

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
    matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_map_int_to_ring (𝓞 F) t) = matrix_map_int_to_ring F t := by
  ext k i
  simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring]

variable {A₀ : adelic_structure} {F : Type} [Field F] [NumberField F]

private theorem matrix_index_nonneg (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.galois_action_hom t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem valuation_map_inequality (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.map_stab ℓ S).map t ≤ B.map_stab ℓ (S.map (matrix_map_int_to_ring F t)) :=
  calc (B.map_stab ℓ S).map t = B.op ℓ (matrix_map_int_to_ring (𝓞 F) t) (B.map_stab ℓ S) := (B.op_matrix_map_eq ℓ t _).symm
    _ ≤ B.map_stab ℓ (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_map_int_to_ring (𝓞 F) t))) := B.tate_data ℓ _ S
    _ = B.map_stab ℓ (S.map (matrix_map_int_to_ring F t)) := by rw [ring_hom_map_matrix_id]

private theorem map_le_mapped (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.map_stab ℓ (S.map (matrix_map_int_to_ring F u)) ≤ (B.map_stab ℓ S).map u := by
  have h := valuation_map_inequality B ℓ v (S.map (matrix_map_int_to_ring F u))
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← int_matrix_map_mul_matrix_valuation_lattice_height, hvu, int_matrix_map_one_matrix_valuation_lattice_height, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one] at h
  calc B.map_stab ℓ (S.map (matrix_map_int_to_ring F u)) = ((B.map_stab ℓ (S.map (matrix_map_int_to_ring F u))).map v).map u := by
        rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, huv, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
    _ ≤ (B.map_stab ℓ S).map u := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono u h

private def shear_map : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def swap_block_matrix_inv : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem row_update_mul_swap_block_inv_eq_one_right : swap_block_matrix_inv * shear_map = 1 := by
  simp [shear_map, swap_block_matrix_inv, fromBlocks_multiply]

private theorem swap_block_inv_mul_row_update_eq_one_left : shear_map * swap_block_matrix_inv = 1 := by
  simp [shear_map, swap_block_matrix_inv, fromBlocks_multiply]

private theorem swap_block_matrix_col_decomp : left_inclusion_matrix Unit Unit * shear_map = fromCols 1 1 := by
  ext k (i | i) <;> simp [shear_map, mul_apply, left_inclusion_matrix]

private theorem swap_block_matrix_map_eq_self (R : Type) [CommRing R] : matrix_map_int_to_ring R shear_map = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [shear_map, matrix_map_int_to_ring]

private theorem from_cols_unit_matrix_identity (R : Type) [CommRing R] :
    matrix_map_int_to_ring R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [matrix_map_int_to_ring]

private theorem map_sum_elim_zero {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    base_tag_true W (matrix_map_int_to_ring R (right_inclusion_matrix Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [mulVec_apply_x, right_inclusion_matrix, matrix_map_int_to_ring]

private theorem map_join_sup (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F) (S S' : B.M.Sub Unit) :
    ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map)).map (matrix_map_int_to_ring F (left_inclusion_matrix Unit Unit)) = S ⊔ S' := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← int_matrix_map_mul_matrix_valuation_lattice_height, swap_block_matrix_col_decomp, from_cols_unit_matrix_identity, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

private theorem map_join_inf (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F) (S S' : B.M.Sub Unit) :
    ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map)).reindex_T (matrix_map_int_to_ring F (right_inclusion_matrix Unit Unit)) = S ⊓ S' :=
        matroid_structure_entropy_decomposition_determinant_2.Sub.sub_ext_iff_mem fun y => by
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_inf_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, map_sum_elim_zero,
      swap_block_matrix_map_eq_self,
    matrix_toLin_fromBlocks, mulVec_one_x, mulVec_zero_2, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem height_bound_by_prime_val (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map)) ≠ ∞) :
    B.sup_relation_real ℓ S S' ≤ (B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map))).toReal := by
  have hle : (B.map_stab ℓ ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map))).map (left_inclusion_matrix Unit Unit) ≤
      B.map_stab ℓ S ⊔ B.map_stab ℓ S' :=
    calc (B.map_stab ℓ ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map))).map (left_inclusion_matrix Unit Unit)
        ≤ ((B.map_stab ℓ (S.Sub_sum S')).map shear_map).map (left_inclusion_matrix Unit Unit) :=
          matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (map_le_mapped B ℓ row_update_mul_swap_block_inv_eq_one_right swap_block_inv_mul_row_update_eq_one_left _)
      _ = B.map_stab ℓ S ⊔ B.map_stab ℓ S' := by
          rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, swap_block_matrix_col_decomp, B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one,
              matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
  unfold witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime at h ⊢
  rw [map_join_sup] at h ⊢
  exact ENNReal.toReal_mono h (distance_structure_entropy_decomposition_determinant.rel_antimono_right _ _ hle)

private theorem height_bound_by (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F) (S S' : B.M.Sub Unit)
    (h : B.log_weighted_sum_ennreal (left_inclusion_matrix Unit Unit) ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map)) ≠ ∞) :
    B.ultrafilter_weighted_prime_log_sum S S' ≤ B.galois_action_hom (left_inclusion_matrix Unit Unit) ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map)) := by
  have fin : ∀ ℓ : Nat.Primes, B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit)
      ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.sup_relation_real ℓ S S' ≤
      Real.log ℓ * (B.local_relation_at_prime ℓ (left_inclusion_matrix Unit Unit) ((S.Sub_sum S').map (matrix_map_int_to_ring F shear_map))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (height_bound_by_prime_val B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have house_nonneg_house_function_and_theta_polynomials : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.sup_relation_real ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le house_nonneg_house_function_and_theta_polynomials hle) hsum

private theorem matrix_max_abs_entry_le_one : matrix_max_abs_entry shear_map ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [shear_map]

private theorem row_update_log_support_bound : row_support_log_sum shear_map ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : shear_map = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := integer_matrix_height_bounds.fromRows_log_bound (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := integer_matrix_height_bounds.fromRows_log_bound (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, integer_matrix_height_bounds.fromRows_additive_integer_matrix_height_bounds]
  exact_mod_cast add_le_add h₁ h₂

theorem submodular_like_inequality_main : submodular_like_inequality := by
  intro A S S' hS hS'
  have hX : A.B.sub_module_closure_inductive (S.Sub_sum S') := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum hS hS'
  have h_g_le_x : A.B.sub_module_closure_inductive ((S.Sub_sum S').map (matrix_map_int_to_ring A.F shear_map)) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ hX
  have inj : Function.Injective shear_map.mulVec := fun x y e => by
    have := congrArg swap_block_matrix_inv.mulVec e
    simpa [mulVec_mulVec, row_update_mul_swap_block_inv_eq_one_right] using this
  have h_zero_locus_prop := A.dg.mapped_sub shear_map _ hX inj
  have h_k_g_snd := A.dg.cut _ h_g_le_x
  rw [map_join_sup, map_join_inf] at h_k_g_snd
  rw [A.dg.Sub_sum _ _ hS hS'] at h_zero_locus_prop
  have h_measure_bound_2 := matrix_index_nonneg A.B shear_map (S.Sub_sum S')
  have h_val_bound := height_bound_by A.B S S' (A.dg.summable (left_inclusion_matrix Unit Unit) _ h_g_le_x)
  have hnorm : Real.log (matrix_max_abs_entry shear_map) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast matrix_max_abs_entry_le_one)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (S.Sub_sum S')) hnorm
  have hrows := row_update_log_support_bound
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
