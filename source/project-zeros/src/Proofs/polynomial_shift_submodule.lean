module

public import Proofs.submodule_dimension_delta

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

namespace shift_map_submodule_rank

section section_block

variable {A : Type} [CommRing A]

theorem polynomial_X_pow_coefficient_composition (a c i j e : ℕ) (h : c + j ≤ i) :
    poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ a : A[X]) i e * poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ c) j i = poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ (a + c)) j e := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨c + n, by have := n.isLt; omega⟩]
  · simp [add_assoc]
  · intro m _ hm
    have hm' : (m : ℕ) ≠ c + n := fun h' => hm (Fin.ext h')
    simp [hm']
  · simp

theorem trunc_X_pow_coefficient_vanishes (b c i j : ℕ) (h : b ≤ c) :
    trunc A b i * poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ c : A[X]) j i = 0 := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [trunc, poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hr := r.isLt
  by_cases h1 : (r : ℕ) = m
  · have h2 : ¬ ((m : ℕ) = c + n) := by omega
    simp [h2]
  · simp [h1]

theorem shift_coefficient_X_pow_inverse (a i e : ℕ) (h : a + i ≤ e) :
    ite_choice A (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)) * poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ a : A[X]) i e = 1 := by
  ext m n
  erw [Matrix.mul_apply]
  simp only [ite_choice, poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨a + m, by have := m.isLt; omega⟩]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro r _ hr
    simp [hr]
  · simp

theorem shift_x_pow_zero_identity (e : ℕ) : poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ 0 : A[X]) e e = 1 := by
  ext r n
  simp [poly_coeff_matrix_matrix_step_filtration_foundations, Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

end section_block

section height_bounds_and_polynomial_evaluation

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem shift_bottom_is_bottom (a i e : ℕ) (h : a + i ≤ e) :
    ((⊥ : M.Sub (Fin e)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc ((⊥ : M.Sub (Fin e)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i))
      ≤ (((⊥ : M.Sub (Fin i)).preimage_2
          (ite_choice K (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)))).preimage_2
          (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ bot_le
    _ = ⊥ := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, shift_coefficient_X_pow_inverse a i e h, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]

theorem shift_preserves_rank (a i e : ℕ) (h : a + i ≤ e) (S : M.Sub (Fin i)) :
    finite_strict_complete_distance.is_pow_of_succ (S.map (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin e)) = finite_strict_complete_distance.is_pow_of_succ S := by
  have hl := finite_strict_complete_distance.rank_map_decomposition (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ a : K[X]) i e) S
  rw [shift_bottom_is_bottom a i e h, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero, add_zero] at hl
  exact hl.symm

theorem shift_sup_decomposition_shift_map_submodule_rank {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι K}
    (ht : ((⊥ : M.Sub κ).preimage_2 t : M.Sub ι) = ⊥) (T : M.Sub κ) (K₀ : M.Sub ι) :
    ((T ⊔ K₀.map t).preimage_2 t : M.Sub ι) = T.preimage_2 t ⊔ K₀ := by
  have hinj : ∀ S : M.Sub ι, ((S.map t).preimage_2 t : M.Sub ι) = S := fun S => by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq, ht, sup_bot_eq]
  calc ((T ⊔ K₀.map t).preimage_2 t : M.Sub ι)
      = ((((T ⊔ K₀.map t).preimage_2 t : M.Sub ι).map t).preimage_2 t : M.Sub ι) := (hinj _).symm
    _ = (((T.preimage_2 t ⊔ K₀ : M.Sub ι)).map t).preimage_2 t := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow,
          (inf_sup_assoc_of_le T (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t (le_top : K₀ ≤ ⊤)))]
    _ = T.preimage_2 t ⊔ K₀ := hinj _

theorem trunc_bottom_shift_image (b i : ℕ) (hb : b ≤ i) :
    ((⊥ : M.Sub (Fin b)).preimage_2 (trunc K b i) : M.Sub (Fin i)) =
      (⊤ : M.Sub (Fin (i - b))).map (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ b : K[X]) (i - b) i) := by
  refine le_antisymm ?_ ?_
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot] at hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
    refine ⟨fun m => x ⟨m + b, by have := m.isLt; omega⟩, by simp, ?_⟩
    funext r
    rw [mulVec_apply_x]
    simp only [poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, Polynomial.coeff_X_pow]
    by_cases hr : b ≤ (r : ℕ)
    · rw [Finset.sum_eq_single ⟨r - b, by have := r.isLt; omega⟩]
      · rw [ite_eq_left (by dsimp only; omega), one_smul]
        congr 1
        ext
        dsimp only
        omega
      · intro m _ hm
        rw [ite_eq_right, zero_smul]
        intro h'
        apply hm
        ext
        dsimp only
        omega
      · simp
    · rw [Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), zero_smul]]
      have h0 := congrFun hx ⟨r, by omega⟩
      rw [mulVec_apply_x, Finset.sum_eq_single r] at h0
      · simpa [trunc] using h0.symm
      · intro m _ hm
        rw [trunc, ite_eq_right, zero_smul]
        intro h'
        exact hm (Fin.ext h'.symm)
      · simp
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, trunc_X_pow_coefficient_vanishes b b i (i - b) le_rfl,
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]

theorem basis_shift_contraction_identity (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {q e : ℕ}
    (h : q ≤ e) : (𝔟.truncation_submodule g e).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (Polynomial.X ^ (e - q) : K[X]) q e) = 𝔟.truncation_submodule g q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact 𝔟.shift_index_identity hg q n

end height_bounds_and_polynomial_evaluation

theorem index_set_bounds {pair_relation_def b i : ℕ} (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) (hi : i ∈ multiples_up_to_bound pair_relation_def b) :
    b ≤ i ∧ i ≤ 2 * pair_relation_def := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
  rw [Finset.mem_Icc] at ht
  refine ⟨Nat.le_mul_of_pos_left b (by omega), ?_⟩
  calc t * b ≤ 2 * pair_relation_def / b * b := Nat.mul_le_mul_right b ht.2
    _ = 2 * pair_relation_def := Nat.div_mul_cancel h_ceil_bound_13

theorem index_set_gap {pair_relation_def b i j : ℕ} (hj : j ∈ multiples_up_to_bound pair_relation_def b) (hi : i ∈ multiples_up_to_bound pair_relation_def b) (h : j < i) :
    j + b ≤ i := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
  have hst : s < t := Nat.lt_of_mul_lt_mul_right h
  calc s * b + b = (s + 1) * b := by ring
    _ ≤ t * b := Nat.mul_le_mul_right b hst

end shift_map_submodule_rank

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

open shift_map_submodule_rank in
theorem filtration_shift_trunc_identity {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def) {B : ℕ → integral_element_structure A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).bdd_above_condition) (v : Fin k) {i : ℕ} (hi : i ∈ multiples_up_to_bound F.pair_relation_def b) :
    (((F.submodule_for_index b B v).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def))).map
        (trunc ℚ b i) : A.M.Sub (Fin b)) = (B i).truncation_submodule (F.E.g v) b := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  obtain ⟨main_hypothesis_chain_two_unconditional, i_le_k_pow13⟩ := index_set_bounds h_ceil_bound_13 hi
  apply le_antisymm
  · have key : F.submodule_for_index b B v ≤ (B i).truncation_submodule (F.E.g v) (2 * F.pair_relation_def) ⊔
        (((⊥ : A.M.Sub (Fin b)).preimage_2 (trunc ℚ b i) : A.M.Sub (Fin i)).map
          (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def)) : A.M.Sub (Fin (2 * F.pair_relation_def))) := by
      unfold labeled_edge_structure.submodule_for_index submodule_from_matrix_and_basis
      refine iSup₂_le fun j hj => ?_
      obtain ⟨hbj, h_j_lt_bound⟩ := index_set_bounds h_ceil_bound_13 hj
      rcases le_or_gt i j with hij | hji
      · refine le_sup_of_le_left ?_
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, basis_shift_contraction_identity (B i) hg h_j_lt_bound]
        exact integral_element_structure.monotone_in_lattice_order (hB hij) _ _
      · refine le_sup_of_le_right ?_
        have sieve_nonzero_cond := index_set_gap hj hi hji
        calc _ ≤ ((⊤ : A.M.Sub (Fin j)).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - j)) j (2 * F.pair_relation_def)) :
                A.M.Sub (Fin (2 * F.pair_relation_def))) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ le_top
          _ = (((⊤ : A.M.Sub (Fin j)).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (i - j)) j i) : A.M.Sub (Fin i)).map
                (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - i)) i (2 * F.pair_relation_def)) : A.M.Sub (Fin (2 * F.pair_relation_def))) := by
              rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
              erw [polynomial_X_pow_coefficient_composition (2 * F.pair_relation_def - i) (i - j) i j (2 * F.pair_relation_def) (by omega)]
              rw [show 2 * F.pair_relation_def - i + (i - j) = 2 * F.pair_relation_def - j by omega]
          _ ≤ _ := by
              refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ?_
              rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
              erw [trunc_X_pow_coefficient_vanishes b (i - j) i j (by omega)]
              rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top]
    have hK := shift_sup_decomposition_shift_map_submodule_rank (M := A.M)
      (shift_bottom_is_bottom (2 * F.pair_relation_def - i) i (2 * F.pair_relation_def) (by omega))
      ((B i).truncation_submodule (F.E.g v) (2 * F.pair_relation_def)) ((⊥ : A.M.Sub (Fin b)).preimage_2 (trunc ℚ b i))
    rw [basis_shift_contraction_identity (B i) hg i_le_k_pow13] at hK
    calc _ ≤ ((((B i).truncation_submodule (F.E.g v) i ⊔ (⊥ : A.M.Sub (Fin b)).preimage_2 (trunc ℚ b i))).map
            (trunc ℚ b i) : A.M.Sub (Fin b)) :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ key).trans hK.le)
      _ ≤ _ := by
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, (B i).map_trunc_compatibility_filtration_winding_number_lattice_3 hg main_hypothesis_chain_two_unconditional]
          exact sup_le le_rfl (((matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2 (B := ⊥)).2 le_rfl).trans bot_le)
  · rw [← (B i).map_trunc_compatibility_filtration_winding_number_lattice_3 hg main_hypothesis_chain_two_unconditional]
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ?_)
    unfold labeled_edge_structure.submodule_for_index submodule_from_matrix_and_basis
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ multiples_up_to_bound F.pair_relation_def b) =>
      (((B j).truncation_submodule (F.E.g v) j).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - j)) j (2 * F.pair_relation_def)) :
        A.M.Sub (Fin (2 * F.pair_relation_def)))) i hi le_rfl

open shift_map_submodule_rank in
theorem filtration_rank_formula {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def) {B : ℕ → integral_element_structure A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).bdd_above_condition) (v : Fin k) :
    finite_strict_complete_distance.is_pow_of_succ (F.submodule_for_index b B v) = b * ∑ i ∈ multiples_up_to_bound F.pair_relation_def b, (B i).rank_in_subset := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  have hm : 2 * F.pair_relation_def / b * b = 2 * F.pair_relation_def := Nat.div_mul_cancel h_ceil_bound_13
  have step : ∀ s, s ≤ 2 * F.pair_relation_def / b →
      finite_strict_complete_distance.is_pow_of_succ (F.submodule_for_index b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
        (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - s * b)) (s * b) (2 * F.pair_relation_def)) : A.M.Sub (Fin (2 * F.pair_relation_def))))
        = b * ∑ t ∈ Finset.Icc 1 s, (B (t * b)).rank_in_subset := by
    intro s
    induction s with
    | zero =>
      intro _
      have product_valuation_bound_relation_valuation_construction : ∀ j, j = 0 →
          ((⊤ : A.M.Sub (Fin j)).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - j)) j (2 * F.pair_relation_def)) :
            A.M.Sub (Fin (2 * F.pair_relation_def))) = ⊥ := by
        rintro j rfl
        have h0 : (⊤ : A.M.Sub (Fin 0)) = ⊥ := by
          ext x
          simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_top, Submodule.mem_bot, true_iff]
          exact Subsingleton.elim _ _
        rw [h0, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]
      rw [product_valuation_bound_relation_valuation_construction _ (Nat.zero_mul b), inf_bot_eq, finite_strict_complete_distance.rank_bot_zero]
      simp
    | succ s ih =>
      intro hs
      have e1 : (s + 1) * b = s * b + b := by ring
      have hi : (s + 1) * b ∈ multiples_up_to_bound F.pair_relation_def b :=
        Finset.mem_image.2 ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, hs⟩, rfl⟩
      obtain ⟨main_hypothesis_chain_two_unconditional, i_le_k_pow13⟩ := index_set_bounds h_ceil_bound_13 hi
      have h_exists_7 : ∀ j, j = s * b →
          F.submodule_for_index b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - j)) j (2 * F.pair_relation_def)) :
            A.M.Sub (Fin (2 * F.pair_relation_def))) =
          F.submodule_for_index b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - s * b)) (s * b) (2 * F.pair_relation_def)) : A.M.Sub (Fin (2 * F.pair_relation_def))) := by
        rintro j rfl
        rfl
      have hC : F.submodule_for_index b B v ⊓ ((⊤ : A.M.Sub (Fin ((s + 1) * b))).map
            (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - (s + 1) * b)) ((s + 1) * b) (2 * F.pair_relation_def)) :
              A.M.Sub (Fin (2 * F.pair_relation_def))) =
          (((F.submodule_for_index b B v).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - (s + 1) * b)) ((s + 1) * b) (2 * F.pair_relation_def)) :
            A.M.Sub (Fin ((s + 1) * b))).map
            (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - (s + 1) * b)) ((s + 1) * b) (2 * F.pair_relation_def))) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_comm]
      have e2 : ((((F.submodule_for_index b B v).preimage_2
            (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - (s + 1) * b)) ((s + 1) * b) (2 * F.pair_relation_def)) :
              A.M.Sub (Fin ((s + 1) * b))) ⊓ (⊥ : A.M.Sub (Fin b)).preimage_2 (trunc ℚ b ((s + 1) * b))).map
            (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - (s + 1) * b)) ((s + 1) * b) (2 * F.pair_relation_def)) :
              A.M.Sub (Fin (2 * F.pair_relation_def))) =
          F.submodule_for_index b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - s * b)) (s * b) (2 * F.pair_relation_def)) : A.M.Sub (Fin (2 * F.pair_relation_def))) := by
        rw [trunc_bottom_shift_image b _ main_hypothesis_chain_two_unconditional, inf_comm, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
        erw [polynomial_X_pow_coefficient_composition (2 * F.pair_relation_def - (s + 1) * b) b ((s + 1) * b) ((s + 1) * b - b) (2 * F.pair_relation_def) (by omega)]
        rw [show 2 * F.pair_relation_def - (s + 1) * b + b = 2 * F.pair_relation_def - ((s + 1) * b - b) by omega, inf_comm]
        exact h_exists_7 _ (by omega)
      rw [hC, shift_preserves_rank _ _ _ (by omega), finite_strict_complete_distance.rank_map_decomposition (trunc ℚ b ((s + 1) * b)),
        F.filtration_shift_trunc_identity hb h_ceil_bound_13 hB hfin v hi, (B _).degree_of_group_action hg b,
        ← shift_preserves_rank (M := A.M) (2 * F.pair_relation_def - (s + 1) * b) ((s + 1) * b) (2 * F.pair_relation_def) (by omega) (_ ⊓ _),
        e2, ih (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      ring
  have term_dcreeo : ∀ j, j = 2 * F.pair_relation_def →
      F.submodule_for_index b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : ℚ[X]) ^ (2 * F.pair_relation_def - j)) j (2 * F.pair_relation_def)) :
        A.M.Sub (Fin (2 * F.pair_relation_def))) = F.submodule_for_index b B v := by
    rintro j rfl
    rw [Nat.sub_self]
    erw [shift_x_pow_zero_identity]
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, inf_top_eq]
  rw [← term_dcreeo _ hm, step _ le_rfl, multiples_up_to_bound,
    Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h]

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
