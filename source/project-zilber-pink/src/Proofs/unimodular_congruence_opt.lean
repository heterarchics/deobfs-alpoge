module

public import Proofs.hermitian_congruence_bounds

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_3

open Matrix

theorem chain_has_minimum {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ upper_sub : Matrix (Fin g) (Fin g) ℤ, IsUnit upper_sub.det ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → product_of_congruence_diagonal upper_sub Y ≤ product_of_congruence_diagonal U Y := by
  obtain ⟨l, hl, diag_conjugator_low_eigenvalue⟩ := posdef_quadratic_form_lower_bound hY
  set m0 := min l 1 with hm0
  have h_m0_pos : 0 < m0 := lt_min hl one_pos
  have m0_le_one : m0 ≤ 1 := min_le_right _ _
  have unit_det_congr_bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ i, m0 ≤ congr U Y i i := by
    intro U hU i
    rw [congr_equals_column_dot_product]
    have h1 := congr_row_dot_product_ge_one hU i
    have h2 := diag_conjugator_low_eigenvalue (vec_single_of_vanishing U i)
    have h3 : m0 ≤ l := min_le_left _ _
    nlinarith
  set L := m0 ^ g with hL
  have h_pow_pos_6 : 0 < L := pow_pos h_m0_pos g
  have key : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ j, congr U Y j j * L ≤ product_of_congruence_diagonal U Y := by
    intro U hU j
    rw [product_of_congruence_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_le_mul_of_nonneg_left _ (congr_diagonal_positive hY hU j).le
    calc L = m0 ^ g := rfl
      _ ≤ m0 ^ (Finset.univ.erase j).card := by
        apply pow_le_pow_of_le_one h_m0_pos.le m0_le_one
        calc (Finset.univ.erase j).card ≤ Finset.univ.card := Finset.card_erase_le
          _ = g := by simp
      _ = ∏ _i ∈ Finset.univ.erase j, m0 := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.univ.erase j, congr U Y i i :=
        Finset.prod_le_prod₀ (fun _ _ => h_m0_pos.le) (fun i _ => unit_det_congr_bound U hU i)
  set K : ℤ := ⌈product_of_congruence_diagonal 1 Y / L / l⌉ with hK
  have bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → product_of_congruence_diagonal U Y ≤ product_of_congruence_diagonal 1 Y →
      ∀ k j, U k j ∈ Set.Icc (-K) K := by
    intro U hU hP k j
    have h1 : congr U Y j j ≤ product_of_congruence_diagonal 1 Y / L := by
      rw [le_div_iff₀ h_pow_pos_6]; exact (key U hU j).trans hP
    have h2 : vec_single_of_vanishing U j ⬝ᵥ vec_single_of_vanishing U j ≤ product_of_congruence_diagonal 1 Y / L / l := by
      rw [le_div_iff₀ hl]
      have := diag_conjugator_low_eigenvalue (vec_single_of_vanishing U j)
      rw [congr_equals_column_dot_product] at h1
      linarith
    have h3 : |(U k j : ℝ)| ≤ (K : ℝ) := by
      have a := abs_le_square_int (U k j)
      have b := congr_entry_sq_le_dot_product U j k
      have c := Int.le_ceil (product_of_congruence_diagonal 1 Y / L / l)
      simp only [vec_single_of_vanishing] at b
      linarith
    have h4 : |U k j| ≤ K := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    exact abs_le.mp h4
  let S : Set (Matrix (Fin g) (Fin g) ℤ) := {U | IsUnit U.det ∧ product_of_congruence_diagonal U Y ≤ product_of_congruence_diagonal 1 Y}
  have hfin : S.Finite := by
    have height_product_bound_height_invariance_and_dependence : (Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Set.Icc (-K) K).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine height_product_bound_height_invariance_and_dependence.subset ?_
    intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro k j
    exact bound U hU.1 hU.2 k j
  have h_one_mem_2 : (1 : Matrix (Fin g) (Fin g) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨upper_sub, h_bound_57, exists_orthogonal_nilpotent_element⟩ := Set.exists_min_image S (fun U => product_of_congruence_diagonal U Y) hfin ⟨1, h_one_mem_2⟩
  refine ⟨upper_sub, h_bound_57.1, fun U hU => ?_⟩
  by_cases h : product_of_congruence_diagonal U Y ≤ product_of_congruence_diagonal 1 Y
  · exact exists_orthogonal_nilpotent_element U ⟨hU, h⟩
  · exact (exists_orthogonal_nilpotent_element 1 h_one_mem_2).trans (le_of_not_ge h)

theorem off_diagonal_bound_optimal {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (exists_orthogonal_nilpotent_element : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → product_of_congruence_diagonal U Y ≤ product_of_congruence_diagonal V Y)
    (i j : Fin g) (hij : i ≠ j) : 2 * |congr U Y i j| ≤ congr U Y i i := by
  have step : ∀ s : ℤ, s ^ 2 = 1 → 0 ≤ 2 * (s : ℝ) * congr U Y i j + congr U Y i i := by
    intro s hs
    have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
    set V := updateCol U j (fun k => U k j + s • U k i) with h_eval_3
    have hV : IsUnit V.det := by
      rw [h_eval_3, det_updateCol_add_smul_self U hij.symm s]; exact hU
    have h_scaled_eq_2 : ∀ k, k ≠ j → vec_single_of_vanishing V k = vec_single_of_vanishing U k := by
      intro k hk; ext m; simp [h_eval_3, vec_single_of_vanishing, updateCol_apply, hk]
    have sub_scaled_decomp : vec_single_of_vanishing V j = vec_single_of_vanishing U j + (s : ℝ) • vec_single_of_vanishing U i := by
      ext m; simp [h_eval_3, vec_single_of_vanishing, updateCol_apply]
    have hdiag : ∀ k, k ≠ j → congr V Y k k = congr U Y k k := by
      intro k hk; rw [congr_equals_column_dot_product, congr_equals_column_dot_product, h_scaled_eq_2 k hk]
    have j_eq_j_prime : congr V Y j j =
        congr U Y j j + 2 * (s : ℝ) * congr U Y i j + (s : ℝ) ^ 2 * congr U Y i i := by
      rw [congr_equals_column_dot_product, congr_equals_column_dot_product, congr_equals_column_dot_product, congr_equals_column_dot_product, sub_scaled_decomp]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [hermitian_dot_product_symmetry hY.1 (vec_single_of_vanishing U j) (vec_single_of_vanishing U i)]
      ring
    have hP := exists_orthogonal_nilpotent_element V hV
    rw [product_of_congruence_diagonal, product_of_congruence_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hP
    have h_prod_bound : ∏ k ∈ Finset.univ.erase j, congr V Y k k = ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_congr rfl fun k hk => hdiag k (Finset.ne_of_mem_erase hk)
    rw [h_prod_bound] at hP
    have hpos : 0 < ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_pos fun k _ => congr_diagonal_positive hY hU k
    have h1 := le_of_mul_le_mul_right hP hpos
    rw [j_eq_j_prime, hs'] at h1
    linarith
  have a := step 1 (by norm_num)
  have b := step (-1) (by norm_num)
  push_cast at a b
  rcases abs_cases (congr U Y i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem congr_perm_submatrix {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) (i j : Fin g) :
    congr (U.submatrix id σ) Y i j = congr U Y (σ i) (σ j) := by
  rw [congr_equals_column_dot_product, congr_equals_column_dot_product]
  rfl

theorem perm_preserves_unimodular {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (σ : Equiv.Perm (Fin g)) : IsUnit (U.submatrix id σ).det := by
  rw [det_permute']
  exact (Units.isUnit _).map (Int.castRingHom ℤ) |>.mul hU

theorem congr_perm_invariant {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) : product_of_congruence_diagonal (U.submatrix id σ) Y = product_of_congruence_diagonal U Y := by
  simp only [product_of_congruence_diagonal, congr_perm_submatrix]
  exact Equiv.prod_comp σ (fun i => congr U Y i i)

end iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_3
