module
public import Proofs.mahler_measure_lattice_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix height_discriminant_degree_bounds

private theorem positive_definite_diagonal_lower_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ k, δ ≤ congruent_transform Y U k k := by
  obtain ⟨ε, hε, hle⟩ := positive_definite_lower_bound hY
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun U hU k ↦ ?_⟩
  have hcol : (fun i ↦ U i k) ≠ 0 := by
    intro h
    exact hU.ne_zero (det_eq_zero_of_column_eq_zero k fun i ↦ congrFun h i)
  rw [congruent_transform_entry]
  exact (min_le_left _ _).trans (hle _ hcol)

private theorem finite_unimodular_product_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    (P : ℝ) :
    {U : Matrix (Fin g) (Fin g) ℤ | IsUnit U.det ∧ ∏ i, congruent_transform Y U i i ≤ P}.Finite := by
  obtain ⟨δ, hδ, hδ1, hle⟩ := positive_definite_diagonal_lower_bound hY
  obtain ⟨K, hK⟩ := integer_points_bounded hY (P / δ ^ g)
  refine (Set.finite_Icc (-(fun _ _ ↦ K) : Fin g → Fin g → ℤ) (fun _ _ ↦ K)).subset ?_
  rintro (U : Matrix (Fin g) (Fin g) ℤ) ⟨hU, hP⟩
  have hentry : ∀ k, congruent_transform Y U k k ≤ P / δ ^ g := by
    intro k
    rw [le_div_iff₀ (pow_pos hδ g)]
    have h1 : δ ^ g ≤ ∏ i ∈ Finset.univ.erase k, congruent_transform Y U i i := by
      calc δ ^ g ≤ δ ^ (Finset.univ.erase k).card :=
            pow_le_pow_of_le_one hδ.le hδ1 (Finset.card_erase_le.trans (by simp))
        _ = ∏ i ∈ Finset.univ.erase k, δ := (Finset.prod_const δ).symm
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) (fun i _ ↦ hle U hU i)
    calc congruent_transform Y U k k * δ ^ g
        ≤ congruent_transform Y U k k * ∏ i ∈ Finset.univ.erase k, congruent_transform Y U i i :=
          mul_le_mul_of_nonneg_left h1 (hδ.le.trans (hle U hU k))
      _ = ∏ i, congruent_transform Y U i i :=
          Finset.mul_prod_erase Finset.univ (fun i ↦ congruent_transform Y U i i) (Finset.mem_univ k)
      _ ≤ P := hP
  have hb : ∀ i k, |U i k| ≤ K := fun i k ↦
    hK (fun i ↦ U i k) (by have := hentry k; rwa [congruent_transform_entry] at this) i
  refine Set.mem_Icc.2 ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
  · simpa using (abs_le.1 (hb i k)).1
  · exact (abs_le.1 (hb i k)).2

private theorem transvection_diagonal_entry_formula {g : ℕ} {G : Matrix (Fin g) (Fin g) ℝ}
    (hG : Gᵀ = G) {i j : Fin g} (hij : i ≠ j) (c : ℤ) (k : Fin g) :
    congruent_transform G (transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
  have hji : G j i = G i j := by simpa using congrFun (congrFun hG i) j
  rw [congruent_transform_entry]
  split_ifs with hk
  · subst hk
    have hcol : (fun l ↦ ((transvection i k c l k : ℤ) : ℝ)) =
        Pi.single k 1 + (c : ℝ) • Pi.single i 1 := by
      funext l
      by_cases hl : l = k
      · subst hl
        simp [transvection, hij]
      · by_cases hli : l = i
        · subst hli
          simp [transvection, hl]
        · simp [transvection, one_apply, hl, hli, Ne.symm hli]
    rw [hcol]
    simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, dotProduct_smul,
      smul_dotProduct, mulVec_single_one, single_dotProduct, col_apply, smul_eq_mul, one_mul]
    rw [hji]
    ring
  · have hcol : (fun l ↦ ((transvection i j c l k : ℤ) : ℝ)) = Pi.single k 1 := by
      funext l
      simp [transvection, one_apply, Pi.single_apply, Ne.symm hk]
    rw [hcol]
    simp

private theorem lagrange_reduction_existence {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) {U₀ : Matrix (Fin g) (Fin g) ℤ} (hU₀ : IsUnit U₀.det) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∏ i, congruent_transform Y U i i ≤ ∏ i, congruent_transform Y U₀ i i ∧
        ∀ i j, i ≠ j → 2 * |congruent_transform Y U i j| ≤ congruent_transform Y U i i := by
  have hfin := finite_unimodular_product_bound hY (∏ i, congruent_transform Y U₀ i i)
  obtain ⟨U, h_min_image_5, exists_orthogonal_nilpotent_element⟩ := hfin.toFinset.exists_min_image (fun U ↦ ∏ i, congruent_transform Y U i i)
    ⟨U₀, hfin.mem_toFinset.2 ⟨hU₀, le_rfl⟩⟩
  obtain ⟨hU, u_maximal⟩ := hfin.mem_toFinset.1 h_min_image_5
  refine ⟨U, hU, u_maximal, fun i j hij ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h_pos_def_2 : (congruent_transform Y U).PosDef := pos_def_preserved_under_integer_transform hY hU
  have h_q_6 : (congruent_transform Y U)ᵀ = congruent_transform Y U := by
    have := h_pos_def_2.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set G := congruent_transform Y U with h_zero
  set c : ℤ := if 0 ≤ G i j then -1 else 1 with hc
  have power_series_homogenized_eval : 2 * (c : ℝ) * G i j = -(2 * |G i j|) := by
    rw [hc]
    split_ifs with h
    · rw [abs_of_nonneg h]; push_cast; ring
    · rw [abs_of_neg (not_le.1 h)]; push_cast; ring
  have norm_inv_two_complex_le_one : (c : ℝ) ^ 2 = 1 := by
    rw [hc]; split_ifs <;> norm_num
  have hU' : IsUnit (U * transvection i j c).det := by
    rw [det_mul, det_transvection_of_ne _ _ hij, mul_one]
    exact hU
  have hdiag : ∀ k, congruent_transform Y (U * transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
    intro k
    rw [congruent_transform_mul_assoc]
    exact transvection_diagonal_entry_formula h_q_6 hij c k
  have h_j_lt_w : congruent_transform Y (U * transvection i j c) j j < G j j := by
    simp only [hdiag, ↓reduceIte, power_series_homogenized_eval, norm_inv_two_complex_le_one]
    linarith
  have h_prod_bound : ∏ k ∈ Finset.univ.erase j, congruent_transform Y (U * transvection i j c) k k =
      ∏ k ∈ Finset.univ.erase j, G k k :=
    Finset.prod_congr rfl fun k hk ↦ by simp [hdiag, Finset.ne_of_mem_erase hk]
  have hpos : 0 < ∏ k ∈ Finset.univ.erase j, G k k := Finset.prod_pos fun k _ ↦ h_pos_def_2.diag_pos
  have hlt' : ∏ k, congruent_transform Y (U * transvection i j c) k k < ∏ k, G k k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun k ↦ G k k) (Finset.mem_univ j), h_prod_bound]
    exact mul_lt_mul_of_pos_right h_j_lt_w hpos
  have hmem : U * transvection i j c ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨hU', hlt'.le.trans u_maximal⟩
  exact absurd (exists_orthogonal_nilpotent_element _ hmem) (not_le.2 hlt')


theorem main_theorem_gaussian_theta_transformations_15 : reduction_from_hypothesis := by
  intro C hC g
  obtain ⟨c_pos, hA⟩ := hC g
  refine ⟨by unfold scaled_bound_from_C; positivity, fun Y hY ↦ ?_⟩
  obtain ⟨U₀, hU₀, h_local_open⟩ := hA Y hY
  obtain ⟨U₁, hU₁, hu1_2, h_main_bound_3⟩ := lagrange_reduction_existence hY hU₀
  set σ := Tuple.sort (fun i ↦ congruent_transform Y U₁ i i)
  have hU : IsUnit (U₁.submatrix id σ).det := by
    rw [det_permute']
    exact IsUnit.mul (by simp) hU₁
  refine ⟨U₁.submatrix id σ, hU, ?_⟩
  have hY' : congruent_transform Y (U₁.submatrix id σ) = (congruent_transform Y U₁).submatrix σ σ :=
    transform_commutes_with_submatrix_permutation Y U₁ σ
  change (∀ i j, i ≤ j →
      congruent_transform Y (U₁.submatrix id σ) i i ≤ congruent_transform Y (U₁.submatrix id σ) j j) ∧
    (∀ i j, i < j →
      2 * |congruent_transform Y (U₁.submatrix id σ) i j| ≤ congruent_transform Y (U₁.submatrix id σ) i i) ∧
    ∀ m : Fin g → ℝ, 1 / (C g * (g.factorial * g + 1)) *
      ∑ i, congruent_transform Y (U₁.submatrix id σ) i i * m i ^ 2 ≤
        m ⬝ᵥ congruent_transform Y (U₁.submatrix id σ) *ᵥ m
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun m ↦ ?_⟩
  · rw [hY']
    exact Tuple.monotone_sort (fun i ↦ congruent_transform Y U₁ i i) hij
  · rw [hY']
    exact h_main_bound_3 (σ i) (σ j) (σ.injective.ne hij.ne)
  · have H_product_rule : ∏ i, congruent_transform Y (U₁.submatrix id σ) i i ≤
        C g * (congruent_transform Y (U₁.submatrix id σ)).det := by
      rw [congruent_transform_det_preserved Y hU, hY']
      calc ∏ i, (congruent_transform Y U₁).submatrix σ σ i i = ∏ i, congruent_transform Y U₁ i i :=
            Equiv.prod_comp σ (fun i ↦ congruent_transform Y U₁ i i)
        _ ≤ _ := hu1_2.trans h_local_open
    have h := diagonal_sum_bound (pos_def_preserved_under_integer_transform hY hU) c_pos H_product_rule m
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h
      _ = _ := by ring

end bounded_height_framework_2.gaussian_theta_transformations
