module
public import Proofs.theta_series_shift_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

variable {g : ℕ}

def symmetric_matrix_entry (X : Matrix (Fin g) (Fin g) ℂ) (q : upper_triangle_indices g) : ℂ :=
  if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2

def quadratic_map_matrix (Q : Matrix (Fin g) (Fin g) ℂ) : Matrix (upper_triangle_indices g) (upper_triangle_indices g) ℂ :=
  Matrix.of fun q p => symmetric_matrix_entry (Qᵀ * symmetric_single_entry_matrix p * Q) q

theorem quadratic_map_entry_unfold (Q : Matrix (Fin g) (Fin g) ℂ) (q p : upper_triangle_indices g) :
    quadratic_map_matrix Q q p = symmetric_matrix_entry (Qᵀ * symmetric_single_entry_matrix p * Q) q :=
  rfl

private lemma symmetric_pair_indicator (p : upper_triangle_indices g) (a b : Fin g) :
    symmetric_single_entry_matrix p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [symmetric_single_entry_matrix, Matrix.single_apply]

theorem symm_matrix_sum_decomposition {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ q, symmetric_matrix_entry X q • symmetric_single_entry_matrix q = X := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, symmetric_pair_indicator]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : upper_triangle_indices g)]
    · by_cases h : a = b
      · subst h; simp [symmetric_matrix_entry]; ring
      · simp [symmetric_matrix_entry, h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : upper_triangle_indices g)]
    · simp [symmetric_matrix_entry, hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma symmetric_entry_linear {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (Y : ι → Matrix (Fin g) (Fin g) ℂ) (q : upper_triangle_indices g) :
    symmetric_matrix_entry (∑ r, c r • Y r) q = ∑ r, c r * symmetric_matrix_entry (Y r) q := by
  unfold symmetric_matrix_entry
  split_ifs <;> simp [Matrix.sum_apply, Finset.sum_div, mul_div_assoc]

private lemma basis_matrix_symmetric_orthonormal (p q : upper_triangle_indices g) :
    symmetric_matrix_entry (symmetric_single_entry_matrix p) q = if q = p then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [symmetric_matrix_entry, symmetric_pair_indicator, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h_mul_le_mul_4 : c = d
  · subst h_mul_le_mul_4
    by_cases h : a = c ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h2 : ¬ (c = a ∧ c = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      have h3 : ¬ (b = c ∧ a = c) := fun h' => h ⟨h'.2, h'.1⟩
      simp [h, h2, h3]
  · simp only [h_mul_le_mul_4, ↓reduceIte]
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h; simp [h_mul_le_mul_4]
    · have h3 : ¬ (b = c ∧ a = d) := by
        rintro ⟨rfl, rfl⟩
        exact h_mul_le_mul_4 (le_antisymm hcd hab)
      have h4 : ¬ (c = a ∧ d = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp [h, h3, h4]

theorem symm_basis_is_symm (p : upper_triangle_indices g) : (symmetric_single_entry_matrix p).IsSymm := by
  simp [Matrix.IsSymm, symmetric_single_entry_matrix, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma quadratic_map_anti_homomorphism (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    quadratic_map_matrix (Q₁ * Q₂) = quadratic_map_matrix Q₂ * quadratic_map_matrix Q₁ := by
  ext q p
  have hs : (Q₁ᵀ * symmetric_single_entry_matrix p * Q₁).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, (symm_basis_is_symm p).eq, Matrix.mul_assoc]
  have key : (Q₁ * Q₂)ᵀ * symmetric_single_entry_matrix p * (Q₁ * Q₂) =
      ∑ r, symmetric_matrix_entry (Q₁ᵀ * symmetric_single_entry_matrix p * Q₁) r • (Q₂ᵀ * symmetric_single_entry_matrix r * Q₂) := by
    conv_lhs => rw [Matrix.transpose_mul, show Q₂ᵀ * Q₁ᵀ * symmetric_single_entry_matrix p * (Q₁ * Q₂) =
      Q₂ᵀ * (Q₁ᵀ * symmetric_single_entry_matrix p * Q₁) * Q₂ by simp [Matrix.mul_assoc]]
    conv_lhs => rw [← symm_matrix_sum_decomposition hs]
    simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  simp only [quadratic_map_matrix, Matrix.of_apply, Matrix.mul_apply]
  rw [key, symmetric_entry_linear]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma quadratic_map_preserves_identity : quadratic_map_matrix (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext q p
  simp [quadratic_map_matrix, basis_matrix_symmetric_orthonormal, Matrix.one_apply]

private lemma quadratic_map_det_multiplicative (Q₁ Q₂ : Matrix (Fin g) (Fin g) ℂ) :
    (quadratic_map_matrix (Q₁ * Q₂)).det = (quadratic_map_matrix Q₁).det * (quadratic_map_matrix Q₂).det := by
  rw [quadratic_map_anti_homomorphism, Matrix.det_mul, mul_comm]

private lemma symmetric_entry_scalar_linear (c : ℂ) (Y : Matrix (Fin g) (Fin g) ℂ) (q : upper_triangle_indices g) :
    symmetric_matrix_entry (c • Y) q = c * symmetric_matrix_entry Y q := by
  unfold symmetric_matrix_entry
  split_ifs <;> simp [mul_div_assoc]

private lemma quadratic_map_diagonal (d : Fin g → ℂ) :
    quadratic_map_matrix (diagonal d) = diagonal fun q : upper_triangle_indices g => d q.1.1 * d q.1.2 := by
  have h : ∀ p : upper_triangle_indices g, (diagonal d)ᵀ * symmetric_single_entry_matrix p * diagonal d =
      (d p.1.1 * d p.1.2) • symmetric_single_entry_matrix p := by
    intro p
    ext a b
    simp only [diagonal_transpose, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      symmetric_pair_indicator]
    split_ifs with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · obtain ⟨rfl, rfl⟩ := h2; ring
    · ring
  ext q p
  simp only [quadratic_map_matrix, Matrix.of_apply, h, symmetric_entry_scalar_linear, basis_matrix_symmetric_orthonormal,
    diagonal_apply]
  split_ifs with hqp
  · subst hqp; ring
  · ring

private lemma prod_pair_mul_pow (d : Fin g → ℂ) :
    ∏ q : upper_triangle_indices g, d q.1.1 * d q.1.2 = (∏ j, d j) ^ (g + 1) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin g × Fin g => p.1 ≤ p.2)
    (fun p => by simp) (fun p : Fin g × Fin g => d p.1 * d p.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  have hsplit : ∀ j k : Fin g, (if j ≤ k then d j * d k else 1) =
      (if j ≤ k then d j else 1) * (if j ≤ k then d k else 1) := by
    intro j k; split_ifs <;> simp
  simp only [hsplit, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun j k => if j ≤ k then d k else 1)]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h1 : ∀ j : Fin g, (Finset.univ.filter fun k : Fin g => j ≤ k).card = g - j := by
    intro j; rw [Finset.filter_le_eq_Ici]; exact Fin.card_Ici j
  have h2 : ∀ k : Fin g, (Finset.univ.filter fun j : Fin g => j ≤ k).card = k + 1 := by
    intro k; rw [Finset.filter_ge_eq_Iic]; exact Fin.card_Iic k
  simp only [h1, h2, ← Finset.prod_mul_distrib, ← pow_add, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have := j.isLt
  omega

private lemma diagonal_map_det_eq_power (d : Fin g → ℂ) :
    (quadratic_map_matrix (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
  rw [quadratic_map_diagonal, det_diagonal, det_diagonal, prod_pair_mul_pow]

private lemma transvection_map_det_eq_one {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (quadratic_map_matrix (transvection i j c)).det = 1 := by
  set φ : ℂ → ℂ := fun c => (quadratic_map_matrix (transvection i j c)).det with hφ
  have hconj : ∀ c : ℂ, c ≠ 0 → φ c = φ 1 := by
    intro c hc
    have hcomm : transvection i j c * diagonal (Function.update 1 i c) =
        diagonal (Function.update 1 i c) * transvection i j 1 := by
      ext a b
      simp only [transvection, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.single_apply,
        Matrix.one_apply, Function.update_apply, Pi.one_apply]
      split_ifs <;> subst_vars <;> simp_all
    have hD : (quadratic_map_matrix (diagonal (Function.update 1 i c))).det ≠ 0 := by
      rw [diagonal_map_det_eq_power, det_diagonal]
      refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
      by_cases ha : a = i <;> simp [ha, hc]
    have := congrArg (fun M => (quadratic_map_matrix M).det) hcomm
    simp only [quadratic_map_det_multiplicative] at this
    exact mul_right_cancel₀ hD (this.trans (mul_comm _ _))
  have h0 : φ 0 = 1 := by simp [hφ, transvection_zero, quadratic_map_preserves_identity]
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, φ (a + b) = φ a * φ b := by
    intro a b
    simp only [hφ, ← transvection_mul_transvection_same i j hij, quadratic_map_det_multiplicative]
  have kernel_nonzero : φ 1 ≠ 0 := by
    intro h
    have := bound_add_diophantine_approximation_bounds_7 1 (-1)
    rw [add_neg_cancel, h0, h, zero_mul] at this
    exact one_ne_zero this
  have h1 : φ 1 = 1 := by
    have h2 := bound_add_diophantine_approximation_bounds_7 1 1
    rw [hconj (1 + 1) (by norm_num)] at h2
    have : φ 1 * (φ 1 - 1) = 0 := by rw [mul_sub, ← h2]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h kernel_nonzero
    · exact sub_eq_zero.1 h
  by_cases hc : c = 0
  · rw [hc]; exact h0
  · exact (hconj c hc).trans h1

private lemma transvection_list_prod_det_eq_one (L : List (TransvectionStruct (Fin g) ℂ)) :
    (quadratic_map_matrix (L.map TransvectionStruct.toMatrix).prod).det = 1 := by
  induction L with
  | nil => simp [quadratic_map_preserves_identity]
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, quadratic_map_det_multiplicative, ih, mul_one]
    exact transvection_map_det_eq_one t.hij t.c

theorem general_map_det_eq_power (Q : Matrix (Fin g) (Fin g) ℂ) : (quadratic_map_matrix Q).det = Q.det ^ (g + 1) := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec Q
  rw [quadratic_map_det_multiplicative, quadratic_map_det_multiplicative, transvection_list_prod_det_eq_one,
    transvection_list_prod_det_eq_one, Matrix.det_mul, Matrix.det_mul,
    TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
    diagonal_map_det_eq_power]
  ring

theorem card_symm_pairs : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  have h := Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2})
  rw [← h, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

end bounded_height_framework.gaussian_theta_transformations
