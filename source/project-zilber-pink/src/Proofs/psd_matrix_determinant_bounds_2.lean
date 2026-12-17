import Mathlib
import Proofs.holomorphic_domain_equivalence
import Proofs.posdef_matrix_diagonalization

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix

theorem posdef_has_cholesky_factor {j : ℕ} (T : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosSemidef) :
    ∃ F : Matrix (Fin j) (Fin j) ℝ, Fᵀ * F = T := by
  classical
  have hspec := hT.1.spectral_theorem
  set U : Matrix (Fin j) (Fin j) ℝ := (hT.1.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  set Dg : Matrix (Fin j) (Fin j) ℝ := diagonal (fun i => √(hT.1.eigenvalues i)) with h_valuation_bound_5
  have hst : (star U)ᵀ = U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have h_d_mul_d_inv : Dg * Dg = diagonal (RCLike.ofReal ∘ hT.1.eigenvalues) := by
    rw [h_valuation_bound_5, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hT.eigenvalues_nonneg i)]
  refine ⟨Dg * star U, ?_⟩
  conv_rhs => rw [hspec]
  rw [Unitary.conjStarAlgAut_apply, transpose_mul, hst, h_valuation_bound_5, diagonal_transpose, ← h_valuation_bound_5]
  rw [← h_d_mul_d_inv]
  simp only [Matrix.mul_assoc]
  rfl

theorem det_one_plus_possemidef_bound {j : ℕ} (W : Matrix (Fin j) (Fin j) ℝ) (hW : W.PosSemidef) :
    1 ≤ (1 + W).det ∧ ((1 + W).det ≤ 1 → W = 0) := by
  classical
  have hH : (1 + W).IsHermitian := (PosSemidef.one.add hW).isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin j) (Fin j) ℝ := (hH.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  have u_le_u_sq : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set L : Fin j → ℝ := hH.eigenvalues with hL
  have hD : star U * (1 + W) * U = diagonal (RCLike.ofReal ∘ L) := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [u_le_u_sq, Matrix.mul_one, ← Matrix.mul_assoc, u_le_u_sq, Matrix.one_mul]
  have h_bound_15 : star U * W * U = diagonal (RCLike.ofReal ∘ L) - 1 := by
    rw [← hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, u_le_u_sq]
    abel
  have quadratic_form_nonneg : (diagonal (RCLike.ofReal ∘ L) - 1 : Matrix (Fin j) (Fin j) ℝ).PosSemidef := by
    rw [← h_bound_15]
    have h1 := hW.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] at h1
  have n0_le_l : ∀ i, 1 ≤ L i := fun i => by
    have h1 := quadratic_form_nonneg.diag_nonneg (i := i)
    simp [diagonal, one_apply] at h1
    linarith
  have differentiability_of_matrix_determinant : (1 + W).det = ∏ i, L i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [hL]
  constructor
  · rw [differentiability_of_matrix_determinant]
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i, L i := by
        first
        | exact Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => n0_le_l i)
        | (gcongr with i _; exact n0_le_l i)
  · intro hle
    rw [differentiability_of_matrix_determinant] at hle
    have cubic_diophantine_bound_for_helper_fn : ∀ i, L i = 1 := by
      intro i
      have h1 : L i * ∏ k ∈ Finset.univ.erase i, L k = ∏ k, L k := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase i, L k := by
        calc (1 : ℝ) = ∏ _k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
          _ ≤ ∏ k ∈ Finset.univ.erase i, L k := by
            first
            | exact Finset.prod_le_prod₀ (fun k _ => zero_le_one) (fun k _ => n0_le_l k)
            | (gcongr with k _; exact n0_le_l k)
      have h3 := n0_le_l i
      nlinarith
    have hdiag : diagonal (RCLike.ofReal ∘ L) = (1 : Matrix (Fin j) (Fin j) ℝ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [cubic_diophantine_bound_for_helper_fn i]
    have h0 : star U * W * U = 0 := by rw [h_bound_15, hdiag, sub_self]
    calc W = U * (star U * W * U) * star U := by
          simp only [Matrix.mul_assoc]
          rw [hUU', Matrix.mul_one, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

theorem det_posdef_plus_possemidef_bound {j : ℕ} (T Z : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosDef) (one_point_weighted_sum_probabilistic_independence_bounds : Z.PosSemidef) :
    T.det ≤ (T + Z).det ∧ ((T + Z).det ≤ T.det → Z = 0) := by
  classical
  obtain ⟨F, hF⟩ := posdef_has_cholesky_factor T hT.posSemidef
  have h_t_pos_2 : 0 < T.det := hT.det_pos
  have h_det_ne_zero_9 : F.det ≠ 0 := by
    intro h
    have h1 : T.det = 0 := by rw [← hF, det_mul, det_transpose, h, mul_zero]
    linarith
  have h_im_pos_2 : IsUnit F.det := isUnit_iff_ne_zero.2 h_det_ne_zero_9
  have hW : ((F⁻¹)ᵀ * Z * F⁻¹).PosSemidef := by
    have h1 := one_point_weighted_sum_probabilistic_independence_bounds.conjTranspose_mul_mul_same F⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hZ' : Z = Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [show Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F = (Fᵀ * (F⁻¹)ᵀ) * Z * (F⁻¹ * F) by simp only [Matrix.mul_assoc]]
    rw [← transpose_mul, Matrix.nonsing_inv_mul _ h_im_pos_2, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have h_torus : T + Z = Fᵀ * (1 + (F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hF, ← hZ']
  have differentiability_of_matrix_determinant : (T + Z).det = T.det * (1 + (F⁻¹)ᵀ * Z * F⁻¹).det := by
    rw [h_torus, det_mul, det_mul, ← hF, det_mul, det_transpose]
    ring
  obtain ⟨h1, h2⟩ := det_one_plus_possemidef_bound _ hW
  constructor
  · rw [differentiability_of_matrix_determinant]
    nlinarith
  · intro hle
    rw [differentiability_of_matrix_determinant] at hle
    have h3 : (1 + (F⁻¹)ᵀ * Z * F⁻¹).det ≤ 1 := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      nlinarith
    rw [hZ', h2 h3, Matrix.mul_zero, Matrix.zero_mul]


theorem det_le_of_psd_difference {j : ℕ} {A C : Matrix (Fin j) (Fin j) ℝ} (hA : A.PosDef) (h : (C - A).PosSemidef) :
    A.det ≤ C.det := by
  have h1 := (det_posdef_plus_possemidef_bound A (C - A) hA h).1
  rwa [add_sub_cancel] at h1

theorem eigenvalue_bound_decrease {n : ℕ} {c c' : ℝ} (hc' : 0 ≤ c') (hcc : c' ≤ c) {M : sq_matrix n ℝ} {χ : Fin n → ℝ}
    (h : matrix_quadratic_form_bounds.p_adic_condition c M χ) : matrix_quadratic_form_bounds.p_adic_condition c' M χ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i j => le_trans (mul_le_mul_of_nonneg_right hcc (abs_nonneg _)) (h3 i j), fun m => ?_⟩
  have hs : 0 ≤ ∑ i, χ i * m i ^ 2 := Finset.sum_nonneg (fun i _ => mul_nonneg (h2 i).le (sq_nonneg _))
  exact le_trans (mul_le_mul_of_nonneg_right hcc hs) (h4 m)

theorem dot_diagonal_mulVec_expand {n : ℕ} (χ : Fin n → ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (diagonal χ *ᵥ x) = ∑ i, χ i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl (fun i _ => by ring)

theorem psd_from_spectral_condition {n : ℕ} {c : ℝ} {M : sq_matrix n ℝ} {χ : Fin n → ℝ} (h : matrix_quadratic_form_bounds.p_adic_condition c M χ) :
    (M - c • diagonal χ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · have hs : Mᵀ = M := h.1
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, diagonal_transpose, hs]
  · have h4 := h.2.2.2 x
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, dot_diagonal_mulVec_expand, smul_eq_mul]
    linarith

theorem submatrix_psd_bound {n : ℕ} {c : ℝ} (hc : 0 < c) {M : sq_matrix n ℝ} {χ : Fin n → ℝ} (h : matrix_quadratic_form_bounds.p_adic_condition c M χ) {j : ℕ}
    (hj : j ≤ n) :
    (((j : ℝ) / c) • diagonal (χ ∘ Fin.castLE hj) - M.submatrix (Fin.castLE hj) (Fin.castLE hj)).PosSemidef := by
  have hs : Mᵀ = M := h.1
  have hsym : ∀ a b, M a b = M b a := fun a b => by rw [← transpose_apply M b a, hs]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, diagonal_transpose]
    congr 1
    ext a b
    simp [hsym]
  · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, dot_diagonal_mulVec_expand, smul_eq_mul]
    have key : ∀ a b : Fin j, x a * (M (Fin.castLE hj a) (Fin.castLE hj b) * x b) ≤
        (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
      intro a b
      have e1 := h.2.2.1 (Fin.castLE hj a) (Fin.castLE hj b)
      have e2 := h.2.2.1 (Fin.castLE hj b) (Fin.castLE hj a)
      rw [hsym (Fin.castLE hj b)] at e2
      set m := M (Fin.castLE hj a) (Fin.castLE hj b)
      have h1 : x a * (m * x b) ≤ |m| * ((x a ^ 2 + x b ^ 2) / 2) := by
        have h2 : x a * (m * x b) ≤ |m| * |x a * x b| := by
          calc x a * (m * x b) = m * (x a * x b) := by ring
            _ ≤ |m * (x a * x b)| := le_abs_self _
            _ = |m| * |x a * x b| := abs_mul _ _
        have h3 : |x a * x b| ≤ (x a ^ 2 + x b ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|x a| - |x b|), sq_abs (x a), sq_abs (x b)]
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      have h4 : |m| * ((x a ^ 2 + x b ^ 2) / 2) ≤ (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (x a), sq_nonneg (x b), mul_le_mul_of_nonneg_right e1 (sq_nonneg (x a)),
          mul_le_mul_of_nonneg_right e2 (sq_nonneg (x b))]
      exact h1.trans h4
    have hsum : x ⬝ᵥ (M.submatrix (Fin.castLE hj) (Fin.castLE hj) *ᵥ x) ≤
        ∑ a : Fin j, ∑ b : Fin j, (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) := by
      simp only [dotProduct, mulVec, submatrix_apply, Finset.mul_sum]
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => key a b))
    have complex_sign_to_zmod2 : ∑ a : Fin j, ∑ b : Fin j, (χ (Fin.castLE hj a) * x a ^ 2 + χ (Fin.castLE hj b) * x b ^ 2) / (2 * c) =
        (j : ℝ) / c * ∑ i, (χ ∘ Fin.castLE hj) i * x i ^ 2 := by
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Function.comp]
      simp only [← Finset.mul_sum, ← Finset.sum_div]
      field_simp
      ring
    linarith

theorem strict_mono_index_bound {j n : ℕ} {s : Fin j → Fin n} (hs : StrictMono s) (k : Fin j) : (k : ℕ) ≤ s k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h1 : s ⟨m, by omega⟩ < s ⟨m + 1, hk⟩ := hs (by simp [Fin.lt_def])
    have h2 := ih (by omega)
    rw [Fin.lt_def] at h1
    simp only at h2 ⊢
    omega

theorem product_inequality_strict_mono {j n : ℕ} (hj : j ≤ n) {χ : Fin n → ℝ} (hχ : Monotone χ) (hpos : ∀ i, 0 < χ i)
    {s : Fin j → Fin n} (hs : StrictMono s) : ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) := by
  refine Finset.prod_le_prod₀ (fun k _ => (hpos _).le) (fun k _ => hχ (Fin.le_def.2 ?_))
  simpa [Fin.coe_castLE] using strict_mono_index_bound hs k

theorem strict_mono_gap_bound {j n : ℕ} {s : Fin j → Fin n} (hs : StrictMono s) :
    ∀ (d a : ℕ) (ha : a + d < j), (s ⟨a, by omega⟩ : ℕ) + d ≤ s ⟨a + d, ha⟩ := by
  intro d
  induction d with
  | zero => intro a ha; simp
  | succ d ih =>
    intro a ha
    have h1 := ih a (by omega)
    have h2 : s ⟨a + d, by omega⟩ < s ⟨a + (d + 1), ha⟩ := hs (by rw [Fin.lt_def]; simp only; omega)
    rw [Fin.lt_def] at h2
    omega

theorem product_inequality_strict_mono_scaled {j n : ℕ} (hj : j ≤ n) {χ : Fin n → ℝ} (hχ : Monotone χ) (hpos : ∀ i, 0 < χ i)
    {s : Fin j → Fin n} (hs : StrictMono s) (kernel_nonzero : s ≠ Fin.castLE hj) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → g * χ i ≤ χ i') :
    g * ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) := by
  classical
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      exact absurd (funext (fun k => k.elim0)) kernel_nonzero
    · exact h
  set last : Fin j := ⟨j - 1, by omega⟩ with h_last_11
  have hlast : j ≤ (s last : ℕ) := by
    by_contra hc
    push_neg at hc
    apply kernel_nonzero
    funext k
    apply Fin.ext
    simp only [Fin.coe_castLE]
    have h1 := strict_mono_index_bound hs k
    have h2 := strict_mono_gap_bound hs (j - 1 - k) k (by omega)
    have h3 : (⟨(k : ℕ) + (j - 1 - k), by omega⟩ : Fin j) = last := by
      apply Fin.ext; simp only [h_last_11]; omega
    have h4 : (⟨(k : ℕ), by omega⟩ : Fin j) = k := rfl
    rw [h3, h4] at h2
    omega
  have hP1 : ∏ k ∈ Finset.univ.erase last, χ (Fin.castLE hj k) ≤ ∏ k ∈ Finset.univ.erase last, χ (s k) :=
    Finset.prod_le_prod₀ (fun k _ => (hpos _).le)
      (fun k _ => hχ (Fin.le_def.2 (by simpa [Fin.coe_castLE] using strict_mono_index_bound hs k)))
  have hg1 : g * χ (Fin.castLE hj last) ≤ χ (s last) :=
    hg _ _ (by simp only [h_last_11, Fin.coe_castLE]; omega) hlast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last), ← Finset.mul_prod_erase _ (fun k => χ (s k))
    (Finset.mem_univ last), ← mul_assoc]
  exact mul_le_mul hg1 hP1 (Finset.prod_nonneg (fun k _ => (hpos _).le)) (hpos _).le

theorem injective_to_strict_mono_submatrix {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (τ : Fin j → Fin n) (hτ : Function.Injective τ)
    (hd : (B.submatrix τ id).det ≠ 0) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ Set.range s = Set.range τ ∧ (B.submatrix s id).det ≠ 0 := by
  refine ⟨τ ∘ Tuple.sort τ, ?_, ?_, ?_⟩
  · exact (Tuple.monotone_sort τ).strictMono_of_injective (hτ.comp (Tuple.sort τ).injective)
  · exact (Tuple.sort τ).surjective.range_comp τ
  · have h1 : B.submatrix (τ ∘ Tuple.sort τ) id = (B.submatrix τ id).submatrix (Tuple.sort τ) id := by
      ext a b; rfl
    rw [h1, det_permute]
    exact mul_ne_zero (Units.ne_zero _) hd

theorem injective_mulVec_implies_strict_mono_submatrix {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ)
    (hB : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set special_point_condition := B.map (Int.cast : ℤ → ℝ) with log_height_bound_10
  have hrank : special_point_condition.rank = j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker special_point_condition.mulVecLin
    have hk : LinearMap.ker special_point_condition.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 hB
    rw [hk, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  have h_deformation : Submodule.span ℝ (Set.range special_point_condition.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨b, h_lin_ind_b, h_li, lin_indep_witness⟩ := exists_linearIndependent ℝ (Set.range special_point_condition.row)
  rw [h_deformation] at h_li
  have bas := Module.Basis.mk lin_indep_witness (by rw [Subtype.range_coe, h_li])
  have hfin : b.Finite := (Set.finite_range _).subset h_lin_ind_b
  haveI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = j := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : Fin j ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ k : Fin j, ∃ i, special_point_condition i = (e k).1 := fun k => h_lin_ind_b (e k).2
  choose τ hτ using hex
  have h_coset_root : Function.Injective τ := by
    intro a a' h
    apply e.injective
    apply Subtype.ext
    rw [← hτ a, ← hτ a', h]
  have hli : LinearIndependent ℝ (special_point_condition.submatrix τ id).row := by
    have h1 : (special_point_condition.submatrix τ id).row = (fun v : b => (v : Fin j → ℝ)) ∘ e := by
      funext k
      simp only [Function.comp]
      rw [← hτ k]
      rfl
    rw [h1]
    exact lin_indep_witness.comp e e.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have h_det_ne_zero_8 : (special_point_condition.submatrix τ id).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  have differentiability_of_matrix_determinant : (B.submatrix τ id).det ≠ 0 := by
    intro h0
    apply h_det_ne_zero_8
    have h2 : ((B.submatrix τ id).det : ℝ) = (special_point_condition.submatrix τ id).det := by
      rw [log_height_bound_10]
      exact RingHom.map_det (Int.castRingHom ℝ) _
    rw [← h2, h0, Int.cast_zero]
  obtain ⟨s, hs, -, theorem_aux⟩ := injective_to_strict_mono_submatrix B τ h_coset_root differentiability_of_matrix_determinant
  exact ⟨s, hs, theorem_aux⟩

theorem product_le_transpose_diag_B_det {n j : ℕ} (χ : Fin n → ℝ) (hpos : ∀ i, 0 < χ i) (B : Matrix (Fin n) (Fin j) ℤ)
    (s : Fin j → Fin n) (hs : Function.Injective s) (differentiability_of_matrix_determinant : (B.submatrix s id).det ≠ 0) :
    ∏ k, χ (s k) ≤ ((B.map (Int.cast : ℤ → ℝ))ᵀ * diagonal χ * B.map Int.cast).det := by
  classical
  set special_point_condition := B.map (Int.cast : ℤ → ℝ) with log_height_bound_10
  set cartan_matrix_condition := special_point_condition.submatrix s id with hBs
  have det_submatrix_eq : cartan_matrix_condition.det = ((B.submatrix s id).det : ℝ) := by
    rw [hBs, log_height_bound_10]
    exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
  have h_det_nonzero_3 : cartan_matrix_condition.det ≠ 0 := by rw [det_submatrix_eq]; exact_mod_cast differentiability_of_matrix_determinant
  have hsq : (1 : ℝ) ≤ cartan_matrix_condition.det ^ 2 := by
    rw [det_submatrix_eq]
    have h1 : (1 : ℤ) ≤ |(B.submatrix s id).det| := Int.one_le_abs differentiability_of_matrix_determinant
    have h2 : (1 : ℝ) ≤ |((B.submatrix s id).det : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs ((B.submatrix s id).det : ℝ), abs_nonneg ((B.submatrix s id).det : ℝ)]
  set w : Fin n → ℝ := fun i => if i ∈ Finset.univ.image s then χ i else 0 with hw
  have h1 : special_point_conditionᵀ * diagonal w * special_point_condition = cartan_matrix_conditionᵀ * diagonal (χ ∘ s) * cartan_matrix_condition := by
    ext a b
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, transpose_apply, hBs, submatrix_apply, id, Function.comp]
    calc ∑ i, special_point_condition i a * w i * special_point_condition i b = ∑ i, (if i ∈ Finset.univ.image s then special_point_condition i a * χ i * special_point_condition i b else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : i ∈ Finset.univ.image s <;> simp only [hw, hi, if_true, if_false] <;> ring
      _ = ∑ i ∈ Finset.univ.image s, special_point_condition i a * χ i * special_point_condition i b := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ k, special_point_condition (s k) a * χ (s k) * special_point_condition (s k) b := Finset.sum_image (fun x _ y _ h => hs h)
  have hsplit : special_point_conditionᵀ * diagonal χ * special_point_condition = cartan_matrix_conditionᵀ * diagonal (χ ∘ s) * cartan_matrix_condition + special_point_conditionᵀ * diagonal (χ - w) * special_point_condition := by
    rw [← h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 3
    funext i
    simp
  have quadratic_form_nonneg : (special_point_conditionᵀ * diagonal (χ - w) * special_point_condition).PosSemidef := by
    have hd : (diagonal (χ - w)).PosSemidef := by
      refine PosSemidef.diagonal (fun i => ?_)
      simp only [Pi.sub_apply, hw, Pi.zero_apply]
      split_ifs <;> linarith [hpos i]
    have h2 := hd.conjTranspose_mul_mul_same special_point_condition
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  have hA : (cartan_matrix_conditionᵀ * diagonal (χ ∘ s) * cartan_matrix_condition).PosDef := by
    have hd : (diagonal (χ ∘ s)).PosDef := Matrix.posDef_diagonal_iff.2 (fun i => hpos _)
    have hinj : Function.Injective cartan_matrix_condition.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h_det_nonzero_3))
    have h2 := hd.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  have hmono := det_le_of_psd_difference (C := special_point_conditionᵀ * diagonal χ * special_point_condition) hA (by rw [hsplit, add_sub_cancel_left]; exact quadratic_form_nonneg)
  have h_det_ne_zero_3 : (cartan_matrix_conditionᵀ * diagonal (χ ∘ s) * cartan_matrix_condition).det = cartan_matrix_condition.det ^ 2 * ∏ k, χ (s k) := by
    rw [det_mul, det_mul, det_transpose, det_diagonal]
    simp only [Function.comp]
    ring
  have H_product_rule : 0 ≤ ∏ k, χ (s k) := Finset.prod_nonneg (fun k _ => (hpos _).le)
  calc ∏ k, χ (s k) ≤ cartan_matrix_condition.det ^ 2 * ∏ k, χ (s k) := le_mul_of_one_le_left H_product_rule hsq
    _ = _ := h_det_ne_zero_3.symm
    _ ≤ _ := hmono

theorem exists_non_identity_strict_mono_submatrix {n j : ℕ} (hj : j ≤ n) (B : Matrix (Fin n) (Fin j) ℤ)
    (hK : (B.submatrix (Fin.castLE hj) id).det ≠ 0) (r : Fin n) (hr : j ≤ (r : ℕ)) (height_bound_bilinear : B r ≠ 0) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ s ≠ Fin.castLE hj ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set K : Matrix (Fin j) (Fin j) ℝ := (B.submatrix (Fin.castLE hj) id).map (Int.cast : ℤ → ℝ) with h_k_def_2
  have h_det_nonzero_2 : K.det ≠ 0 := by
    have h1 : K.det = ((B.submatrix (Fin.castLE hj) id).det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact_mod_cast hK
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.2 h_det_nonzero_2
  set ℓ : Fin j → ℝ := fun b => (B r b : ℝ) with h_lift_sum
  set lam : Fin j → ℝ := ℓ ᵥ* K⁻¹ with h_lam_exists
  have hℓ : lam ᵥ* K = ℓ := by rw [h_lam_exists, vecMul_vecMul, nonsing_inv_mul _ hKu, vecMul_one]
  have is_homogeneous_2 : lam ≠ 0 := by
    intro h0
    apply height_bound_bilinear
    funext b
    have h1 := congrFun hℓ b
    rw [h0, zero_vecMul] at h1
    have h2 : ((B r b : ℤ) : ℝ) = 0 := h1.symm
    exact_mod_cast h2
  obtain ⟨k, hk⟩ : ∃ k, lam k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact is_homogeneous_2 (funext hc)
  set τ : Fin j → Fin n := Function.update (Fin.castLE hj) k r with tau_def_proof
  have cast_ne_r : ∀ i : Fin j, Fin.castLE hj i ≠ r := fun i h => by
    have h1 := i.2
    rw [← h, Fin.coe_castLE] at hr
    omega
  have h_coset_root : Function.Injective τ := by
    intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · rw [tau_def_proof, ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (cast_ne_r b)
    · rw [tau_def_proof, hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (cast_ne_r a)
    · rw [tau_def_proof, Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact Fin.castLE_injective hj hab
  have hsub : (B.submatrix τ id).map (Int.cast : ℤ → ℝ) = K.updateRow k ℓ := by
    ext a b
    by_cases ha : a = k
    · subst ha
      simp [tau_def_proof, h_lift_sum, updateRow_self]
    · simp [tau_def_proof, h_k_def_2, ha, updateRow_ne ha]
  have differentiability_of_matrix_determinant : (K.updateRow k ℓ).det = lam k * K.det := by
    have h1 : ℓ = ∑ i, lam i • K i := by
      funext b
      rw [← hℓ]
      simp [vecMul, dotProduct, Finset.sum_apply]
    rw [h1, det_updateRow_sum, smul_eq_mul]
  have matrix_det_ne_zero_2 : (B.submatrix τ id).det ≠ 0 := by
    have h1 : ((B.submatrix τ id).det : ℝ) = (K.updateRow k ℓ).det := by
      rw [← hsub]
      exact RingHom.map_det (Int.castRingHom ℝ) _
    intro h0
    rw [h0, Int.cast_zero, differentiability_of_matrix_determinant] at h1
    exact mul_ne_zero hk h_det_nonzero_2 h1.symm
  obtain ⟨s, hs, hrange, theorem_aux⟩ := injective_to_strict_mono_submatrix B τ h_coset_root matrix_det_ne_zero_2
  refine ⟨s, hs, fun h => ?_, theorem_aux⟩
  have h1 : r ∈ Set.range s := by
    rw [hrange]
    exact ⟨k, by simp [tau_def_proof]⟩
  obtain ⟨i, hi⟩ := h1
  rw [h] at hi
  exact cast_ne_r i hi

theorem full_rank_injective_mulVec {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : B.rank = j) :
    ∀ v : Fin j → ℤ, B *ᵥ v = 0 → v = 0 := by
  have hli : LinearIndependent ℤ B.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← rank_eq_finrank_span_cols, hB]
  intro v boolean_component_weight
  have h1 := Fintype.linearIndependent_iff.1 hli v (by
    rw [← boolean_component_weight]
    funext a
    simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm])
  exact funext h1

theorem injective_mulvec_of_kernel_trivial {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : ∀ v : Fin j → ℤ, B *ᵥ v = 0 → v = 0) :
    Function.Injective (B.map (Int.cast : ℤ → ℚ)).mulVec := by
  classical
  intro q q' h_eq_q
  have hq : (B.map (Int.cast : ℤ → ℚ)) *ᵥ (q - q') = 0 := by rw [mulVec_sub, h_eq_q, sub_self]
  set p := q - q' with hp
  set d : ℕ := ∏ i, (p i).den with hd
  have moller_character_formula : (d : ℚ) ≠ 0 := by
    rw [hd]; push_cast
    exact Finset.prod_ne_zero_iff.2 (fun i _ => by exact_mod_cast (p i).den_nz)
  set v : Fin j → ℤ := fun i => (p i).num * ∏ k ∈ Finset.univ.erase i, ((p k).den : ℤ) with boolean_component_weight
  have h_val_pos : ∀ i, (v i : ℚ) = p i * d := by
    intro i
    rw [boolean_component_weight, hd]
    push_cast
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, Rat.mul_den_eq_num]
  have h_special_eigvec : B *ᵥ v = 0 := by
    funext a
    have h1 := congrFun hq a
    have h2 : ((B *ᵥ v) a : ℚ) = (B.map (Int.cast : ℤ → ℚ) *ᵥ p) a * d := by
      simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, h_val_pos, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [h1, Pi.zero_apply, zero_mul] at h2
    exact_mod_cast h2
  have h0 := hB v h_special_eigvec
  have hp0 : p = 0 := by
    funext i
    have h1 := h_val_pos i
    rw [h0, Pi.zero_apply, Int.cast_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right moller_character_formula
  exact sub_eq_zero.1 hp0

theorem full_column_rank_submatrix_det {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ)
    (hB : Function.Injective (B.map (Int.cast : ℤ → ℚ)).mulVec) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 := by
  classical
  set special_point_condition := B.map (Int.cast : ℤ → ℚ) with log_height_bound_10
  have hrank : special_point_condition.rank = j := by
    have h1 := LinearMap.finrank_range_add_finrank_ker special_point_condition.mulVecLin
    have hk : LinearMap.ker special_point_condition.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 hB
    rw [hk, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
    exact h1
  have h_deformation : Submodule.span ℚ (Set.range special_point_condition.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨b, h_lin_ind_b, h_li, lin_indep_witness⟩ := exists_linearIndependent ℚ (Set.range special_point_condition.row)
  rw [h_deformation] at h_li
  have bas := Module.Basis.mk lin_indep_witness (by rw [Subtype.range_coe, h_li])
  have hfin : b.Finite := (Set.finite_range _).subset h_lin_ind_b
  haveI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = j := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : Fin j ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ k : Fin j, ∃ i, special_point_condition.row i = (e k).1 := fun k => h_lin_ind_b (e k).2
  choose τ hτ using hex
  have h_coset_root : Function.Injective τ := by
    intro a a' h
    apply e.injective
    apply Subtype.ext
    rw [← hτ a, ← hτ a', h]
  have hli : LinearIndependent ℚ (special_point_condition.submatrix τ id).row := by
    have h1 : (special_point_condition.submatrix τ id).row = (fun v : b => (v : Fin j → ℚ)) ∘ e := by
      funext k
      simp only [Function.comp]
      rw [← hτ k]
      rfl
    rw [h1]
    exact lin_indep_witness.comp e e.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have h_det_ne_zero_8 : (special_point_condition.submatrix τ id).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  have differentiability_of_matrix_determinant : (B.submatrix τ id).det ≠ 0 := by
    intro h0
    apply h_det_ne_zero_8
    have h2 : ((B.submatrix τ id).det : ℚ) = (special_point_condition.submatrix τ id).det := by
      rw [log_height_bound_10]
      exact RingHom.map_det (Int.castRingHom ℚ) _
    rw [← h2, h0, Int.cast_zero]
  obtain ⟨s, hs, -, theorem_aux⟩ := injective_to_strict_mono_submatrix B τ h_coset_root differentiability_of_matrix_determinant
  exact ⟨s, hs, theorem_aux⟩

theorem rank_eq_cols_implies_submatrix_det {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (hB : B.rank = j) :
    ∃ s : Fin j → Fin n, StrictMono s ∧ (B.submatrix s id).det ≠ 0 :=
  full_column_rank_submatrix_det B (injective_mulvec_of_kernel_trivial B (full_rank_injective_mulVec B hB))

theorem injective_mulvec_from_submatrix_det {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℤ) (s : Fin j → Fin n) (hs : (B.submatrix s id).det ≠ 0) :
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := by
  have hdr : ((B.map (Int.cast : ℤ → ℝ)).submatrix s id).det ≠ 0 := by
    have h1 : ((B.map (Int.cast : ℤ → ℝ)).submatrix s id).det = ((B.submatrix s id).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact_mod_cast hs
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdr))
  intro v w hvw
  apply hinj
  funext k
  have h1 := congrFun hvw (s k)
  simpa [mulVec, dotProduct] using h1

theorem min_det_inequality_posdef {n j : ℕ} {A C : sq_matrix n ℝ} {T : ℝ} (hA : A.PosDef) (h_analyticity_2 : (T • C - A).PosSemidef)
    (B : Matrix (Fin n) (Fin j) ℝ) (hB : Function.Injective B.mulVec) : h_mu_property A B ≤ T ^ j * h_mu_property C B := by
  unfold h_mu_property
  have h1 : (Bᵀ * A * B).PosDef := by
    have h0 := hA.conjTranspose_mul_mul_same hB
    rwa [conjTranspose_eq_transpose_of_trivial] at h0
  have h2 : (T • (Bᵀ * C * B) - Bᵀ * A * B).PosSemidef := by
    have h0 := h_analyticity_2.conjTranspose_mul_mul_same B
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    convert h0 using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h3 := det_le_of_psd_difference h1 h2
  rwa [det_smul, Fintype.card_fin] at h3

theorem det_lower_bound_eigenvalues {n j : ℕ} {c : ℝ} (hc : 0 < c) {M : sq_matrix n ℝ} {χ : Fin n → ℝ} (hW : matrix_quadratic_form_bounds.p_adic_condition c M χ)
    (B : Matrix (Fin n) (Fin j) ℤ) (s : Fin j → Fin n) (hs : Function.Injective s)
    (differentiability_of_matrix_determinant : (B.submatrix s id).det ≠ 0) :
    c ^ j * ∏ k, χ (s k) ≤ ((B.map (Int.cast : ℤ → ℝ))ᵀ * M * B.map Int.cast).det := by
  set special_point_condition := B.map (Int.cast : ℤ → ℝ) with log_height_bound_10
  have hinj := injective_mulvec_from_submatrix_det B s differentiability_of_matrix_determinant
  have hD : (diagonal χ).PosDef := Matrix.posDef_diagonal_iff.2 hW.2.1
  have hA : (c • (special_point_conditionᵀ * diagonal χ * special_point_condition)).PosDef := by
    have h0 := hD.conjTranspose_mul_mul_same hinj
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    exact h0.smul hc
  have hCA : (special_point_conditionᵀ * M * special_point_condition - c • (special_point_conditionᵀ * diagonal χ * special_point_condition)).PosSemidef := by
    have h0 := (psd_from_spectral_condition hW).conjTranspose_mul_mul_same special_point_condition
    rw [conjTranspose_eq_transpose_of_trivial] at h0
    convert h0 using 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h1 := det_le_of_psd_difference hA hCA
  rw [det_smul, Fintype.card_fin] at h1
  have h2 := product_le_transpose_diag_B_det χ hW.2.1 B s hs differentiability_of_matrix_determinant
  calc c ^ j * ∏ k, χ (s k) ≤ c ^ j * (special_point_conditionᵀ * diagonal χ * special_point_condition).det :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := h1

theorem cast_mul_homomorphism {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds (A * B) = matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds A * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds B := by
  unfold matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem monotone_eigenvalue_rearrangement {n : ℕ} {c : ℝ} (Q : sq_matrix n ℝ) (P : gl_int n) (χ : Fin n → ℝ)
    (h : matrix_quadratic_form_bounds.p_adic_condition c ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ) :
    ∃ (P' : gl_int n) (χ' : Fin n → ℝ), Monotone χ' ∧ matrix_quadratic_form_bounds.p_adic_condition c ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P'.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P'.1) χ' := by
  classical
  set σ := Tuple.sort χ with hσ
  set U : gl_int n := (Matrix.permMatrixHom (n := Fin n) (R := ℤ)).toHomUnits σ with hU
  refine ⟨P * U, χ ∘ σ, Tuple.monotone_sort χ, ?_⟩
  set M := (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1 with matrix_def_proof
  have h_int_to_real_eq : matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds U.1 = (σ⁻¹).permMatrix ℝ := by
    rw [hU]
    ext a b
    simp [matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds, MonoidHom.coe_toHomUnits, permMatrixHom_apply, PEquiv.toMatrix_apply]
  have hM : (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds (P * U).1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds (P * U).1 = M.submatrix σ σ := by
    rw [Units.val_mul, cast_mul_homomorphism, h_int_to_real_eq, transpose_mul, transpose_permMatrix, inv_inv]
    rw [show σ.permMatrix ℝ * (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * (matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1 * (σ⁻¹).permMatrix ℝ) =
      σ.permMatrix ℝ * M * (σ⁻¹).permMatrix ℝ by rw [matrix_def_proof]; simp only [Matrix.mul_assoc]]
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext a b
    simp [Equiv.Perm.inv_def]
  rw [hM]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.submatrix σ, fun i => h2 _, fun i k => h3 _ _, fun m => ?_⟩
  have h5 := h4 (m ∘ σ.symm)
  have e1 : ∑ i, (χ ∘ σ) i * m i ^ 2 = ∑ k, χ k * (m ∘ σ.symm) k ^ 2 := by
    rw [← Equiv.sum_comp σ (fun k => χ k * (m ∘ σ.symm) k ^ 2)]
    simp
  have e2 : m ⬝ᵥ (M.submatrix σ σ *ᵥ m) = (m ∘ σ.symm) ⬝ᵥ (M *ᵥ (m ∘ σ.symm)) := by
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp]
    rw [← Equiv.sum_comp σ (fun k => m (σ.symm k) * ∑ x, M k x * m (σ.symm x))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Equiv.sum_comp σ (fun x => M (σ a) x * m (σ.symm x))]
    simp
  rw [e1, e2]
  exact h5

theorem min_det_nonneg_posdef {n j : ℕ} {A : sq_matrix n ℝ} (hA : A.PosDef) (B : Matrix (Fin n) (Fin j) ℝ) : 0 ≤ h_mu_property A B := by
  unfold h_mu_property
  have h0 := hA.posSemidef.conjTranspose_mul_mul_same B
  rw [conjTranspose_eq_transpose_of_trivial] at h0
  exact h0.det_nonneg

theorem identity_submatrix_mul {n j : ℕ} (hj : j ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj) = A.submatrix id (Fin.castLE hj) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem unimodular_submatrix_full_rank {n j : ℕ} (P : gl_int n) (hj : j ≤ n) : (P.1.submatrix id (Fin.castLE hj)).rank = j := by
  classical
  have surj_witness_2 : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).1 P.isUnit
  rw [← identity_submatrix_mul hj, rank_mul_eq_right_of_isUnit_det _ _ surj_witness_2, rank_eq_finrank_span_cols]
  have hli : LinearIndependent ℤ ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj)).col := by
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj)).col =
        (Pi.basisFun ℤ (Fin n)) ∘ Fin.castLE hj := by
      funext i a
      simp [col, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [h1]
    exact (Pi.basisFun ℤ (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hj)
  have h2 := (linearIndependent_iff_card_eq_finrank_span.1 hli)
  rw [Fintype.card_fin] at h2
  exact h2.symm

theorem min_det_change_of_variables {n j : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin j) ℝ) :
    h_mu_property A (R * X) = (Xᵀ * (Rᵀ * A * R) * X).det := by
  unfold h_mu_property
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem min_det_bounds_and_equality {n : ℕ} {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc1 : 1 ≤ c)
    (H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c) (H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c)
    (ideal_generation_bounds : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c)
    (Q : sq_matrix n ℝ) (hQ : Q.PosDef) (P : gl_int n) (χ : Fin n → ℝ) (hmono : Monotone χ)
    (h_tendsto_4 : matrix_quadratic_form_bounds.p_adic_condition c₀ ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ) :
    ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * entropy_bound_m Q j ∧
    entropy_bound_m Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : sq_matrix n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef →
      entropy_bound_m Q' j ≤ T ^ j * entropy_bound_m Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        entropy_bound_m Q' j = h_mu_property Q' ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1).submatrix id (Fin.castLE h))) := by
  classical
  intro j hj
  set R := matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1 with hR
  set M := Rᵀ * Q * R with hM
  have hpos : ∀ i, 0 < χ i := h_tendsto_4.2.1
  have surj_witness_2 : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).1 P.isUnit
  have inv_det_is_unit : IsUnit (P⁻¹).1.det := (Matrix.isUnit_iff_isUnit_det _).1 (P⁻¹).isUnit
  have hsplit : ∀ B : Matrix (Fin n) (Fin j) ℤ, B = P.1 * ((P⁻¹).1 * B) := fun B => by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have is_unit_preserved_under_ring_map : ∀ B : Matrix (Fin n) (Fin j) ℤ,
      B.map (Int.cast : ℤ → ℝ) = R * ((P⁻¹).1 * B).map Int.cast := fun B => by
    conv_lhs => rw [hsplit B]
    exact Matrix.map_mul (f := Int.castRingHom ℝ)
  have hgd : ∀ (A : sq_matrix n ℝ) (B : Matrix (Fin n) (Fin j) ℤ), h_mu_property A (B.map Int.cast) =
      ((((P⁻¹).1 * B).map (Int.cast : ℤ → ℝ))ᵀ * (Rᵀ * A * R) * ((P⁻¹).1 * B).map Int.cast).det := by
    intro A B
    rw [is_unit_preserved_under_ring_map B]
    exact min_det_change_of_variables A R _
  have hrank : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j → ((P⁻¹).1 * B).rank = j := fun B hB => by
    rw [rank_mul_eq_right_of_isUnit_det _ _ inv_det_is_unit, hB]
  have h_b_zero_eq : (P.1.submatrix id (Fin.castLE hj)).rank = j := unimodular_submatrix_full_rank P hj
  have h_submatrix_map_eq : (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) = R.submatrix id (Fin.castLE hj) := rfl
  have kernel_distance_involution : ∀ A : sq_matrix n ℝ, h_mu_property A (R.submatrix id (Fin.castLE hj)) =
      ((Rᵀ * A * R).submatrix (Fin.castLE hj) (Fin.castLE hj)).det := by
    intro A
    unfold h_mu_property
    congr 1
  haveI kernel_nonzero : Nonempty {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j} := ⟨⟨_, h_b_zero_eq⟩⟩
  have hbdd : ∀ A : sq_matrix n ℝ, A.PosDef →
      BddBelow (Set.range fun B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j} => h_mu_property A (B.1.map Int.cast)) :=
    fun A hA => ⟨0, by rintro _ ⟨B, rfl⟩; exact min_det_nonneg_posdef hA _⟩
  have h_last_9 : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j →
      Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec := fun B hB => by
    obtain ⟨s, -, hs⟩ := rank_eq_cols_implies_submatrix_det B hB
    exact injective_mulvec_from_submatrix_det B s hs
  have h_injective_10 : Function.Injective (R.submatrix id (Fin.castLE hj)).mulVec := by
    rw [← h_submatrix_map_eq]; exact h_last_9 _ h_b_zero_eq
  have h_galois_scaling : IsUnit R.det := by
    have h1 : R.det = ((P.1.det : ℤ) : ℝ) := by
      rw [hR]
      exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [h1]
    exact surj_witness_2.map (Int.castRingHom ℝ)
  have h_pos_def_5 : M.PosDef := by
    have r_injective : Function.Injective R.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h_galois_scaling)
    have h0 := hQ.conjTranspose_mul_mul_same r_injective
    rwa [conjTranspose_eq_transpose_of_trivial] at h0
  have diag_conjugator_low_eigenvalue : ∀ B : Matrix (Fin n) (Fin j) ℤ, B.rank = j →
      c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ h_mu_property Q (B.map Int.cast) := fun B hB => by
    obtain ⟨s, hs, theorem_aux⟩ := rank_eq_cols_implies_submatrix_det _ (hrank B hB)
    rw [hgd]
    calc c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ c₀ ^ j * ∏ k, χ (s k) :=
          mul_le_mul_of_nonneg_left (product_inequality_strict_mono hj hmono hpos hs) (by positivity)
      _ ≤ _ := det_lower_bound_eigenvalues hc₀ h_tendsto_4 _ s hs.injective theorem_aux
  have bound_monotone_exponent : h_mu_property Q (R.submatrix id (Fin.castLE hj)) ≤ ((j : ℝ) / c₀) ^ j * ∏ k, χ (Fin.castLE hj k) := by
    rw [kernel_distance_involution]
    have h_submatrix_posdef : (M.submatrix (Fin.castLE hj) (Fin.castLE hj)).PosDef := h_pos_def_5.submatrix (Fin.castLE_injective hj)
    have h1 := det_le_of_psd_difference h_submatrix_posdef (submatrix_psd_bound hc₀ h_tendsto_4 hj)
    rw [det_smul, det_diagonal, Fintype.card_fin] at h1
    simpa [Function.comp] using h1
  have h_entropy_bound_15 : entropy_bound_m Q j ≤ h_mu_property Q (R.submatrix id (Fin.castLE hj)) := by
    rw [← h_submatrix_map_eq]; exact ciInf_le (hbdd Q hQ) ⟨_, h_b_zero_eq⟩
  have h_char_bound : c₀ ^ j * ∏ k, χ (Fin.castLE hj k) ≤ entropy_bound_m Q j := le_ciInf (fun B => diag_conjugator_low_eigenvalue B.1 B.2)
  have H_product_rule : 0 < ∏ k, χ (Fin.castLE hj k) := Finset.prod_pos (fun k _ => hpos _)
  have hm0 : ∀ A : sq_matrix n ℝ, j = 0 → entropy_bound_m A j = 1 := by
    intro A hj0
    subst hj0
    unfold entropy_bound_m
    simp only [h_mu_property, Matrix.det_isEmpty]
    exact ciInf_const
  have hg0 : ∀ A : sq_matrix n ℝ, j = 0 → h_mu_property A (R.submatrix id (Fin.castLE hj)) = 1 := by
    intro A hj0
    subst hj0
    simp only [h_mu_property, Matrix.det_isEmpty]
  refine ⟨?_, ?_, fun T Q' hQ' a_mem_q => ⟨?_, fun h_circuit_bound sieve_nonzero_cond => ?_⟩⟩
  · have h1 : ∏ k, χ (Fin.castLE hj k) ≤ c₀⁻¹ ^ j * entropy_bound_m Q j := by
      have h2 := mul_le_mul_of_nonneg_left h_char_bound (by positivity : (0 : ℝ) ≤ c₀⁻¹ ^ j)
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc₀.ne', one_pow, one_mul] at h2
    have h_entropy_nonneg : 0 ≤ entropy_bound_m Q j := le_trans (by positivity) h_char_bound
    exact h1.trans (mul_le_mul_of_nonneg_right (H1 j hj) h_entropy_nonneg)
  · exact h_entropy_bound_15.trans (bound_monotone_exponent.trans (mul_le_mul_of_nonneg_right (H2 j hj) H_product_rule.le))
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hm0 Q' hj0, hm0 Q hj0, hj0, pow_zero, one_mul]
    · set e : Fin n → ℝ := Pi.single (⟨0, by omega⟩ : Fin n) 1 with he
      have he0 : e ≠ 0 := by
        intro h0
        have h1 := congrFun h0 ⟨0, by omega⟩
        simp [he] at h1
      have q_bracket_bound := hQ.dotProduct_mulVec_pos he0
      have pm_identity := hQ'.dotProduct_mulVec_pos he0
      have ev_negation_identity := a_mem_q.dotProduct_mulVec_nonneg e
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at ev_negation_identity
      have hT : 0 < T := by nlinarith
      have h1 : ∀ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j},
          entropy_bound_m Q' j / T ^ j ≤ h_mu_property Q (B.1.map Int.cast) := fun B => by
        rw [div_le_iff₀ (by positivity)]
        calc entropy_bound_m Q' j ≤ h_mu_property Q' (B.1.map Int.cast) := ciInf_le (hbdd Q' hQ') B
          _ ≤ T ^ j * h_mu_property Q (B.1.map Int.cast) := min_det_inequality_posdef hQ' a_mem_q _ (h_last_9 B.1 B.2)
          _ = _ := mul_comm _ _
      have h2 := le_ciInf h1
      rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hm0 Q' hj0, hg0 Q' hj0]
    · set e : Fin n → ℝ := Pi.single (⟨0, by omega⟩ : Fin n) 1 with he
      have he0 : e ≠ 0 := by
        intro h0
        have h1 := congrFun h0 ⟨0, by omega⟩
        simp [he] at h1
      have q_bracket_bound := hQ.dotProduct_mulVec_pos he0
      have pm_identity := hQ'.dotProduct_mulVec_pos he0
      have ev_negation_identity := a_mem_q.dotProduct_mulVec_nonneg e
      have four_arg_typed_product := h_circuit_bound.dotProduct_mulVec_nonneg e
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at ev_negation_identity four_arg_typed_product
      have hT : 0 < T := by nlinarith
      have analytic_approx_3 : 1 ≤ T := by nlinarith
      apply le_antisymm
      · rw [← h_submatrix_map_eq]; exact ciInf_le (hbdd Q' hQ') ⟨_, h_b_zero_eq⟩
      · refine le_ciInf (fun B => ?_)
        set B' := (P⁻¹).1 * B.1 with hB'
        have h_approx_4 : B'.rank = j := hrank B.1 B.2
        have one_point_weighted_sum_probabilistic_independence_bounds : h_mu_property Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (((j : ℝ) / c₀) ^ j * ∏ k, χ (Fin.castLE hj k)) :=
          (min_det_inequality_posdef hQ' a_mem_q _ h_injective_10).trans (mul_le_mul_of_nonneg_left bound_monotone_exponent (by positivity))
        by_cases hA : ∃ s : Fin j → Fin n, StrictMono s ∧ s ≠ Fin.castLE hj ∧ (B'.submatrix s id).det ≠ 0
        · obtain ⟨s, hs, hsne, theorem_aux⟩ := hA
          have hg : c * T ^ (2 * n) * ∏ k, χ (Fin.castLE hj k) ≤ ∏ k, χ (s k) :=
            product_inequality_strict_mono_scaled hj hmono hpos hs hsne (by positivity) sieve_nonzero_cond
          have hX : c₀ ^ j * (c * T ^ (2 * n) * ∏ k, χ (Fin.castLE hj k)) ≤ h_mu_property Q (B.1.map Int.cast) := by
            rw [hgd]
            exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans (det_lower_bound_eigenvalues hc₀ h_tendsto_4 _ s hs.injective theorem_aux)
          have hXY : h_mu_property Q (B.1.map Int.cast) ≤ T ^ j * h_mu_property Q' (B.1.map Int.cast) :=
            min_det_inequality_posdef hQ h_circuit_bound _ (h_last_9 B.1 B.2)
          set P0 := ∏ k, χ (Fin.castLE hj k)
          have hZ' : h_mu_property Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (c₀ ^ j * c * P0) :=
            one_point_weighted_sum_probabilistic_independence_bounds.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ideal_generation_bounds j hj) H_product_rule.le) (by positivity))
          have matrix_right_inverse : T ^ j * h_mu_property Q' (R.submatrix id (Fin.castLE hj)) ≤ T ^ j * (T ^ j * (c₀ ^ j * c * P0)) :=
            mul_le_mul_of_nonneg_left hZ' (by positivity)
          have matrix_left_inverse : T ^ j * (T ^ j * (c₀ ^ j * c * P0)) ≤ T ^ (2 * n) * (c₀ ^ j * c * P0) := by
            rw [← mul_assoc, ← pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ analytic_approx_3 (by omega)) (by positivity)
          have unit_shift_lemma : T ^ (2 * n) * (c₀ ^ j * c * P0) ≤ T ^ j * h_mu_property Q' (B.1.map Int.cast) := by
            calc T ^ (2 * n) * (c₀ ^ j * c * P0) = c₀ ^ j * (c * T ^ (2 * n) * P0) := by ring
              _ ≤ _ := hX
              _ ≤ _ := hXY
          exact le_of_mul_le_mul_left (matrix_right_inverse.trans (matrix_left_inverse.trans unit_shift_lemma)) (by positivity)
        · push_neg at hA
          obtain ⟨s, hs, theorem_aux⟩ := rank_eq_cols_implies_submatrix_det B' h_approx_4
          have det_equals : s = Fin.castLE hj := by
            by_contra hc
            exact theorem_aux (hA s hs hc)
          rw [det_equals] at theorem_aux
          have hL : ∀ r : Fin n, j ≤ (r : ℕ) → B' r = 0 := by
            intro r hr
            by_contra height_bound_bilinear
            obtain ⟨s', hs', h_submatrix_prop, h_discriminant_ne_zero⟩ := exists_non_identity_strict_mono_submatrix hj B' theorem_aux r hr height_bound_bilinear
            exact h_discriminant_ne_zero (hA s' hs' h_submatrix_prop)
          set K := B'.submatrix (Fin.castLE hj) id with hK
          have h_left_kernel_8 : B' = (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id (Fin.castLE hj) * K := by
            ext i b
            by_cases hi : (i : ℕ) < j
            · have hi' : i = Fin.castLE hj ⟨i, hi⟩ := Fin.ext (by simp)
              rw [Matrix.mul_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin j)]
              · have norm_inv_two_i_complex_le_one : Fin.castLE hj ⟨i, hi⟩ = i := hi'.symm
                simp only [hK, submatrix_apply]
                rw [norm_inv_two_i_complex_le_one, id, Matrix.one_apply_eq, one_mul]
                rfl
              · intro b' _ hb'
                have : i ≠ Fin.castLE hj b' := by
                  intro h
                  apply hb'
                  apply Fin.ext
                  have h5 : (i : ℕ) = (b' : ℕ) := by rw [h, Fin.val_castLE]
                  simp only [Fin.val_mk]
                  omega
                simp [Matrix.one_apply, this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have h0 := congrFun (hL i (not_lt.1 hi)) b
              rw [h0, Matrix.mul_apply]
              symm
              refine Finset.sum_eq_zero (fun b' _ => ?_)
              have : i ≠ Fin.castLE hj b' := by
                intro h
                have := congrArg Fin.val h
                simp at this
                omega
              simp [Matrix.one_apply, this]
          have h_bound_exponent_eq : B.1 = P.1.submatrix id (Fin.castLE hj) * K := by
            rw [hsplit B.1, ← hB', h_left_kernel_8, ← Matrix.mul_assoc, identity_submatrix_mul]
          have hKr : ((K.det : ℤ) : ℝ) ^ 2 ≥ 1 := by
            have h1 : (1 : ℤ) ≤ |K.det| := Int.one_le_abs theorem_aux
            have h2 : (1 : ℝ) ≤ |((K.det : ℤ) : ℝ)| := by exact_mod_cast h1
            nlinarith [sq_abs ((K.det : ℤ) : ℝ), abs_nonneg ((K.det : ℤ) : ℝ)]
          have h_kernel_dist : h_mu_property Q' (B.1.map Int.cast) =
              ((K.det : ℤ) : ℝ) ^ 2 * h_mu_property Q' (R.submatrix id (Fin.castLE hj)) := by
            rw [h_bound_exponent_eq, ← h_submatrix_map_eq]
            unfold h_mu_property
            rw [show ((P.1.submatrix id (Fin.castLE hj) * K).map (Int.cast : ℤ → ℝ)) =
              (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) * K.map (Int.cast : ℤ → ℝ) from
                Matrix.map_mul (f := Int.castRingHom ℝ)]
            rw [transpose_mul]
            rw [show (K.map (Int.cast : ℤ → ℝ))ᵀ * ((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ))ᵀ * Q' *
                ((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ) * K.map (Int.cast : ℤ → ℝ)) =
              (K.map (Int.cast : ℤ → ℝ))ᵀ * (((P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ))ᵀ * Q' *
                (P.1.submatrix id (Fin.castLE hj)).map (Int.cast : ℤ → ℝ)) * K.map (Int.cast : ℤ → ℝ) by
                simp only [Matrix.mul_assoc]]
            rw [det_mul, det_mul, det_transpose]
            have h3 : (K.map (Int.cast : ℤ → ℝ)).det = ((K.det : ℤ) : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) _).symm
            rw [h3]
            ring
          rw [h_kernel_dist]
          have h4 := min_det_nonneg_posdef hQ' (R.submatrix id (Fin.castLE hj))
          nlinarith

theorem weak_rep_implies_main_conjecture (hw : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), matrix_quadratic_form_bounds.p_adic_condition c ((matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * matrix_quadratic_form_bounds.int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ) : matrix_structured_properties := by
  intro n
  obtain ⟨c₀, hc₀, hW⟩ := hw n
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have c0_inv_pos : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have imaginary_part_inequality : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have main_implication_one_holds_number_theoretic_transfer : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have analytic_equiv_property_implication : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (main_implication_one_holds_number_theoretic_transfer j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have h_tj_pow_mem : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ imaginary_part_inequality hk
  have hc1 : 1 ≤ c := one_le_pow₀ imaginary_part_inequality
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ c0_inv_pos.le hac j).trans (h_tj_pow_mem j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (main_implication_one_holds_number_theoretic_transfer j hj) j).trans (h_tj_pow_mem j (by omega))
  have ideal_generation_bounds : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (analytic_equiv_property_implication j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := h_tj_pow_mem _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using h_tj_pow_mem 1 (by omega))
  refine ⟨c, hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, chi_zero_eq_y, h_w_nonneg⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, h_tendsto_4⟩ := monotone_eigenvalue_rearrangement Q P0 chi_zero_eq_y h_w_nonneg
  exact ⟨P, χ, hmono, eigenvalue_bound_decrease (inv_nonneg.2 (by linarith)) hci h_tendsto_4,
    min_det_bounds_and_equality hc₀ hc1 H1 H2 ideal_generation_bounds Q hQ P χ hmono h_tendsto_4⟩

theorem hypotheses_imply_main_conjecture_matrix_determinant_diophantine_approximation : matrix_quadratic_form_bounds.self_referential_property → matrix_quadratic_form_bounds.symplectic_action_axiom → matrix_structured_properties := fun red choice_q_H_pi_bound => weak_rep_implies_main_conjecture (fun n => almost_complex_lattice_automorphic.R.level3_element_fixes_z red choice_q_H_pi_bound n)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
