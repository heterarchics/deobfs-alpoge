import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.diag_neg_one_conjugation
open Matrix Complex ComplexConjugate

variable {g : ℕ}

def sign_of_bool (R : Type) [Ring R] (g : ℕ) : matrix_quadratic_form_bounds.real_matrix g R := diagonal (Sum.elim (fun _ => -1) (fun _ => 1))

theorem diag_neg_one_one_sq (R : Type) [Ring R] : sign_of_bool R g * sign_of_bool R g = 1 := by
  unfold sign_of_bool; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; cases i <;> simp

theorem diag_neg_one_one_symm (R : Type) [Ring R] : (sign_of_bool R g)ᵀ = sign_of_bool R g := diagonal_transpose _

theorem diag_neg_one_one_map_int (R : Type) [Ring R] : integer_matrix_cocycle R (sign_of_bool ℤ g) = sign_of_bool R g := by
  unfold integer_matrix_cocycle sign_of_bool; rw [diagonal_map (by simp)]; congr 1; funext i; cases i <;> simp

theorem diag_conj_symplectic_form (R : Type) [CommRing R] : sign_of_bool R g * J (Fin g) R * sign_of_bool R g = -J (Fin g) R := by
  unfold sign_of_bool; ext (i | i) (j | j) <;> simp [Matrix.J, diagonal_mul, mul_diagonal]

def shifted_value (w : matrix_quadratic_form_bounds.fin_g_coproduct g → ℚ) : matrix_quadratic_form_bounds.fin_g_coproduct g → ℚ := Sum.elim (fun j => -w (.inl j)) (fun j => w (.inr j))

theorem conj_exp_eq_exp_neg_conj (z : ℂ) : conj (matrix_quadratic_form_bounds.ex z) = matrix_quadratic_form_bounds.ex (-conj z) := by
  unfold matrix_quadratic_form_bounds.ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem exp_neg_eq_inv (z : ℂ) : matrix_quadratic_form_bounds.ex (-z) = (matrix_quadratic_form_bounds.ex z)⁻¹ := by
  unfold matrix_quadratic_form_bounds.ex; rw [← Complex.exp_neg]; congr 1; ring

theorem conj_exp_inv_of_real {z : ℂ} (h : conj z = z) : conj (matrix_quadratic_form_bounds.ex z) = (matrix_quadratic_form_bounds.ex z)⁻¹ := by
  rw [conj_exp_eq_exp_neg_conj, h, exp_neg_eq_inv]

theorem eval_neg_conj_flip_weight (τ : matrix_quadratic_form_bounds.valuation_ring_structure g) (w : matrix_quadratic_form_bounds.fin_g_coproduct g → ℚ) : matrix_quadratic_form_bounds.coefficient_true_branch (-(τ.map conj)) (shifted_value w) = conj (matrix_quadratic_form_bounds.coefficient_true_branch τ w) := by
  unfold matrix_quadratic_form_bounds.coefficient_true_branch
  rw [Complex.conj_tsum]
  congr 1; funext n
  dsimp only
  rw [conj_exp_eq_exp_neg_conj]
  congr 1
  simp only [shifted_value, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_add, map_div₀, map_sum, map_mul, map_neg, map_intCast, map_ratCast, map_ofNat,
    Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_sub]
  ring

theorem neg_conj_map_re (τ : matrix_quadratic_form_bounds.valuation_ring_structure g) : (-(τ.map conj)).map re = -(τ.map re) := by ext; simp
theorem alg_equiv_ker (τ : matrix_quadratic_form_bounds.valuation_ring_structure g) : (-(τ.map conj)).map im = τ.map im := by ext; simp

theorem neg_conj_preserves_set {τ : matrix_quadratic_form_bounds.valuation_ring_structure g} (h : τ ∈ matrix_quadratic_form_bounds.symm_implies g) : -(τ.map conj) ∈ matrix_quadratic_form_bounds.symm_implies g := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold Matrix.IsSymm at h1 ⊢
    rw [transpose_neg, ← transpose_map, h1]
  · rw [alg_equiv_ker]; exact h.2

theorem matrix_of_neg_conj (τ : matrix_quadratic_form_bounds.valuation_ring_structure g) : matrix_quadratic_form_bounds.cast_to_complex (-(τ.map conj)) = -(sign_of_bool ℝ g * matrix_quadratic_form_bounds.cast_to_complex τ * sign_of_bool ℝ g) := by
  unfold matrix_quadratic_form_bounds.cast_to_complex; rw [neg_conj_map_re, alg_equiv_ker]
  unfold sign_of_bool
  ext (i | i) (j | j) <;> simp [diagonal_mul, mul_diagonal]

theorem equiv_conj_mul {N : ℕ} {A B : matrix_quadratic_form_bounds.real_matrix g ℤ} (h : matrix_quadratic_form_bounds.approx_mod_integer N A B) (X Y : matrix_quadratic_form_bounds.real_matrix g ℤ) :
    matrix_quadratic_form_bounds.approx_mod_integer N (X * A * Y) (X * B * Y) := by
  intro i j
  have e : X * A * Y - X * B * Y = X * (A - B) * Y := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  simp only [mul_apply]
  apply Finset.dvd_sum; intro k _
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum; intro l _
  exact Dvd.dvd.mul_left (h l k) _

theorem equiv_neg_diag_neg_one_conjugation {N : ℕ} {A B : matrix_quadratic_form_bounds.real_matrix g ℤ} (h : matrix_quadratic_form_bounds.approx_mod_integer N A B) : matrix_quadratic_form_bounds.approx_mod_integer N (-A) (-B) := by
  intro i j
  rw [show -A - -B = -(A - B) by abel, Matrix.neg_apply]
  exact (dvd_neg).mpr (h i j)

theorem scalar_mul_commute_with_div (N : ℕ) (v : matrix_quadratic_form_bounds.fin_g_coproduct g → ℤ) :
    (fun i => (((sign_of_bool ℤ g *ᵥ v) i : ℤ) : ℚ) / (N : ℚ)) = shifted_value (fun i => ((v i : ℤ) : ℚ) / (N : ℚ)) := by
  funext i; cases i <;> simp [shifted_value, sign_of_bool, mulVec_diagonal, neg_div]

theorem conjugate_invariance_of_relation {σ σ₀ : ℂ ≃+* ℂ} (hc : ∀ z, σ₀ z = conj (σ (conj z))) {τ : matrix_quadratic_form_bounds.valuation_ring_structure g}
    {u : ℕ → matrix_quadratic_form_bounds.real_matrix g ℤ} (m : matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ₀ τ τ u) :
    matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ (-(τ.map conj)) (-(τ.map conj)) (fun N => sign_of_bool ℤ g * u N * sign_of_bool ℤ g) where
  src := neg_conj_preserves_set m.src
  tgt := neg_conj_preserves_set m.src
  zmod_cast_compatibility N N' h0 hd := equiv_conj_mul (m.zmod_cast_compatibility N N' h0 hd) _ _
  mul N hN := by
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    obtain ⟨k, hk, hk'⟩ := m.mul N hN
    refine ⟨k, ?_, ?_⟩
    · rw [hs, conj_exp_inv_of_real (by simp), map_inv₀, hk, map_inv₀, conj_exp_inv_of_real (by simp), inv_inv]
    · have e1 : (sign_of_bool ℤ g * u N * sign_of_bool ℤ g)ᵀ * J (Fin g) ℤ * (sign_of_bool ℤ g * u N * sign_of_bool ℤ g) =
          -(sign_of_bool ℤ g * ((u N)ᵀ * J (Fin g) ℤ * u N) * sign_of_bool ℤ g) := by
        rw [transpose_mul, transpose_mul, diag_neg_one_one_symm]
        have e2 : sign_of_bool ℤ g * ((u N)ᵀ * sign_of_bool ℤ g) * J (Fin g) ℤ * (sign_of_bool ℤ g * u N * sign_of_bool ℤ g) =
            sign_of_bool ℤ g * (u N)ᵀ * (sign_of_bool ℤ g * J (Fin g) ℤ * sign_of_bool ℤ g) * u N * sign_of_bool ℤ g := by
          simp only [Matrix.mul_assoc]
        rw [e2, diag_conj_symplectic_form]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have phi_preserves_sum_condition : -(sign_of_bool ℤ g * (k • J (Fin g) ℤ) * sign_of_bool ℤ g) = k • J (Fin g) ℤ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, diag_conj_symplectic_form, smul_neg, neg_neg]
      rw [e1, ← phi_preserves_sum_condition]
      exact equiv_neg_diag_neg_one_conjugation (equiv_conj_mul hk' _ _)
  val := by
    obtain ⟨κ, hκ, ratio_le_sum_cross⟩ := m.val
    refine ⟨conj κ, by simpa using hκ, fun N N' hN' hd y => ?_⟩
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    have hy : y = sign_of_bool ℤ g *ᵥ (sign_of_bool ℤ g *ᵥ y) := by rw [mulVec_mulVec, diag_neg_one_one_sq, one_mulVec]
    have hu : (sign_of_bool ℤ g * u N' * sign_of_bool ℤ g) *ᵥ y = sign_of_bool ℤ g *ᵥ (u N' *ᵥ (sign_of_bool ℤ g *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have l1 : (fun i => ((y i : ℤ) : ℚ) / (N : ℚ)) = shifted_value (fun i => (((sign_of_bool ℤ g *ᵥ y) i : ℤ) : ℚ) / (N : ℚ)) := by
      conv_lhs => rw [hy]
      exact scalar_mul_commute_with_div N _
    rw [hu, scalar_mul_commute_with_div, l1, eval_neg_conj_flip_weight, hs, Complex.conj_conj, ratio_le_sum_cross N N' hN' hd, map_mul, eval_neg_conj_flip_weight]

theorem mod_reduction_mul {κ ι μ : Type} [Fintype ι] (n : ℕ+) (a : Matrix κ ι complex_torus_lattice.modular_family_torsion) (b : Matrix ι μ complex_torus_lattice.modular_family_torsion) :
    complex_torus_lattice.decode_index n (a * b) = complex_torus_lattice.decode_index n a * complex_torus_lattice.decode_index n b := by
  ext i j; simp [complex_torus_lattice.decode_index, mul_apply]

theorem mod_reduction_int_matrix {κ ι : Type} (n : ℕ+) (a : Matrix κ ι ℤ) : complex_torus_lattice.decode_index n (integer_matrix_cocycle complex_torus_lattice.modular_family_torsion a) = integer_matrix_cocycle (ZMod n) a := by
  ext i j; simp [complex_torus_lattice.decode_index, integer_matrix_cocycle]

end complex_torus_lattice.P.diag_neg_one_conjugation

open Matrix ComplexConjugate complex_torus_lattice.P.diag_neg_one_conjugation in
theorem complex_torus_lattice.P.lattice_scaling_preserves_property_instance : complex_torus_lattice.lattice_scaling_preserves_property := by
  intro k ι _ _ L c hc hL
  obtain ⟨h, τ, E, φ, hh, hτ, hE, left_kernel_of_one_minus_eps, hj, hm⟩ := hL
  refine ⟨h, -(τ.map conj), -E, fun i => φ i * sign_of_bool ℤ h, hh, neg_conj_preserves_set hτ, by rw [transpose_neg, hE], ?_, ?_, ?_⟩
  · have e : ∀ i, (complex_torus_lattice.integer_matrix_cocycle ℚ (φ i * sign_of_bool ℤ h))ᵀ * -E * complex_torus_lattice.integer_matrix_cocycle ℚ (φ i * sign_of_bool ℤ h) =
        -(sign_of_bool ℚ h * ((complex_torus_lattice.integer_matrix_cocycle ℚ (φ i))ᵀ * E * complex_torus_lattice.integer_matrix_cocycle ℚ (φ i)) * sign_of_bool ℚ h) := by
      intro i; rw [complex_torus_lattice.int_matrix_cast_mul, diag_neg_one_one_map_int, transpose_mul, diag_neg_one_one_symm]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, left_kernel_of_one_minus_eps,
      diag_conj_symplectic_form, neg_neg]
  · intro i
    dsimp only
    rw [show (L.d_minus c).j = -L.j from rfl]
    rw [complex_torus_lattice.int_matrix_cast_mul, diag_neg_one_one_map_int, matrix_of_neg_conj, neg_neg]
    have e := hj i
    calc complex_torus_lattice.integer_matrix_cocycle ℝ (φ i) * sign_of_bool ℝ h * (sign_of_bool ℝ h * matrix_quadratic_form_bounds.cast_to_complex τ * sign_of_bool ℝ h)
        = -(complex_torus_lattice.integer_matrix_cocycle ℝ (φ i) * -matrix_quadratic_form_bounds.cast_to_complex τ) * sign_of_bool ℝ h := by
          rw [Matrix.mul_neg, neg_neg]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (complex_torus_lattice.integer_matrix_cocycle ℝ (φ i)) (sign_of_bool ℝ h) (sign_of_bool ℝ h), diag_neg_one_one_sq, Matrix.mul_one]
      _ = -L.j * (complex_torus_lattice.integer_matrix_cocycle ℝ (φ i) * sign_of_bool ℝ h) := by
          rw [e]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, ⟨u', main_conjunction_third_group_holds, hrd⟩, hu⟩ := hm (c σ)
    refine ⟨complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion (sign_of_bool ℤ h) * u * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion (sign_of_bool ℤ h), ⟨fun N => sign_of_bool ℤ h * u' N * sign_of_bool ℤ h, conjugate_invariance_of_relation (hc σ) main_conjunction_third_group_holds, ?_⟩, ?_⟩
    · intro N
      rw [mod_reduction_mul, mod_reduction_mul, mod_reduction_int_matrix, hrd N]
      dsimp only
      rw [complex_torus_lattice.int_matrix_cast_mul, complex_torus_lattice.int_matrix_cast_mul]
    · intro i
      dsimp only
      rw [show (L.d_minus c).ρ σ = L.ρ (c σ) from rfl]
      rw [complex_torus_lattice.int_matrix_cast_mul, diag_neg_one_one_map_int]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion (φ i)) (sign_of_bool complex_torus_lattice.modular_family_torsion h) (sign_of_bool complex_torus_lattice.modular_family_torsion h), diag_neg_one_one_sq, Matrix.mul_one, hu i]
