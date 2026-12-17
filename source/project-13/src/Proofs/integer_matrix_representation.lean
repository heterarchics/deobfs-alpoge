import Proofs.lattice_galois_extension

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system
open scoped Kronecker

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n]
  (ω : Basis n ℤ (𝓞 𝔽))
  (ι : Type) [DecidableEq ι]

def integer_matrix_rep_of_integral_element (a : 𝓞 𝔽) : Matrix (ι × n) (ι × n) ℤ := left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))

private theorem left_mul_matrix_identity {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (b : Basis n R S) (x : S) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (x • (1 : Matrix ι ι S)) = (1 : Matrix ι ι R) ⊗ₖ Algebra.leftMulMatrix b x := by
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, Matrix.kroneckerMap_apply]
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

variable {ι}

omit [DecidableEq n] in
private theorem repr_agrees_on_integral_element {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (x : 𝓞 𝔽) (k : n) :
    b.repr (x : 𝔽) k = ω.repr x k := by
  have hx : (x : 𝔽) = ∑ j, ((ω.repr x j : ℤ) : ℚ) • b j := by
    have h := congrArg (algebraMap (𝓞 𝔽) 𝔽) (ω.sum_repr x)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hb, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [hx, b.repr_sum_self]

private theorem left_mul_matrix_change_of_basis {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matrix_map_int_to_ring ℚ (Algebra.leftMulMatrix ω a) = Algebra.leftMulMatrix b (a : 𝔽) := by
  ext k i
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← repr_agrees_on_integral_element ω hb (a * ω i)]
  rfl

variable [Fintype ι]

theorem ring_hom_preserves_mul_algebraic_number_theory_minkowski (a b : 𝓞 𝔽) : integer_matrix_rep_of_integral_element ω ι (a * b) =
    integer_matrix_rep_of_integral_element ω ι a * integer_matrix_rep_of_integral_element ω ι b := by
  simp only [integer_matrix_rep_of_integral_element, left_mul_matrix_identity, map_mul]
  rw [← Matrix.mul_kronecker_mul, one_mul]

theorem ring_hom_integers (q : ℤ) : integer_matrix_rep_of_integral_element ω ι (q : 𝓞 𝔽) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  have hq : (q : 𝓞 𝔽) = q • (1 : 𝓞 𝔽) := by simp
  rw [integer_matrix_rep_of_integral_element, left_mul_matrix_identity, hq, map_zsmul, map_one, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]

theorem integer_matrix_change_of_basis_compat (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matrix_map_int_to_ring ℚ (integer_matrix_rep_of_integral_element ω ι a) = left_mul_matrix_block_algebraic_number_theory_minkowski_3 b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) := by
  rw [integer_matrix_rep_of_integral_element, left_mul_matrix_identity, left_mul_matrix_identity, ← left_mul_matrix_change_of_basis ω hb]
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [matrix_map_int_to_ring, Matrix.kroneckerMap_apply]
  · simp [matrix_map_int_to_ring, Matrix.kroneckerMap_apply, h]

theorem nonzero_element_injective_mulVec {a : 𝓞 𝔽} (ha : a ≠ 0) :
    Function.Injective (integer_matrix_rep_of_integral_element ω ι a).mulVec := by
  set L := Algebra.leftMulMatrix ω a
  have hL : ∀ u : n → ℤ, L.mulVec u = ω.equivFun (a * ω.equivFun.symm u) := by
    intro u
    conv_lhs => rw [← ω.equivFun.apply_symm_apply u]
    simp only [Basis.equivFun_apply]
    exact Algebra.leftMulMatrix_mulVec_repr ω a _
  have height_bound_bilinear : ∀ (v : ι × n → ℤ) (k : ι) (k' : n),
      (integer_matrix_rep_of_integral_element ω ι a).mulVec v (k, k') = L.mulVec (fun i' => v (k, i')) k' := by
    intro v k k'
    simp [integer_matrix_rep_of_integral_element, left_mul_matrix_identity, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]
  intro v w hvw
  funext ⟨k, k'⟩
  have hk : L.mulVec (fun i' => v (k, i')) = L.mulVec (fun i' => w (k, i')) := by
    funext k''
    rw [← height_bound_bilinear, ← height_bound_bilinear, hvw]
  rw [hL, hL] at hk
  have := ω.equivFun.symm.injective (mul_left_cancel₀ ha (ω.equivFun.injective hk))
  exact congrFun this k'

private theorem matrix_entry_bound_implies_norm_bound {κ μ : Type} [Fintype κ] [Fintype μ] {t : Matrix κ μ ℤ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ k i, |(t k i : ℝ)| ≤ B) : (matrix_max_abs_entry t : ℝ) ≤ B := by
  have hle : matrix_max_abs_entry t ≤ ⌊B⌋₊ :=
    Finset.sup_le fun p _ => Nat.le_floor (by rw [Nat.cast_natAbs]; exact_mod_cast h p.1 p.2)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB)

omit [DecidableEq n] in
private theorem coordinate_bound_by_house_algebraic_number_theory_minkowski_3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 𝔽) (k : n), |(ω.repr x k : ℝ)| ≤
    C * house (x : 𝔽) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α : 𝓞 𝔽) (i : 𝔽 →+* ℂ),
      ‖((((integralBasis 𝔽).reindex (equivReindex 𝔽).symm).repr α i : ℚ) : ℂ)‖ ≤
        c * house (algebraMap (𝓞 𝔽) 𝔽 α) := ⟨_, house.basis_repr_norm_le_const_mul_house 𝔽⟩
  set existence_of_bounded_extension := RingOfIntegers.basis 𝔽
  set c' := max c 0
  have h_subalgebra_le : ∀ (x : 𝓞 𝔽) j, |(existence_of_bounded_extension.repr x j : ℝ)| ≤ c' * house (x : 𝔽) := by
    intro x j
    have h := hc x ((equivReindex 𝔽).symm j)
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        integralBasis_repr_apply] at h
    have h' : |(existence_of_bounded_extension.repr x j : ℝ)| ≤ c * house (x : 𝔽) := by
      simpa [Complex.norm_intCast] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  set D : ℝ := ∑ j, ∑ k, |(ω.repr (existence_of_bounded_extension j) k : ℝ)|
  have hD : 0 ≤ D := by positivity
  refine ⟨c' * D, mul_nonneg (le_max_right _ _) hD, fun x k => ?_⟩
  have hsum : (ω.repr x k : ℝ) = ∑ j, (existence_of_bounded_extension.repr x j : ℝ) * ω.repr (existence_of_bounded_extension j) k := by
    have h := congrArg (fun y => ω.repr y k) (existence_of_bounded_extension.sum_repr x)
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at h
    rw [← h]
    push_cast
    rfl
  have hh : 0 ≤ c' * house (x : 𝔽) := mul_nonneg (le_max_right _ _) (house_nonneg _)
  rw [hsum]
  calc |∑ j, (existence_of_bounded_extension.repr x j : ℝ) * ω.repr (existence_of_bounded_extension j) k|
      ≤ ∑ j, |(existence_of_bounded_extension.repr x j : ℝ) * ω.repr (existence_of_bounded_extension j) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c' * house (x : 𝔽) * |(ω.repr (existence_of_bounded_extension j) k : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (h_subalgebra_le x j) (abs_nonneg _)
    _ = c' * house (x : 𝔽) * ∑ j, |(ω.repr (existence_of_bounded_extension j) k : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ c' * house (x : 𝔽) * D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh
        exact Finset.single_le_sum (f := fun k => |(ω.repr (existence_of_bounded_extension j) k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = c' * D * house (x : 𝔽) := by ring

theorem log_norm_bounded_by_height :
    ∃ C : ℝ, ∀ a : 𝓞 𝔽, a ≠ 0 → Real.log (matrix_max_abs_entry (integer_matrix_rep_of_integral_element ω ι a)) ≤ log_house a + C := by
  obtain ⟨C₁, hC₁, hrep⟩ := coordinate_bound_by_house_algebraic_number_theory_minkowski_3 ω
  set W : ℝ := ∑ j, house ((ω j : 𝓞 𝔽) : 𝔽)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => house_nonneg _
  set K : ℝ := C₁ * W + 1 with h_k_def_2
  have hK : 1 ≤ K := by have := mul_nonneg hC₁ hW; linarith
  refine ⟨Real.log K, fun a _ => ?_⟩
  have hentry : ∀ p q, |(integer_matrix_rep_of_integral_element ω ι a p q : ℝ)| ≤ K * house (a : 𝔽) := by
    rintro ⟨k, k'⟩ ⟨i, i'⟩
    have hw : house ((ω i' : 𝓞 𝔽) : 𝔽) ≤ W :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 𝔽) : 𝔽)) (fun _ _ => house_nonneg _)
        (Finset.mem_univ i')
    have H_product_rule : house (((a * ω i' : 𝓞 𝔽)) : 𝔽) ≤ house (a : 𝔽) * W := by
      have := house_mul_le (a : 𝔽) ((ω i' : 𝓞 𝔽) : 𝔽)
      push_cast
      exact this.trans (mul_le_mul_of_nonneg_left hw (house_nonneg _))
    have h_factor_nonzero := house_nonneg (a : 𝔽)
    by_cases h : k = i
    · subst h
      have e : integer_matrix_rep_of_integral_element ω ι a (k, k') (k, i') = ω.repr (a * ω i') k' := by
        simp [integer_matrix_rep_of_integral_element, left_mul_matrix_identity, Matrix.kroneckerMap_apply,
            Algebra.leftMulMatrix_eq_repr_mul]
      rw [e]
      calc |(ω.repr (a * ω i') k' : ℝ)| ≤ C₁ * house (((a * ω i' : 𝓞 𝔽)) : 𝔽) := hrep _ _
        _ ≤ C₁ * (house (a : 𝔽) * W) := mul_le_mul_of_nonneg_left H_product_rule hC₁
        _ = (C₁ * W) * house (a : 𝔽) := by ring
        _ ≤ K * house (a : 𝔽) := mul_le_mul_of_nonneg_right (by rw [h_k_def_2]; linarith) h_factor_nonzero
    · have e : integer_matrix_rep_of_integral_element ω ι a (k, k') (i, i') = 0 := by
        simp [integer_matrix_rep_of_integral_element, left_mul_matrix_identity, Matrix.kroneckerMap_apply, h]
      rw [e]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) h_factor_nonzero
  have hsup := matrix_entry_bound_implies_norm_bound (mul_nonneg (by linarith) (house_nonneg (a : 𝔽))) hentry
  have hlh : 0 ≤ log_house a := Real.log_nonneg (le_max_left _ _)
  have log_k_nonneg : 0 ≤ Real.log K := Real.log_nonneg hK
  rcases (Nat.cast_nonneg (α := ℝ) (matrix_max_abs_entry (integer_matrix_rep_of_integral_element ω ι a))).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    linarith
  · have h_factor_nonzero : 0 < house (a : 𝔽) := by
      by_contra hle
      push Not at hle
      have : K * house (a : 𝔽) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    calc Real.log (matrix_max_abs_entry (integer_matrix_rep_of_integral_element ω ι a)) ≤ Real.log (K * house (a : 𝔽)) :=
          Real.log_le_log hpos hsup
      _ = Real.log K + Real.log (house (a : 𝔽)) := Real.log_mul (by linarith) h_factor_nonzero.ne'
      _ ≤ Real.log K + log_house a := by
          gcongr
          exact Real.log_le_log h_factor_nonzero (le_max_right _ _)
      _ = log_house a + Real.log K := add_comm _ _

theorem fromRows_log_bound {κ μ : Type} [Fintype κ] [Fintype μ] (g : Matrix κ μ ℤ) :
    row_support_log_sum g ≤ Fintype.card κ * Real.log (1 + Fintype.card μ) := by
  classical
  unfold row_support_log_sum
  calc ∑ k, Real.log (1 + ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ))
      ≤ ∑ _k : κ, Real.log (1 + Fintype.card μ) := by
        refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
        have := Finset.card_filter_le (Finset.univ : Finset μ) fun i => g k i ≠ 0
        rw [Finset.card_univ] at this
        gcongr
    _ = Fintype.card κ * Real.log (1 + Fintype.card μ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end bounded_height_framework.algebraic_number_theory_minkowski
