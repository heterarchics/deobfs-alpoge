import Proofs.archimedean_place_determinant_bound
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def reindex_matrix_by_map {R : ℕ} (L : Fin R → Fin n → K) (φ : Fin n → Fin R) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => L (φ i) j

def lift_integral_matrix_to_ring_of_integers {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    Matrix (Fin m) (Fin m) (𝓞 K) :=
  fun i j => ⟨M i j, h i j⟩

omit [NumberField K] in
theorem lift_integral_matrix_roundtrip {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    (algebraMap (𝓞 K) K).mapMatrix (lift_integral_matrix_to_ring_of_integers M h) = M := by
  ext i j
  rfl

omit [NumberField K] in
theorem is_integral_minors (s : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, IsIntegral ℤ (M i j)) (I J : Fin (n.choose s)) :
    IsIntegral ℤ (compound_matrix s M I J) :=
  det_is_integral_of_entries _ fun _ _ => h _ _

open Classical in
def minor_matrix_map {R : ℕ} (L : Fin R → Fin n → K) (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) :
    Fin (R ^ n) → Matrix (Fin (n.choose s)) (Fin (n.choose s)) (𝓞 K) :=
  fun f =>
  if (compound_matrix s (reindex_matrix_by_map L (finFunctionFinEquiv.symm f))).det ≠ 0 then
    lift_integral_matrix_to_ring_of_integers (compound_matrix s (reindex_matrix_by_map L (finFunctionFinEquiv.symm f)))
      (is_integral_minors s _ fun _ _ => hL _ _)
  else 1

theorem minor_matrix_det_nonzero {R : ℕ} (L : Fin R → Fin n → K)
    (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) (f : Fin (R ^ n)) :
    (minor_matrix_map L hL s f).det ≠ 0 := by
  unfold minor_matrix_map
  split_ifs with hd
  · intro h0
    apply hd
    have h1 := congrArg (algebraMap (𝓞 K) K) h0
    rw [RingHom.map_det, lift_integral_matrix_roundtrip, map_zero] at h1
    exact h1
  · simp

omit [NumberField K] in
theorem minor_matrix_vec_mul_eq (hCB : determinant_multiplicative_property) {R : ℕ} (L : Fin R → Fin n → K)
    (hL : ∀ r j, IsIntegral ℤ (L r j)) (s : ℕ) (φ : Fin n → Fin R)
    (hφ : (reindex_matrix_by_map L φ).det ≠ 0) (i : Fin (n.choose s)) (z : Fin (n.choose s) → K) :
    matrix_row_vector_product (minor_matrix_map L hL s) (finFunctionFinEquiv φ) i z =
      (compound_matrix s (reindex_matrix_by_map L φ) *ᵥ z) i := by
  have hd : (compound_matrix s (reindex_matrix_by_map L φ)).det ≠ 0 := transformed_matrix_det_nonzero_polynomial_system_degree_bounds hCB s _ hφ
  have hf : (compound_matrix s (reindex_matrix_by_map L (finFunctionFinEquiv.symm (finFunctionFinEquiv
      φ)))).det ≠ 0 := by
    rw [Equiv.symm_apply_apply]
    exact hd
  have h : matrix_row_vector_product (minor_matrix_map L hL s) (finFunctionFinEquiv φ) i z =
      (compound_matrix s (reindex_matrix_by_map L (finFunctionFinEquiv.symm (finFunctionFinEquiv φ))) *ᵥ z) i := by
    unfold matrix_row_vector_product minor_matrix_map
    rw [ite_eq_left hf]
    rfl
  rw [h, Equiv.symm_apply_apply]

theorem minor_matrix_height_bound {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ}
    (hL : bounded_integral_vectors L h₁) (hh₁ : 0 ≤ h₁) (s : ℕ) :
    max_house_of_matrix_entries (minor_matrix_map L (fun r j => (hL r j).1) s) ≤ s.factorial * Real.exp (s * h₁) := by
  have one_le_h : (1 : ℝ) ≤ s.factorial * Real.exp (s * h₁) := by
    have h1 : (1 : ℝ) ≤ s.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero s)
    have h2 : 1 ≤ Real.exp (s * h₁) := Real.one_le_exp (by positivity)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have h0 : (0 : ℝ) ≤ s.factorial * Real.exp (s * h₁) := by linarith
  have hz : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have ho : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  refine max_le one_le_h (Real.iSup_le (fun f => Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) h0)
      h0) h0)
  unfold minor_matrix_map
  split_ifs with hd
  · show house (compound_matrix s (reindex_matrix_by_map L (finFunctionFinEquiv.symm f)) i j) ≤ _
    calc house (compound_matrix s (reindex_matrix_by_map L (finFunctionFinEquiv.symm f)) i j)
        ≤ s.factorial * Real.exp h₁ ^ s := house_det_bound_polynomial_system_degree_bounds _ _ fun _ _ => (hL _ _).2
      _ = s.factorial * Real.exp (s * h₁) := by rw [Real.exp_nat_mul]
  · rw [Matrix.one_apply]
    split_ifs
    · simpa [ho] using one_le_h
    · simpa [hz] using h0

omit [NumberField K] in
theorem elementary_row_op_preserves_v {x g : Fin n → Fin n → K}
    (hg : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i)
    (k : ℕ) (hk : k ≤ n) : max_minors_matrix (restrict_columns g k hk) = max_minors_matrix (restrict_columns x k hk) := by
  classical
  choose t ht hgt using hg
  funext I
  unfold max_minors_matrix restrict_columns
  set U : Matrix (Fin k) (Fin k) K :=
    1 + Matrix.of fun i b => t (Fin.castLE hk b) (Fin.castLE hk i)
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [U, ht (Fin.castLE hk i) (Fin.castLE hk i) le_rfl]
    · intro i b main_hypothesis_chain_two_unconditional
      have h_applied_2 : Fin.castLE hk b ≤ Fin.castLE hk i := Fin.le_iff_val_le_val.mpr (by
        simp only [Fin.val_castLE]; exact (Fin.lt_def.mp main_hypothesis_chain_two_unconditional).le)
      have kernel_nonzero : i ≠ b := fun h => by subst h; exact lt_irrefl _ main_hypothesis_chain_two_unconditional
      simp [U, ht _ _ h_applied_2, kernel_nonzero]
  have hsum : ∀ (b : Fin k) (r : Fin n), ∑ i : Fin n, t (Fin.castLE hk b) i * x i r =
      ∑ i : Fin k, t (Fin.castLE hk b) (Fin.castLE hk i) * x (Fin.castLE hk i) r := by
    intro b r
    have hsub : ∑ i ∈ Finset.univ.image (Fin.castLE hk), t (Fin.castLE hk b) i * x i r =
        ∑ i, t (Fin.castLE hk b) i * x i r := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hik : ¬ i.val < k := fun hlt =>
        hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [ht _ _ (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castLE]; omega)), zero_mul]
    rw [← hsub, Finset.sum_image fun a _ c _ h => Fin.castLE_injective hk h]
  have H_product_rule : (Matrix.of fun a b => g (Fin.castLE hk b) (index_to_s_subset n k I a)) =
      (Matrix.of fun a b => x (Fin.castLE hk b) (index_to_s_subset n k I a)) * U := by
    ext a b
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      hgt, Pi.add_apply, Finset.sum_apply]
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [H_product_rule, Matrix.det_mul, hU, mul_one]

omit [NumberField K] in
theorem elementary_row_op_preserves_independence {x g : Fin n → Fin n → K}
    (hx : LinearIndependent K x)
    (hg : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i) :
    LinearIndependent K g := by
  classical
  choose t ht hgt using hg
  set V : Matrix (Fin n) (Fin n) K := 1 + Matrix.of fun j i => t j i
  have hV : V.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [V, ht i i le_rfl]
    · intro j i hji
      have hlt : j < i := hji
      have kernel_nonzero : j ≠ i := ne_of_lt hlt
      simp [V, ht j i (le_of_lt hlt), kernel_nonzero]
  have hX : IsUnit (Matrix.of x) := Matrix.linearIndependent_rows_iff_isUnit.mp hx
  have hG : Matrix.of g = V * Matrix.of x := by
    ext j c
    rw [Matrix.of_apply, hgt, Matrix.mul_apply]
    simp [V, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, Finset.sum_apply]
  have deriv_u_eq_one : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (by rw [hV]; exact isUnit_one)
  have : IsUnit (Matrix.of g) := by rw [hG]; exact deriv_u_eq_one.mul hX
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr this

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
