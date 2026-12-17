import Proofs.antisym_normal_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.T_structure
open Matrix
open scoped Kronecker
section
variable {a b c d : Type}
def is_integer_matrix_integer_matrix_properties (A : Matrix a b ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
def int_matrix_to_rat_integer_matrix_properties (A : Matrix a b ℤ) : Matrix a b ℚ := A.map (Int.cast : ℤ → ℚ)
theorem int_matrix_to_rat_is_integer (A : Matrix a b ℤ) : is_integer_matrix_integer_matrix_properties (int_matrix_to_rat_integer_matrix_properties A) := fun i j => ⟨A i j, rfl⟩
theorem is_integer_matrix_integer_matrix_properties.ex {A : Matrix a b ℚ} (h : is_integer_matrix_integer_matrix_properties A) : ∃ B, int_matrix_to_rat_integer_matrix_properties B = A := by
  choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩
theorem is_integer_matrix_integer_matrix_properties.add {A B : Matrix a b ℚ} (h : is_integer_matrix_integer_matrix_properties A) (h' : is_integer_matrix_integer_matrix_properties B) : is_integer_matrix_integer_matrix_properties (A + B) := fun i j => add_mem (h i j) (h' i j)
theorem is_integer_matrix_integer_matrix_properties.sub_2 {A B : Matrix a b ℚ} (h : is_integer_matrix_integer_matrix_properties A) (h' : is_integer_matrix_integer_matrix_properties B) : is_integer_matrix_integer_matrix_properties (A - B) := fun i j => sub_mem (h i j) (h' i j)
theorem is_integer_matrix_integer_matrix_properties.int_neg_primrec {A : Matrix a b ℚ} (h : is_integer_matrix_integer_matrix_properties A) : is_integer_matrix_integer_matrix_properties (-A) := fun i j => neg_mem (h i j)
theorem is_integer_matrix_integer_matrix_properties.sqrt_eight_lambda_eta {A : Matrix a b ℚ} (h : is_integer_matrix_integer_matrix_properties A) : is_integer_matrix_integer_matrix_properties Aᵀ := fun i j => h j i
theorem is_integer_matrix_integer_matrix_properties.sum_is_type_fn {A : Matrix a b ℚ} (h : is_integer_matrix_integer_matrix_properties A) (e : c → a) (f : d → b) : is_integer_matrix_integer_matrix_properties (A.submatrix e f) := fun _ _ => h _ _
theorem is_integer_matrix_integer_matrix_properties.smul {A : Matrix a b ℚ} (h : is_integer_matrix_integer_matrix_properties A) (n : ℕ) : is_integer_matrix_integer_matrix_properties ((n : ℚ) • A) := fun i j => mul_mem (natCast_mem _ n) (h i j)
theorem is_integer_matrix_integer_matrix_properties.mul [Fintype b] {A : Matrix a b ℚ} {B : Matrix b c ℚ} (h : is_integer_matrix_integer_matrix_properties A) (h' : is_integer_matrix_integer_matrix_properties B) : is_integer_matrix_integer_matrix_properties (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem is_integer_matrix_integer_matrix_properties.kronecker_2 {A : Matrix a b ℚ} {B : Matrix c d ℚ} (h : is_integer_matrix_integer_matrix_properties A) (h' : is_integer_matrix_integer_matrix_properties B) : is_integer_matrix_integer_matrix_properties (A ⊗ₖ B) :=
  fun _ _ => mul_mem (h _ _) (h' _ _)
theorem zero_3 : is_integer_matrix_integer_matrix_properties (0 : Matrix a b ℚ) := fun _ _ => zero_mem _
theorem one_3 [DecidableEq a] : is_integer_matrix_integer_matrix_properties (1 : Matrix a a ℚ) := fun i j => by
  rw [one_apply]; split_ifs
  exacts [one_mem _, zero_mem _]
theorem fromBlocks_2 {A : Matrix a b ℚ} {B : Matrix a d ℚ} {C : Matrix c b ℚ} {D : Matrix c d ℚ} (h1 : is_integer_matrix_integer_matrix_properties A) (h2 : is_integer_matrix_integer_matrix_properties B)
    (h3 : is_integer_matrix_integer_matrix_properties C) (h4 : is_integer_matrix_integer_matrix_properties D) : is_integer_matrix_integer_matrix_properties (fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]
theorem exists_n_smul_is_integer_matrix [Fintype a] [Fintype b] (A : Matrix a b ℚ) : ∃ n : ℕ, 0 < n ∧ is_integer_matrix_integer_matrix_properties ((n : ℚ) • A) := by
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, ?_⟩
  have h : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.den_ne_zero
  rw [← (inv_smul_eq_iff₀ h).1 A.inv_denom_smul_num]; exact int_matrix_to_rat_is_integer _
theorem rank_mul [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : int_matrix_to_rat_integer_matrix_properties (A * B) = int_matrix_to_rat_integer_matrix_properties A * int_matrix_to_rat_integer_matrix_properties B := by
  ext i j; simp [int_matrix_to_rat_integer_matrix_properties, mul_apply]
theorem rank_one_integer_matrix_properties [DecidableEq a] : int_matrix_to_rat_integer_matrix_properties (1 : Matrix a a ℤ) = 1 := by ext i j; simp [int_matrix_to_rat_integer_matrix_properties, one_apply]
theorem rank_add (A B : Matrix a b ℤ) : int_matrix_to_rat_integer_matrix_properties (A + B) = int_matrix_to_rat_integer_matrix_properties A + int_matrix_to_rat_integer_matrix_properties B := by ext i j; simp [int_matrix_to_rat_integer_matrix_properties]
theorem rank_neg (A : Matrix a b ℤ) : int_matrix_to_rat_integer_matrix_properties (-A) = -int_matrix_to_rat_integer_matrix_properties A := by ext i j; simp [int_matrix_to_rat_integer_matrix_properties]
theorem rank_smul_nat (n : ℕ) (A : Matrix a b ℤ) : int_matrix_to_rat_integer_matrix_properties (n • A) = (n : ℚ) • int_matrix_to_rat_integer_matrix_properties A := by
  ext i j; rw [int_matrix_to_rat_integer_matrix_properties, int_matrix_to_rat_integer_matrix_properties, map_apply, Matrix.smul_apply, Matrix.smul_apply]; simp
theorem rank_injective_integer_matrix_properties {A B : Matrix a b ℤ} (h : int_matrix_to_rat_integer_matrix_properties A = int_matrix_to_rat_integer_matrix_properties B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℚ) = B i j)
theorem rank_ones_matrix [DecidableEq a] : int_matrix_to_rat_integer_matrix_properties (J a ℤ) = J a ℚ := by ext (i | i) (j | j) <;> simp [J, int_matrix_to_rat_integer_matrix_properties, one_apply]
theorem khatri_rao_transpose {R : Type} [Mul R] (A : Matrix a b R) (B : Matrix c d R) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
end
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem alternating_matrix_diagonalization (E E' : Matrix ι ι ℚ) (z : is_integer_matrix_integer_matrix_properties E) (z' : is_integer_matrix_integer_matrix_properties E') (h : Eᵀ = -E) (hi : E' * E = 1) :
    ∃ (G : ℕ) (P : Matrix ι (Fin G ⊕ Fin G) ℚ) (P' : Matrix (Fin G ⊕ Fin G) ι ℚ), is_integer_matrix_integer_matrix_properties P ∧ is_integer_matrix_integer_matrix_properties P' ∧
      P * P' = 1 ∧ P' * P = 1 ∧ Pᵀ * E * P = J (Fin G) ℚ := by
  obtain ⟨E, rfl⟩ := z.ex
  obtain ⟨E', rfl⟩ := z'.ex
  obtain ⟨G, P, P', a, b, c⟩ := antisym_matrix_congruent_to_normal_form E E' (rank_injective_integer_matrix_properties (by rw [rank_neg, ← h]; rfl)) (rank_injective_integer_matrix_properties (by rw [rank_mul, hi, rank_one_integer_matrix_properties]))
  exact ⟨G, int_matrix_to_rat_integer_matrix_properties P, int_matrix_to_rat_integer_matrix_properties P', int_matrix_to_rat_is_integer _, int_matrix_to_rat_is_integer _, by rw [← rank_mul, a, rank_one_integer_matrix_properties], by rw [← rank_mul, b, rank_one_integer_matrix_properties],
    by rw [← rank_ones_matrix, ← c, rank_mul, rank_mul]; rfl⟩

theorem step_5a17_reduction (n : ℕ) : ∃ I : Matrix (Fin 4) (Fin 4) ℚ, is_integer_matrix_integer_matrix_properties I ∧ Iᵀ * I = (n : ℚ) • 1 ∧ I * Iᵀ = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares n
  refine ⟨int_matrix_to_rat_integer_matrix_properties !![(a : ℤ), -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a], int_matrix_to_rat_is_integer _, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [int_matrix_to_rat_integer_matrix_properties, mul_apply, Fin.sum_univ_four] <;> ring

abbrev eight_dim_index := Fin 4 ⊕ Fin 4
theorem quadratic_distance_inequality_spec (s : ℕ) : ∃ p₁ p₂ q₁ q₂ : Matrix eight_dim_index eight_dim_index ℚ, (is_integer_matrix_integer_matrix_properties p₁ ∧ is_integer_matrix_integer_matrix_properties p₂ ∧ is_integer_matrix_integer_matrix_properties q₁ ∧ is_integer_matrix_integer_matrix_properties q₂) ∧ q₁ * p₁ = q₁ ∧ q₁ * p₂ = 0 ∧
    q₂ * p₁ = 0 ∧ q₂ * p₂ = p₂ ∧ q₁ + p₂ = 1 ∧ p₁ᵀ * p₁ = ((s + 1 : ℕ) : ℚ) • q₁ ∧ q₂ * q₂ᵀ = ((s + 1 : ℕ) : ℚ) • p₂ ∧
    q₁ (.inr 0) (.inr 0) = 0 ∧ p₂ (.inr 0) (.inr 0) = 1 := by
  obtain ⟨I, z, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := step_5a17_reduction s
  refine ⟨fromBlocks 1 0 I 0, fromBlocks 0 0 0 1, fromBlocks 1 0 0 0, fromBlocks 0 0 (-I) 1,
    ⟨fromBlocks_2 one_3 zero_3 z zero_3, fromBlocks_2 zero_3 zero_3 zero_3 one_3, fromBlocks_2 one_3 zero_3 zero_3 zero_3,
      fromBlocks_2 zero_3 zero_3 z.int_neg_primrec one_3⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_add]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, choice_I2_lower_bound]; simp [add_smul, add_comm]
  · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_neg, neg_mul_neg, choice_alpha_exponential_bound]; simp [add_smul]

theorem main_theorem_duality (S S' : Matrix ι ι ℚ) (z : is_integer_matrix_integer_matrix_properties S) (h : Sᵀ = -S) (hi : S' * S = 1) :
    ∃ (G : ℕ) (Q : Matrix (ι × eight_dim_index) (Fin G ⊕ Fin G) ℚ) (Q' : Matrix (Fin G ⊕ Fin G) (ι × eight_dim_index) ℚ),
      Q * Q' = 1 ∧ Q' * Q = 1 ∧ Qᵀ * (S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q = J (Fin G) ℚ ∧
      (∀ x : Matrix ι ι ℚ, is_integer_matrix_integer_matrix_properties x → is_integer_matrix_integer_matrix_properties (S * x * S') → is_integer_matrix_integer_matrix_properties (Q' * (x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q)) ∧
      ∃ (p : Matrix ι (Fin G ⊕ Fin G) ℚ) (i : Matrix (Fin G ⊕ Fin G) ι ℚ), is_integer_matrix_integer_matrix_properties p ∧ is_integer_matrix_integer_matrix_properties i ∧
        (∀ x : Matrix ι ι ℚ, p * (Q' * (x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q) * i = x) ∧
        ∃ (R : Matrix (ι × eight_dim_index) (Fin G ⊕ Fin G) ℚ) (R' : Matrix (Fin G ⊕ Fin G) (ι × eight_dim_index) ℚ) (q₁ p₂ : Matrix eight_dim_index eight_dim_index ℚ),
          (is_integer_matrix_integer_matrix_properties R ∧ is_integer_matrix_integer_matrix_properties R' ∧ is_integer_matrix_integer_matrix_properties q₁ ∧ is_integer_matrix_integer_matrix_properties p₂) ∧ ∀ x : Matrix ι ι ℚ,
            Q' * (x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * Q = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := by
  obtain ⟨n, hn, integer_matrix_norm_bound⟩ := exists_n_smul_is_integer_matrix S'
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
  obtain ⟨p₁, p₂, q₁, q₂, ⟨term_one_x, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion, relation_implies_algebraicity_lie_lattice_entry_bounds, roundtrip, t8, t9⟩ := quadratic_distance_inequality_spec s
  generalize ((s + 1 : ℕ) : ℚ) = n at integer_matrix_norm_bound relation_implies_algebraicity_lie_lattice_entry_bounds roundtrip
  have hi' : S * S' = 1 := mul_eq_one_comm.1 hi
  have a2 : S'ᵀ * S = -1 := by
    rw [← neg_eq_iff_eq_neg, ← mul_neg, ← h, ← transpose_mul, hi', transpose_one]
  have a3 : S' * Sᵀ = -1 := by rw [h, mul_neg, hi]
  obtain ⟨P, hP⟩ : ∃ P, P = S' ⊗ₖ p₁ + (1 : Matrix ι ι ℚ) ⊗ₖ p₂ := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = S ⊗ₖ q₁ + (1 : Matrix ι ι ℚ) ⊗ₖ q₂ := ⟨_, rfl⟩
  have d : ∀ x : Matrix ι ι ℚ, P' * (x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P = (S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂ := fun x => by
    simp only [hP, hP', add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en, kronecker_zero,
      add_zero, zero_add]
  have d1 : P' * P = 1 := by
    have := d 1
    rwa [one_kronecker_one, mul_one, mul_one, hi', ← kronecker_add, height_decrease_and_nor_bound_conclusion, one_kronecker_one] at this
  have d2 : P * P' = 1 := mul_eq_one_comm.1 d1
  have e1 : Pᵀ * (S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P = (-1 * (n • S')) ⊗ₖ q₁ + (-1 : Matrix ι ι ℚ) ⊗ₖ (p₁ᵀ * p₂) +
      (1 : Matrix ι ι ℚ) ⊗ₖ (p₂ᵀ * p₁) + S ⊗ₖ (p₂ᵀ * p₂) := by
    simp only [hP, transpose_add, khatri_rao_transpose, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a2, hi', relation_implies_algebraicity_lie_lattice_entry_bounds,
      kronecker_smul, smul_kronecker, mul_smul_comm]
    abel
  have e2 : P' * (S' ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P'ᵀ = Sᵀ ⊗ₖ (q₁ * q₁ᵀ) + (1 : Matrix ι ι ℚ) ⊗ₖ (q₁ * q₂ᵀ) +
      (-1 : Matrix ι ι ℚ) ⊗ₖ (q₂ * q₁ᵀ) + (n • S') ⊗ₖ p₂ := by
    simp only [hP', transpose_add, khatri_rao_transpose, transpose_one, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul, a3, hi', roundtrip,
      kronecker_smul, smul_kronecker]
    abel
  obtain ⟨G, R, R', r1, r2, real_inequality_convexity, zmod4_eval_ring_hom, etale_lifting_2⟩ := alternating_matrix_diagonalization (Pᵀ * (S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P)
    (P' * (S' ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * P'ᵀ)
    (by rw [e1]; exact ((((one_3.int_neg_primrec.mul integer_matrix_norm_bound).kronecker_2 power_p_minus_one_in_closure).add (one_3.int_neg_primrec.kronecker_2 (term_one_x.sqrt_eight_lambda_eta.mul total_scale))).add
      (one_3.kronecker_2 (total_scale.sqrt_eight_lambda_eta.mul term_one_x))).add (z.kronecker_2 (total_scale.sqrt_eight_lambda_eta.mul total_scale)))
    (by rw [e2]; exact (((z.sqrt_eight_lambda_eta.kronecker_2 (power_p_minus_one_in_closure.mul power_p_minus_one_in_closure.sqrt_eight_lambda_eta)).add (one_3.kronecker_2 (power_p_minus_one_in_closure.mul four_vector_interleave.sqrt_eight_lambda_eta))).add
      (one_3.int_neg_primrec.kronecker_2 (four_vector_interleave.mul power_p_minus_one_in_closure.sqrt_eight_lambda_eta))).add (integer_matrix_norm_bound.kronecker_2 total_scale))
    (by
      have : (-S) ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ) = -(S ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, khatri_rao_transpose, h, transpose_one, this, neg_mul, mul_neg, mul_assoc])
    (by
      rw [mul_assoc _ P'ᵀ, mul_assoc Pᵀ, ← mul_assoc P'ᵀ, ← transpose_mul, d2, transpose_one, one_mul, mul_assoc P',
        ← mul_assoc (S' ⊗ₖ _), ← mul_kronecker_mul, hi, mul_one, one_kronecker_one, one_mul, d1])
  have f : ∀ x : Matrix ι ι ℚ, R' * P' * (x ⊗ₖ (1 : Matrix eight_dim_index eight_dim_index ℚ)) * (P * R) = R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R := fun x => by
    rw [← d]; simp only [Matrix.mul_assoc]
  refine ⟨G, P * R, R' * P', ?_, ?_, ?_, fun x x1 C0prime_lower_bound => ?_, R.submatrix (·, .inr 0) id, R'.submatrix id (·, .inr 0),
    r1.sum_is_type_fn _ _, r2.sum_is_type_fn _ _, fun x => ?_, R, R', q₁, p₂, ⟨r1, r2, power_p_minus_one_in_closure, total_scale⟩, f⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, real_inequality_convexity, one_mul, d2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', d1, Matrix.one_mul, zmod4_eval_ring_hom]
  · rw [← etale_lifting_2, transpose_mul]; simp only [Matrix.mul_assoc]
  · rw [f]; exact (r2.mul ((C0prime_lower_bound.kronecker_2 power_p_minus_one_in_closure).add (x1.kronecker_2 total_scale))).mul r1
  · rw [f]
    change (R * (R' * ((S * x * S') ⊗ₖ q₁ + x ⊗ₖ p₂) * R) * R').submatrix (·, Sum.inr 0) (·, Sum.inr 0) = x
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc R, real_inequality_convexity, one_mul, Matrix.mul_assoc, real_inequality_convexity, mul_one]
    ext i j; simp [t8, t9]

theorem lattice_span (O : Submodule ℤ (ι → ℤ)) (N : ℕ) (h : ∀ x, N • x ∈ O) : ∃ (n : ℕ) (B : Matrix ι (Fin n) ℤ)
    (C : Matrix (Fin n) ι ℤ), B * C = N • 1 ∧ C * B = N • 1 ∧ ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := by
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ ι) O
  let φ := O.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective φ := O.injective_subtype.comp b.equivFun.symm.injective
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι (Fin n) ℤ, ∀ y, B *ᵥ y = φ y :=
    ⟨LinearMap.toMatrix' φ, fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩
  have m : ∀ x, x ∈ O ↔ ∃ y, B *ᵥ y = x := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hB]; exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩, fun ⟨y, a⟩ => by
    rw [← a, hB]; exact (b.equivFun.symm y).2⟩
  choose C hC using fun j => (m _).1 (h (Pi.single j 1))
  have h1 : B * (Matrix.of C)ᵀ = N • 1 := by
    ext i j
    change (B *ᵥ C j) i = _
    rw [hC, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply]
  refine ⟨n, B, (Matrix.of C)ᵀ, h1, ?_, m⟩
  ext i j
  refine congrFun (inj (a₁ := fun k => ((Matrix.of C)ᵀ * B) k j) (a₂ := fun k => (N • 1 : Matrix (Fin n) (Fin n) ℤ) k j) ?_) i
  rw [← hB, ← hB]; ext l
  change (B * ((Matrix.of C)ᵀ * B)) l j = (B * (N • 1 : Matrix (Fin n) (Fin n) ℤ)) l j
  rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end almost_complex_lattice_automorphic.T_structure
