import Proofs.diophantine_bounded_span
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.nonsingular_submonoid
open Matrix theta_series_lie_algebra matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def matrix_entrywise_bounded_bounded_integer_matrix {m n : Type} (K : ℤ) (M : Matrix m n ℤ) : Prop := ∀ i j, |M i j| ≤ K

section
variable {m n p : Type}

theorem matrix_mul_commutes_with_int_cast_bounded_integer_matrix [Fintype n] (M : Matrix m n ℤ) (M' : Matrix n p ℤ) :
    (M * M').map (Int.cast : ℤ → ℚ) = M.map Int.cast * M'.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem scalar_mul_commutes_with_int_cast (t : ℤ) (M : Matrix m n ℤ) : (t • M).map (Int.cast : ℤ → ℚ) = (t : ℚ) • M.map Int.cast := by
  ext i j; simp
theorem negation_commutes_with_int_cast (M : Matrix m n ℤ) : (-M).map (Int.cast : ℤ → ℚ) = -M.map Int.cast := by
  ext i j; simp
theorem subtraction_commutes_with_int_cast (M M' : Matrix m n ℤ) : (M - M').map (Int.cast : ℤ → ℚ) = M.map Int.cast - M'.map Int.cast := by
  ext i j; simp
theorem transpose_commutes_with_int_cast (M : Matrix m n ℤ) : Mᵀ.map (Int.cast : ℤ → ℚ) = (M.map Int.cast)ᵀ := by
  ext i j; simp

theorem entrywise_bound_monotone_bounded_integer_matrix {K K' : ℤ} {M : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix K M) (hK : K ≤ K') : matrix_entrywise_bounded_bounded_integer_matrix K' M := fun i j => (h i j).trans hK
theorem entrywise_bound_neg_bounded_integer_matrix {K : ℤ} {M : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix K M) : matrix_entrywise_bounded_bounded_integer_matrix K (-M) := fun i j => by simpa using h i j
theorem entrywise_bound_transpose_bounded_integer_matrix {K : ℤ} {M : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix K M) : matrix_entrywise_bounded_bounded_integer_matrix K Mᵀ := fun i j => h j i
theorem entrywise_bound_add_bounded_integer_matrix {K K' : ℤ} {M M' : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix K M) (h' : matrix_entrywise_bounded_bounded_integer_matrix K' M') : matrix_entrywise_bounded_bounded_integer_matrix (K + K') (M + M') :=
  fun i j => (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem entrywise_bound_sub_bounded_integer_matrix {K K' : ℤ} {M M' : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix K M) (h' : matrix_entrywise_bounded_bounded_integer_matrix K' M') : matrix_entrywise_bounded_bounded_integer_matrix (K + K') (M - M') :=
  fun i j => (abs_sub _ _).trans (add_le_add (h i j) (h' i j))
theorem entrywise_bound_scalar_mul {K T : ℤ} (t : ℤ) {M : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix K M) (ht : |t| ≤ T) (hK : 0 ≤ K) : matrix_entrywise_bounded_bounded_integer_matrix (T * K) (t • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul ht (h i j) (abs_nonneg _) ((abs_nonneg _).trans ht)
theorem divisibility_mul_matrix_product [Fintype n] {K K' : ℤ} {M : Matrix m n ℤ} {M' : Matrix n p ℤ}
    (h : matrix_entrywise_bounded_bounded_integer_matrix K M) (h' : matrix_entrywise_bounded_bounded_integer_matrix K' M') : matrix_entrywise_bounded_bounded_integer_matrix (Fintype.card n * K * K') (M * M') := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ (Finset.univ : Finset n), |M i k * M' k j| ≤ K * K' := fun k _ => by
    rw [abs_mul]; exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem divisibility_pow_matrix_product [Fintype n] {Y : ℤ} {a b : ℕ} (hY : 0 ≤ Y) (hn : (Fintype.card n : ℤ) ≤ Y)
    {M : Matrix m n ℤ} {M' : Matrix n p ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ a) M) (h' : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ b) M') : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (a + b + 1)) (M * M') :=
  entrywise_bound_monotone_bounded_integer_matrix (divisibility_mul_matrix_product h h') (by
    rw [show Y ^ (a + b + 1) = Y * Y ^ a * Y ^ b by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (pow_nonneg hY _)) (pow_nonneg hY _))
theorem divisibility_pow_monotone {Y : ℤ} {a b : ℕ} (hY : 1 ≤ Y) {M : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ a) M) (hab : a ≤ b) : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ b) M :=
  entrywise_bound_monotone_bounded_integer_matrix h (pow_le_pow_right₀ hY hab)
theorem divisibility_pow_matrix_add {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ a) M) (h' : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ a) M') :
    matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (a + 1)) (M + M') :=
  entrywise_bound_monotone_bounded_integer_matrix (entrywise_bound_add_bounded_integer_matrix h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem divisibility_pow_matrix_sub {Y : ℤ} {a : ℕ} (hY : 2 ≤ Y) {M M' : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ a) M) (h' : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ a) M') :
    matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (a + 1)) (M - M') :=
  entrywise_bound_monotone_bounded_integer_matrix (entrywise_bound_sub_bounded_integer_matrix h h') (by rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℤ) ≤ Y by linarith) a])
theorem divisibility_pow_scalar_mul {Y : ℤ} {a s : ℕ} (hY : 0 ≤ Y) (t : ℤ) (ht : |t| ≤ Y ^ s) {M : Matrix m n ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ a) M) :
    matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (s + a)) (t • M) := by
  rw [pow_add]; exact entrywise_bound_scalar_mul t h ht (pow_nonneg hY _)
end

section
variable {g r : ℕ}
def symplectic_block_construction_bounded_integer_matrix (c : ℤ) (a : matrix_over g ℤ) (v : is_product_function g r ℤ) (S : neighborhood_structure r ℤ) : matrix_over (g + r) ℤ :=
  reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
    (fromBlocks (diagonal fun _ => -c) S 0 (diagonal fun _ => c)))
def commutator_form_matrix (p q : is_product_function g r ℤ) : neighborhood_structure r ℤ := qᵀ * J (Fin g) ℤ * p - pᵀ * J (Fin g) ℤ * q

theorem map_j_ideal : (J (Fin g) ℤ).map (Int.cast : ℤ → ℚ) = J (Fin g) ℚ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem symplectic_matrix_divisibility_one : matrix_entrywise_bounded_bounded_integer_matrix 1 (J (Fin g) ℤ) := by
  intro i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;> split_ifs <;> simp

theorem block_construction_cast_int_to_rat (c : ℤ) (a : matrix_over g ℤ) (v : is_product_function g r ℤ) (S : neighborhood_structure r ℤ) :
    (symplectic_block_construction_bounded_integer_matrix c a v S).map (Int.cast : ℤ → ℚ) = submodule_of_sub (c : ℚ) (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := by
  ext i j
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  simp only [symplectic_block_construction_bounded_integer_matrix, submodule_of_sub, fromBlocks_2, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [Matrix.mul_apply, ← map_j_ideal, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply] <;> (try split_ifs) <;> simp

theorem symplectic_pairing_cast_int_to_rat (p q : is_product_function g r ℤ) : (commutator_form_matrix p q).map (Int.cast : ℤ → ℚ) = make_tuple (p.map Int.cast) (q.map Int.cast) := by
  simp only [commutator_form_matrix, make_tuple, subtraction_commutes_with_int_cast, matrix_mul_commutes_with_int_cast_bounded_integer_matrix, transpose_commutes_with_int_cast, map_j_ideal]
  rfl

section
variable {a b c d : Type}
theorem divisibility_from_blocks {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} {C : Matrix b c ℤ} {D : Matrix b d ℤ}
    (hA : matrix_entrywise_bounded_bounded_integer_matrix K A) (hB : matrix_entrywise_bounded_bounded_integer_matrix K B) (hC : matrix_entrywise_bounded_bounded_integer_matrix K C) (hD : matrix_entrywise_bounded_bounded_integer_matrix K D) : matrix_entrywise_bounded_bounded_integer_matrix K (fromBlocks A B C D) := by
  intro i j; rcases i with i | i <;> rcases j with j | j
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j
theorem divisibility_from_cols {K : ℤ} {A : Matrix a c ℤ} {B : Matrix a d ℤ} (hA : matrix_entrywise_bounded_bounded_integer_matrix K A) (hB : matrix_entrywise_bounded_bounded_integer_matrix K B) : matrix_entrywise_bounded_bounded_integer_matrix K (fromCols A B) := by
  intro i j; rcases j with j | j
  · exact hA i j
  · exact hB i j
theorem divisibility_from_rows {K : ℤ} {A : Matrix a c ℤ} {B : Matrix b c ℤ} (hA : matrix_entrywise_bounded_bounded_integer_matrix K A) (hB : matrix_entrywise_bounded_bounded_integer_matrix K B) : matrix_entrywise_bounded_bounded_integer_matrix K (fromRows A B) := by
  intro i j; rcases i with i | i
  · exact hA i j
  · exact hB i j
theorem divisibility_zero_matrix {K : ℤ} (hK : 0 ≤ K) : matrix_entrywise_bounded_bounded_integer_matrix K (0 : Matrix a c ℤ) := fun i j => by simpa using hK
theorem bounded_diagonal_matrix [DecidableEq a] {K x : ℤ} (hK : 0 ≤ K) (hx : |x| ≤ K) : matrix_entrywise_bounded_bounded_integer_matrix K (diagonal fun _ : a => x) := by
  intro i j; rw [diagonal_apply]; split_ifs
  · exact hx
  · simpa using hK
theorem bounded_entry_reindex {K : ℤ} {c' d' : Type} (e : a ≃ c') (f : b ≃ d') {M : Matrix a b ℤ} (h : matrix_entrywise_bounded_bounded_integer_matrix K M) :
    matrix_entrywise_bounded_bounded_integer_matrix K (reindex e f M) := fun i j => h _ _
end

theorem bounded_entry_combination {Y : ℤ} {k : ℕ} (hY : 0 ≤ Y) (hg : (2 * g + 1 : ℤ) ≤ Y) {c : ℤ} {a : matrix_over g ℤ} {v : is_product_function g r ℤ} {S : neighborhood_structure r ℤ}
    (hc : |c| ≤ Y ^ k) (ha : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ k) a) (boolean_component_weight : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ k) v) (hS : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ k) S) : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (k + 1)) (symplectic_block_construction_bounded_integer_matrix c a v S) := by
  have hK : (0 : ℤ) ≤ Y ^ k := pow_nonneg hY k
  have h_vec_mul_zero := divisibility_mul_matrix_product (entrywise_bound_transpose_bounded_integer_matrix boolean_component_weight) (symplectic_matrix_divisibility_one (g := g))
  have h_val_equiv : Y ^ k ≤ Y ^ (k + 1) := by rw [pow_succ]; nlinarith
  have h_j_le_integral : (Fintype.card (fin_g_coproduct g) : ℤ) * Y ^ k * 1 ≤ Y ^ (k + 1) := by
    rw [pow_succ]; simp only [fin_g_coproduct, Fintype.card_sum, Fintype.card_fin]; push_cast; nlinarith
  have h0 : (0 : ℤ) ≤ Y ^ (k + 1) := pow_nonneg hY _
  have hc' : |-c| ≤ Y ^ (k + 1) := by rw [abs_neg]; exact hc.trans h_val_equiv
  exact bounded_entry_reindex _ _ (divisibility_from_blocks (entrywise_bound_monotone_bounded_integer_matrix ha h_val_equiv) (divisibility_from_cols (divisibility_zero_matrix h0) (entrywise_bound_monotone_bounded_integer_matrix boolean_component_weight h_val_equiv))
    (divisibility_from_rows (entrywise_bound_neg_bounded_integer_matrix (entrywise_bound_monotone_bounded_integer_matrix h_vec_mul_zero h_j_le_integral)) (divisibility_zero_matrix h0))
    (divisibility_from_blocks (bounded_diagonal_matrix h0 hc') (entrywise_bound_monotone_bounded_integer_matrix hS h_val_equiv) (divisibility_zero_matrix h0) (bounded_diagonal_matrix h0 (hc.trans h_val_equiv))))
end

theorem additive_map_preserves_span {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (s : Set V) (f : V → W) (T : Submodule ℚ W) (h0 : f 0 = 0) (bound_add_diophantine_approximation_bounds_7 : ∀ x y, f (x + y) = f x + f y)
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (t : ℚ) x, f (t • x) = t • f x) (hs : ∀ x ∈ s, f x ∈ T) : ∀ x ∈ Submodule.span ℚ s, f x ∈ T := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [h0]; exact T.zero_mem
  | add x y _ _ hx hy => rw [bound_add_diophantine_approximation_bounds_7]; exact T.add_mem hx hy
  | smul t x _ hx => rw [aeval_scaling_homogeneous_norm_and_integral_dependence]; exact T.smul_mem t hx

theorem bounded_lattice_predicate {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N' : ℕ} {Z : Matrix m n ℚ} (t : ℚ) (ht : t ≠ 0)
    (one_point_weighted_sum_probabilistic_independence_bounds : Z ∈ U) (B : Matrix m n ℤ) (hB : ∀ i j, |B i j| ≤ (N' : ℤ)) (h_omega_bound : B.map Int.cast = t • Z) :
    Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧ B.map (Int.cast : ℤ → ℚ) = A} := by
  have hmem : t • Z ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N') ∧
      B.map (Int.cast : ℤ → ℚ) = A} :=
    Submodule.subset_span ⟨U.smul_mem t one_point_weighted_sum_probabilistic_independence_bounds, B, hB, h_omega_bound⟩
  have := Submodule.smul_mem _ t⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

theorem bilinear_scalar_mul {g r : ℕ} (s s' : ℚ) (p p' : is_product_function g r ℚ) : make_tuple (s • p) (s' • p') = (s * s') • make_tuple p p' := by
  simp only [make_tuple, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  congr 2 <;> ring

theorem bracket_right_zero {g r : ℕ} (p : is_product_function g r ℚ) : make_tuple p 0 = 0 := by simp [make_tuple]

theorem zero_vector_satisfies_predicate {g : ℕ} : anti_commutes_with_J (0 : matrix_over g ℚ) := by simp [anti_commutes_with_J]

theorem polynomial_power_bound_bounded_integer_matrix (g r N : ℕ) {k : ℕ} (hk : k ≤ 8) :
    (((2 * (g + r) + 2 : ℕ) : ℤ) * ((N : ℤ) + 2)) ^ k ≤ (((N + 2) ^ ((2 * (g + r) + 2 + 1) * 8) : ℕ) : ℤ) := by
  set C := 2 * (g + r) + 2
  have h1 : C < 2 ^ C := by
    first
      | exact Nat.lt_two_pow_self
      | exact Nat.nat_lt_two_pow_depth_size_tower_bounds C
      | exact Nat.lt_pow_self (by norm_num) C
  have h2 : (C : ℤ) ≤ ((N : ℤ) + 2) ^ C := by
    have h3 : (C : ℤ) ≤ 2 ^ C := by exact_mod_cast h1.le
    refine h3.trans ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]) C
  have hN : (1 : ℤ) ≤ (N : ℤ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  have hY : (C : ℤ) * ((N : ℤ) + 2) ≤ ((N : ℤ) + 2) ^ (C + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have h_r_bound_le_qy : (1 : ℤ) ≤ (C : ℤ) * ((N : ℤ) + 2) := by
    have : (1 : ℤ) ≤ C := by simp [C]; omega
    nlinarith
  push_cast
  calc ((C : ℤ) * ((N : ℤ) + 2)) ^ k ≤ ((C : ℤ) * ((N : ℤ) + 2)) ^ 8 := pow_le_pow_right₀ h_r_bound_le_qy hk
    _ ≤ (((N : ℤ) + 2) ^ (C + 1)) ^ 8 := pow_le_pow_left₀ (by linarith) hY 8
    _ = ((N : ℤ) + 2) ^ ((C + 1) * 8) := by rw [← pow_mul]

theorem main_composition_result_bounded_integer_matrix (h1 : theta_series_lie_algebra.seminorm_axioms) (h2 : theta_series_lie_algebra.symplectic_embedding_axioms) : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.commutation_axiom := by
  intro g r
  have h_rational_instance := (h1 g r).1 ℚ
  have main_conjunction_third_group_holds := (h1 g r).2.2.2
  obtain ⟨-, h_obtain_7, h_rat_result⟩ := (h2 g r).1 ℚ
  have block_matrix_zero_identity : submodule_of_sub (0 : ℚ) (0 : matrix_over g ℚ) (0 : is_product_function g r ℚ) 0 = 0 := by
    have := (h_rational_instance 0 0 1 0 0 0 0 0 0).1; simpa using this
  have tuple_smul : ∀ (t c : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ), t • submodule_of_sub c a v S = submodule_of_sub (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (h_rational_instance 0 c t 0 a 0 v 0 S).1; rw [block_matrix_zero_identity, zero_add] at this; simpa using this
  have tuple_add : ∀ (c c' : ℚ) (a a' : matrix_over g ℚ) (v v' : is_product_function g r ℚ) (S S' : neighborhood_structure r ℚ), submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (h_rational_instance c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 poly_bounded_at L 𝔮 hG
    obtain ⟨zero_character_bounded_denominator, h_rat_between, -, v_bound, h_regulator_bound, hs_component, h_exists_7, h_intro_96, b_le_approximation, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have valuation_bound_submodule_2 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have implication_chain_4 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have log_height_nonneg_2 : 0 ≤ Y := by positivity
    have h_r_bound_le_qy : 1 ≤ Y := by nlinarith
    have h_bound_plus_kappa : 2 ≤ Y := by nlinarith
    have h_card_bijection : (N : ℤ) ≤ Y := by nlinarith
    have h_root_exists : (q : ℤ) ≤ N := by exact_mod_cast h_rat_between
    have h_res_eq_zero : (0 : ℤ) < q := by exact_mod_cast zero_character_bounded_denominator
    have h_divisibility_4 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have h_fiberwise_renaming : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (fin_g_coproduct g) : ℤ) ≤ Y := by
      simp only [fin_g_coproduct, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have left_kernel_of_one_minus_eps : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact symplectic_matrix_divisibility_one
    have h_matrix_bounded_4 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (v_bound i j).trans h_card_bijection
    have h_matrix_bounded_3 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (h_regulator_bound i j).trans h_card_bijection
    have h_mem_3 : (q : ℚ) ≠ 0 := by exact_mod_cast zero_character_bounded_denominator.ne'
    set b : is_product_function g r ℚ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.scale_integer_matrix q V₀ with hb
    set c : neighborhood_structure r ℚ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.scale_integer_matrix q S₀ with hc
    have h_decomp_component_3 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.scale_integer_matrix, smul_smul, mul_inv_cancel₀ h_mem_3, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.scale_integer_matrix, smul_smul, mul_inv_cancel₀ h_mem_3, one_smul]
    obtain ⟨-, H_product_rule, hconj⟩ := h_rat_result 1 (one_mem _) b c
    have alpha_eq_zero : six_zero_instance 1 b c * six_zero_instance 1 (-b) (-c) = 1 := by
      rw [H_product_rule]; simp [make_tuple, h_obtain_7]
    have symp_block_product : six_zero_instance 1 (-b) (-c) * six_zero_instance 1 b c = 1 := by
      obtain ⟨-, h_dual_compatibility, -⟩ := h_rat_result 1 (one_mem _) (-b) (-c)
      rw [h_dual_compatibility]; simp [make_tuple, h_obtain_7]
    have hinv : (six_zero_instance 1 b c)⁻¹ = six_zero_instance 1 (-b) (-c) := Matrix.inv_eq_right_inv alpha_eq_zero
    have hφ : ∀ (t : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ), anti_commutes_with_J a → six_zero_instance 1 b c * submodule_of_sub t a v S * (six_zero_instance 1 b c)⁻¹ =
        submodule_of_sub t a (v - a * b + t • b) (S + make_tuple b v - (2 : ℚ)⁻¹ • make_tuple b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, alpha_eq_zero, Matrix.mul_one]
      simp
    have h_recursive_extension := (main_conjunction_third_group_holds true 𝔥 poly_bounded_at L hs_component).1
    have matrix_membership_claim : ∀ (t : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ), a ∈ 𝔥 → v ∈ poly_bounded_at → S ∈ L →
        six_zero_instance 1 b c * submodule_of_sub t a v S * (six_zero_instance 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha boolean_component_weight hS
      exact (h_exists_7 _).1 ((h_recursive_extension _).2 ⟨t, by simp, a, ha, v, boolean_component_weight, S, hS, rfl⟩)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ {k : ℕ} (M : matrix_over (g + r) ℤ), k ≤ 8 → matrix_entrywise_bounded_bounded_integer_matrix (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (polynomial_power_bound_bounded_integer_matrix g r N hk)
    have h_symplectic_add : ∀ P Q : matrix_over (g + r) ℚ, six_zero_instance 1 b c * (P + Q) * (six_zero_instance 1 b c)⁻¹ =
        six_zero_instance 1 b c * P * (six_zero_instance 1 b c)⁻¹ + six_zero_instance 1 b c * Q * (six_zero_instance 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : matrix_over (g + r) ℚ), six_zero_instance 1 b c * (t • P) * (six_zero_instance 1 b c)⁻¹ =
        t • (six_zero_instance 1 b c * P * (six_zero_instance 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have conj_zero_is_zero : six_zero_instance 1 b c * (0 : matrix_over (g + r) ℚ) * (six_zero_instance 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have h_analytic_2 : six_zero_instance 1 b c * (six_zero_instance 1 (-b) (-c) * A * six_zero_instance 1 b c) * (six_zero_instance 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [alpha_eq_zero, Matrix.one_mul, Matrix.mul_assoc, alpha_eq_zero, Matrix.mul_one]
    have h_pow_bound_27 : six_zero_instance 1 (-b) (-c) * A * six_zero_instance 1 b c ∈ mk true 𝔥 poly_bounded_at L := (h_exists_7 _).2 (by rw [h_analytic_2]; exact hA)
    obtain ⟨t, -, a, ha, v, boolean_component_weight, S, hS, hXe⟩ := (h_recursive_extension _).1 h_pow_bound_27
    have h_frobenius_defect_eq : submodule_of_sub t a v S = t • submodule_of_sub 1 0 0 0 + submodule_of_sub 0 a 0 0 + submodule_of_sub 0 0 v 0 + submodule_of_sub 0 0 0 S := by
      rw [tuple_smul, tuple_add, tuple_add, tuple_add]; simp
    rw [← h_analytic_2, hXe, h_frobenius_defect_eq, h_symplectic_add, h_symplectic_add, h_symplectic_add, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine bounded_lattice_predicate (q : ℚ) h_mem_3 (matrix_membership_claim 1 0 0 0 𝔥.zero_mem poly_bounded_at.zero_mem L.zero_mem) (symplectic_block_construction_bounded_integer_matrix q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have h_iter_le : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 2) ((2 : ℤ) • S₀) := divisibility_pow_scalar_mul log_height_nonneg_2 2 (by rw [pow_one]; norm_num; linarith) h_matrix_bounded_3
        refine homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (show 3 ≤ 8 by norm_num) (bounded_entry_combination log_height_nonneg_2 h_fiberwise_renaming ?_ (divisibility_zero_matrix (pow_nonneg log_height_nonneg_2 2)) (divisibility_pow_monotone h_r_bound_le_qy h_matrix_bounded_4 (by norm_num)) h_iter_le)
        rw [abs_of_pos h_res_eq_zero]; nlinarith
      · rw [block_construction_cast_int_to_rat, hφ 1 0 0 0 zero_vector_satisfies_predicate, tuple_smul, h_decomp_component_3, scalar_mul_commutes_with_int_cast, hSc]
        congr 1 <;> simp [make_tuple] <;> module
    ·
      refine additive_map_preserves_span _ (fun a => six_zero_instance 1 b c * submodule_of_sub 0 a 0 0 * (six_zero_instance 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (h_intro_96 ha)
      · beta_reduce; rw [block_matrix_zero_identity]; exact conj_zero_is_zero
      · intro x y; beta_reduce; rw [← h_symplectic_add, tuple_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, tuple_smul]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have h_matrix_bounded_5 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans h_card_bijection
      refine bounded_lattice_predicate (2 * (q : ℚ) ^ 2) (by positivity) (matrix_membership_claim 0 _ 0 0 ha₀ poly_bounded_at.zero_mem L.zero_mem)
        (symplectic_block_construction_bounded_integer_matrix 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-commutator_form_matrix V₀ (A₀ * V₀))) ?_ ?_
      · have mem_v_all : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 3) (A₀ * V₀) := divisibility_pow_matrix_product log_height_nonneg_2 hcard h_matrix_bounded_5 h_matrix_bounded_4
        have h_coeff_eq_15 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := divisibility_pow_monotone h_r_bound_le_qy (divisibility_pow_scalar_mul log_height_nonneg_2 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) h_matrix_bounded_5 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := entrywise_bound_neg_bounded_integer_matrix (divisibility_pow_monotone h_r_bound_le_qy (divisibility_pow_scalar_mul log_height_nonneg_2 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) mem_v_all : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (1 + 3)) _) (by norm_num))
        have h_not_in_ideal_pow : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard (entrywise_bound_transpose_bounded_integer_matrix mem_v_all) left_kernel_of_one_minus_eps) h_matrix_bounded_4
        have h_matrix_bounded : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard (entrywise_bound_transpose_bounded_integer_matrix h_matrix_bounded_4) left_kernel_of_one_minus_eps) mem_v_all
        have h_g3_fixed : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 7) (-commutator_form_matrix V₀ (A₀ * V₀)) := entrywise_bound_neg_bounded_integer_matrix (divisibility_pow_matrix_sub h_bound_plus_kappa h_not_in_ideal_pow h_matrix_bounded)
        exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (show 8 ≤ 8 by norm_num) (bounded_entry_combination log_height_nonneg_2 h_fiberwise_renaming (by simp; positivity) h_coeff_eq_15 h2' h_g3_fixed)
      · rw [block_construction_cast_int_to_rat, hφ 0 _ 0 0 (hs_component.1 _ ha₀), tuple_smul, scalar_mul_commutes_with_int_cast, negation_commutes_with_int_cast, scalar_mul_commutes_with_int_cast, matrix_mul_commutes_with_int_cast_bounded_integer_matrix, negation_commutes_with_int_cast,
          symplectic_pairing_cast_int_to_rat, matrix_mul_commutes_with_int_cast_bounded_integer_matrix, h_decomp_component_3]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [bilinear_scalar_mul, bracket_right_zero]; push_cast; module
    ·
      refine additive_map_preserves_span _ (fun v => six_zero_instance 1 b c * submodule_of_sub 0 0 v 0 * (six_zero_instance 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (b_le_approximation boolean_component_weight)
      · beta_reduce; rw [block_matrix_zero_identity]; exact conj_zero_is_zero
      · intro x y; beta_reduce; rw [← h_symplectic_add, tuple_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, tuple_smul]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have h_matrix_bounded_2 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans h_card_bijection
      refine bounded_lattice_predicate (q : ℚ) h_mem_3 (matrix_membership_claim 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (symplectic_block_construction_bounded_integer_matrix 0 0 ((q : ℤ) • V₁) (commutator_form_matrix V₀ V₁)) ?_ ?_
      · have h_coeff_eq_15 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 5) ((q : ℤ) • V₁) := divisibility_pow_monotone h_r_bound_le_qy (divisibility_pow_scalar_mul log_height_nonneg_2 _ (by
          rw [pow_one, abs_of_pos h_res_eq_zero]; linarith) h_matrix_bounded_2 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (1 + 1)) _) (by norm_num)
        have h_not_in_ideal_pow : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard (entrywise_bound_transpose_bounded_integer_matrix h_matrix_bounded_2) left_kernel_of_one_minus_eps) h_matrix_bounded_4
        have h_matrix_bounded : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard (entrywise_bound_transpose_bounded_integer_matrix h_matrix_bounded_4) left_kernel_of_one_minus_eps) h_matrix_bounded_2
        exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (show 6 ≤ 8 by norm_num) (bounded_entry_combination log_height_nonneg_2 h_fiberwise_renaming (by simp; positivity) (divisibility_zero_matrix (pow_nonneg log_height_nonneg_2 5)) h_coeff_eq_15
          (divisibility_pow_matrix_sub h_bound_plus_kappa h_not_in_ideal_pow h_matrix_bounded))
      · rw [block_construction_cast_int_to_rat, hφ 0 0 _ 0 zero_vector_satisfies_predicate, tuple_smul, scalar_mul_commutes_with_int_cast, symplectic_pairing_cast_int_to_rat, h_decomp_component_3]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), bilinear_scalar_mul]; simp [make_tuple]
    ·
      refine additive_map_preserves_span _ (fun S => six_zero_instance 1 b c * submodule_of_sub 0 0 0 S * (six_zero_instance 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [block_matrix_zero_identity]; exact conj_zero_is_zero
      · intro x y; beta_reduce; rw [← h_symplectic_add, tuple_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, tuple_smul]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have entrywise_bounded_pow : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans h_card_bijection
      refine bounded_lattice_predicate 1 one_ne_zero (matrix_membership_claim 0 0 0 _ 𝔥.zero_mem poly_bounded_at.zero_mem hS₁) (symplectic_block_construction_bounded_integer_matrix 0 0 0 S₂) ?_ ?_
      · exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (show 2 ≤ 8 by norm_num) (bounded_entry_combination log_height_nonneg_2 h_fiberwise_renaming (by rw [abs_zero]; exact pow_nonneg log_height_nonneg_2 _) (divisibility_zero_matrix (pow_nonneg log_height_nonneg_2 1))
          (divisibility_zero_matrix (pow_nonneg log_height_nonneg_2 1)) entrywise_bounded_pow)
      · rw [block_construction_cast_int_to_rat, hφ 0 0 0 _ zero_vector_satisfies_predicate, one_smul]; simp [make_tuple]
  ·
    intro N γ 𝔮 h_lie_subalgebra hγ h_lt_self h_exists_7 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have valuation_bound_submodule_2 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have implication_chain_4 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have log_height_nonneg_2 : 0 ≤ Y := by positivity
    have h_card_bijection : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (fin_g_coproduct (g + r)) : ℤ) ≤ Y := by
      simp only [fin_g_coproduct, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have h_multiplier : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_card_bijection
    have matrix_entrywise_bounded : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := h_lt_self i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_card_bijection
    have one_point_weighted_sum_probabilistic_independence_bounds : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have h_inv_mul_self : omega_is_good γ⁻¹.1 * omega_is_good γ.1 = 1 := by
      rw [show omega_is_good γ⁻¹.1 * omega_is_good γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (matrix_mul_commutes_with_int_cast_bounded_integer_matrix _ _).symm, one_point_weighted_sum_probabilistic_independence_bounds]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have map_mul_inv_eq_one : omega_is_good γ.1 * omega_is_good γ⁻¹.1 = 1 := by
      rw [show omega_is_good γ.1 * omega_is_good γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (matrix_mul_commutes_with_int_cast_bounded_integer_matrix _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (omega_is_good γ.1)⁻¹ = omega_is_good γ⁻¹.1 := Matrix.inv_eq_left_inv h_inv_mul_self
    intro A hA
    have hA' : omega_is_good γ.1 * A * (omega_is_good γ.1)⁻¹ ∈ h_lie_subalgebra.toSubmodule := (h_exists_7 A).1 hA
    have h_rk_apply : omega_is_good γ⁻¹.1 * (omega_is_good γ.1 * A * (omega_is_good γ.1)⁻¹) * omega_is_good γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_inv_mul_self, Matrix.one_mul, Matrix.mul_assoc, h_inv_mul_self, Matrix.mul_one]
    rw [← h_rk_apply]
    refine additive_map_preserves_span _ (fun X => omega_is_good γ⁻¹.1 * X * omega_is_good γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have h_sl3_instance : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans h_card_bijection
      refine bounded_lattice_predicate 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (h_exists_7 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [map_mul_inv_eq_one, Matrix.one_mul, Matrix.mul_assoc, map_mul_inv_eq_one, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard matrix_entrywise_bounded h_sl3_instance) h_multiplier i j
        exact hb.trans (polynomial_power_bound_bounded_integer_matrix g r N (by norm_num))
      · rw [one_smul, matrix_mul_commutes_with_int_cast_bounded_integer_matrix, matrix_mul_commutes_with_int_cast_bounded_integer_matrix]; rfl
end theta_series_lie_algebra.nonsingular_submonoid
