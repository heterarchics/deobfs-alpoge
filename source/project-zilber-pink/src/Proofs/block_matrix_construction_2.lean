import Proofs.symplectic_block_matrix_3
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type}
abbrev special_element_condition_special_element_closure_congruence (g r : ℕ) (R : Type) := Matrix (Fin r) (fin_g_coproduct g) R
def implies_nine_le (a : matrix_over g R) (u v : is_product_function g r R) (w : special_element_condition_special_element_closure_congruence g r R) (c S : neighborhood_structure r R) (x : special_element_condition_special_element_closure_congruence g r R) (y d : neighborhood_structure r R) : matrix_over (g + r) R :=
  reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d))
variable (a a' : matrix_over g R) (u v u' v' : is_product_function g r R) (w w' x x' : special_element_condition_special_element_closure_congruence g r R) (c S y d c' S' y' d' : neighborhood_structure r R)
theorem block_matrix_entry_evaluation (p q) : implies_nine_le a u v w c S x y d (g_inverse_lipschitz g r p) (g_inverse_lipschitz g r q) =
    fromBlocks a (fromCols u v) (fromRows w x) (fromBlocks c S y d) p q := by
  simp only [implies_nine_le, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem block_matrix_extensionality_bounded_integer_lifts_and_rational_submodules {A B : matrix_over (g + r) R} (h : ∀ p q, A (g_inverse_lipschitz g r p) (g_inverse_lipschitz g r q) = B (g_inverse_lipschitz g r p) (g_inverse_lipschitz g r q)) : A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨q, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  exact h p q
theorem block_matrix_injectivity : implies_nine_le a u v w c S x y d = implies_nine_le a' u' v' w' c' S' x' y' d' ↔
    a = a' ∧ (u = u' ∧ v = v') ∧ (w = w' ∧ x = x') ∧ c = c' ∧ S = S' ∧ y = y' ∧ d = d' := by
  simp only [implies_nine_le, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, fromCols_ext_iff, fromRows_ext_iff]
theorem block_matrix_decomposition_bounded_integer_lifts_and_rational_submodules_2 (A : matrix_over (g + r) R) : ∃ a u v w c S x y d, A = implies_nine_le a u v w c S x y d := by
  obtain ⟨B, rfl⟩ := (reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r)).surjective A
  exact ⟨_, _, _, _, _, _, _, _, _, by
    rw [implies_nine_le, fromCols_toCols, fromRows_toRows, fromBlocks_toBlocks B.toBlocks₂₂, fromBlocks_toBlocks]⟩
theorem block_matrix_transpose_bounded_integer_lifts_and_rational_submodules : (implies_nine_le a u v w c S x y d)ᵀ = implies_nine_le aᵀ wᵀ xᵀ uᵀ cᵀ yᵀ vᵀ Sᵀ dᵀ := block_matrix_extensionality_bounded_integer_lifts_and_rational_submodules fun p q => by
  rw [transpose_apply, block_matrix_entry_evaluation, block_matrix_entry_evaluation]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem block_matrix_map_bounded_integer_lifts_and_rational_submodules {R' : Type} (f : R → R') : (implies_nine_le a u v w c S x y d).map f =
    implies_nine_le (a.map f) (u.map f) (v.map f) (w.map f) (c.map f) (S.map f) (x.map f) (y.map f) (d.map f) := block_matrix_extensionality_bounded_integer_lifts_and_rational_submodules fun p q => by
  rw [map_apply, block_matrix_entry_evaluation, block_matrix_entry_evaluation]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem block_matrix_top_left_projection : submatrix_top_left_sum_type (implies_nine_le a u v w c S x y d) = a := by
  ext (i | i) (j | j)
  exacts [block_matrix_entry_evaluation _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inl j)), block_matrix_entry_evaluation _ _ _ _ _ _ _ _ _ (.inl (.inl i)) (.inl (.inr j)),
    block_matrix_entry_evaluation _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inl j)), block_matrix_entry_evaluation _ _ _ _ _ _ _ _ _ (.inl (.inr i)) (.inl (.inr j))]
variable [CommRing R]
theorem block_matrix_mul_formula : implies_nine_le a u v w c S x y d * implies_nine_le a' u' v' w' c' S' x' y' d' =
    implies_nine_le (a * a' + (u * w' + v * x')) (a * u' + (u * c' + v * y')) (a * v' + (u * S' + v * d'))
      (w * a' + (c * w' + S * x')) (w * u' + (c * c' + S * y')) (w * v' + (c * S' + S * d'))
      (x * a' + (y * w' + d * x')) (x * u' + (y * c' + d * y')) (x * v' + (y * S' + d * d')) := block_matrix_extensionality_bounded_integer_lifts_and_rational_submodules fun p q => by
  rw [Matrix.mul_apply, ← (g_inverse_lipschitz g r).sum_comp, block_matrix_entry_evaluation]
  simp only [block_matrix_entry_evaluation]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin r)]
  rcases p with p | p | p <;> rcases q with q | q | q <;> rfl
theorem identity_as_block_matrix : (1 : matrix_over (g + r) R) = implies_nine_le 1 0 0 0 1 0 0 0 1 := by simp [implies_nine_le]
theorem symplectic_form_block_decomposition_bounded_integer_lifts_and_rational_submodules : J (Fin (g + r)) R = implies_nine_le (J (Fin g) R) 0 0 0 0 (-1) 0 1 0 := block_matrix_extensionality_bounded_integer_lifts_and_rational_submodules fun p q => by
  have h : ∀ p q : Fin g ⊕ Fin r, (1 : Matrix (Fin (g + r)) (Fin (g + r)) R) (finSumFinEquiv p) (finSumFinEquiv q) =
      (1 : Matrix _ _ R) p q := fun p q => by simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [← fromBlocks_one] at h
  rw [block_matrix_entry_evaluation]
  rcases p with (p | p) | p | p <;> rcases q with (q | q) | q | q
  exacts [rfl, congrArg Neg.neg (h (.inl p) (.inl q)), rfl, (congrArg Neg.neg (h (.inl p) (.inr q))).trans neg_zero,
    h (.inl p) (.inl q), rfl, h (.inl p) (.inr q), rfl,
    rfl, (congrArg Neg.neg (h (.inr p) (.inl q))).trans neg_zero, rfl, congrArg Neg.neg (h (.inr p) (.inr q)),
    h (.inr p) (.inl q), rfl, h (.inr p) (.inr q), rfl]
theorem stabilizer_of_lagrangian_subspace : (∀ j, implies_nine_le a u v w c S x y d *ᵥ low R g j = low R g j) ↔ u = 0 ∧ c = 1 ∧ y = 0 := by
  have h : ∀ (A : matrix_over (g + r) R) j p, (A *ᵥ low R g j) (g_inverse_lipschitz g r p) = A (g_inverse_lipschitz g r p) (g_inverse_lipschitz g r (.inr (.inl j))) :=
    fun A j p => congrFun (mulVec_single_one A _) _
  have h1 : ∀ j, implies_nine_le a u v w c S x y d *ᵥ low R g j = low R g j ↔ ∀ p,
      (implies_nine_le a u v w c S x y d *ᵥ low R g j) (g_inverse_lipschitz g r p) = (implies_nine_le 1 0 0 0 1 0 0 0 1 *ᵥ low R g j) (g_inverse_lipschitz g r p) := fun j => by
    rw [← identity_as_block_matrix, one_mulVec, funext_iff, (g_inverse_lipschitz g r).surjective.forall]
  simp only [h1, h, block_matrix_entry_evaluation]
  refine ⟨fun h => ⟨Matrix.ext fun i j => h j (.inl i), Matrix.ext fun i j => h j (.inr (.inl i)),
    Matrix.ext fun i j => h j (.inr (.inr i))⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩ j (p | p | p) <;> rfl
theorem symplectic_group_lagrangian_stabilizer (α : matrix_over (g + r) R) : (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
    ∃ a ∈ symplecticGroup (Fin g) R, ∃ v S, Sᵀ = S + vᵀ * J (Fin g) R * v ∧
      α = implies_nine_le a 0 v (-(vᵀ * J (Fin g) R * a)) 1 S 0 0 1 := by
  simp only [SymplecticGroup.mem_iff']
  constructor
  · obtain ⟨a, u, v, w, c, S, x, y, d, rfl⟩ := block_matrix_decomposition_bounded_integer_lifts_and_rational_submodules_2 α
    rintro ⟨h, h'⟩
    obtain ⟨rfl, rfl, rfl⟩ := (stabilizer_of_lagrangian_subspace ..).1 h'
    simp only [symplectic_form_block_decomposition_bounded_integer_lifts_and_rational_submodules, block_matrix_transpose_bounded_integer_lifts_and_rational_submodules, block_matrix_mul_formula, block_matrix_injectivity, transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_eq_zero, neg_inj] at h
    obtain ⟨h1, -, ⟨rfl, h2⟩, -, rfl, -, h3⟩ := h
    simp only [transpose_zero, transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      neg_zero, add_zero] at h1 h2 h3
    refine ⟨a, h1, v, S, ?_, by rw [eq_neg_of_add_eq_zero_right h2]⟩
    rw [← add_assoc, add_neg_eq_zero] at h3
    rw [← h3, add_comm]
  · rintro ⟨a, h, v, S, hS, rfl⟩
    refine ⟨?_, (stabilizer_of_lagrangian_subspace ..).2 ⟨rfl, rfl, rfl⟩⟩
    simp [symplectic_form_block_decomposition_bounded_integer_lifts_and_rational_submodules, block_matrix_transpose_bounded_integer_lifts_and_rational_submodules, block_matrix_mul_formula, block_matrix_injectivity, h, hS, J_transpose, Matrix.mul_assoc aᵀ _ v]
theorem symplectic_form_vector_is_skew : (vᵀ * J (Fin g) R * v)ᵀ = -(vᵀ * J (Fin g) R * v) := by
  simp only [transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
end
theorem block_matrix_expansion_bounded_integer_lifts_and_rational_submodules_2 {R : Type} [Field R] (γ : matrix_over g R) (b : is_product_function g r R) (c : neighborhood_structure r R) : six_zero_instance γ b c =
  implies_nine_le γ 0 b (-(bᵀ * J (Fin g) R * γ)) 1 (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 0 0 1 := rfl
theorem zero_block_decomposition {R : Type} [Field R] (t : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R) : submodule_of_sub t a v S =
  implies_nine_le a 0 v (-(vᵀ * J (Fin g) R)) (-t • 1) S 0 0 (t • 1) := rfl
theorem int_to_rat_cast_commutes_symplectic_product {k : Type} (v : is_product_function g r ℤ) (X : Matrix (fin_g_coproduct g) k ℤ) : (vᵀ * J (Fin g) ℤ * X).map (Int.cast : ℤ → ℚ) =
    (v.map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * X.map (Int.cast : ℤ → ℚ) := by
  have left_kernel_of_one_minus_eps : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [← left_kernel_of_one_minus_eps]
  exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    (congrArg (· * X.map (Int.castRingHom ℚ)) (Matrix.map_mul (f := Int.castRingHom ℚ)))
theorem of_block_matrix (a : matrix_over g ℤ) (v : is_product_function g r ℤ) (S : neighborhood_structure r ℤ) : omega_is_good (implies_nine_le a 0 v (-(vᵀ * J (Fin g) ℤ * a)) 1 S 0 0 1) =
    six_zero_instance (omega_is_good a) (v.map Int.cast) ((2 : ℚ)⁻¹ • (S + S + vᵀ * J (Fin g) ℤ * v).map Int.cast) := by
  rw [omega_is_good, block_matrix_map_bounded_integer_lifts_and_rational_submodules, block_matrix_expansion_bounded_integer_lifts_and_rational_submodules_2, Matrix.map_neg _ Int.cast_neg, int_to_rat_cast_commutes_symplectic_product, Matrix.map_add _ Int.cast_add,
    Matrix.map_add _ Int.cast_add, int_to_rat_cast_commutes_symplectic_product]
  simp only [Matrix.map_zero _ Int.cast_zero, Matrix.map_one _ Int.cast_zero Int.cast_one]
  congr 1
  module

theorem statement_bounded_integer_lifts_and_rational_submodules : symplectic_embedding_axioms := by
  intro g r
  have h1 : ∀ (R : Type) [Field R] [CharZero R] (α : matrix_over (g + r) R),
      (α ∈ symplecticGroup (Fin (g + r)) R ∧ ∀ j, α *ᵥ low R g j = low R g j) ↔
      ∃ γ ∈ symplecticGroup (Fin g) R, ∃ b c, c.IsSymm ∧ α = six_zero_instance γ b c := fun R _ _ α => by
    rw [symplectic_group_lagrangian_stabilizer]
    refine exists_congr fun γ => and_congr_right' (exists_congr fun b => ⟨?_, ?_⟩)
    · rintro ⟨S, h, rfl⟩
      refine ⟨S + (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b), ?_, by rw [block_matrix_expansion_bounded_integer_lifts_and_rational_submodules_2, add_sub_cancel_right]⟩
      rw [IsSymm, transpose_add, transpose_smul, symplectic_form_vector_is_skew, h]
      module
    · rintro ⟨c, h, rfl⟩
      refine ⟨_, ?_, block_matrix_expansion_bounded_integer_lifts_and_rational_submodules_2 γ b c⟩
      rw [transpose_sub, transpose_smul, symplectic_form_vector_is_skew, h.eq]
      module
  refine ⟨fun R _ _ => ⟨h1 R, by simp [block_matrix_expansion_bounded_integer_lifts_and_rational_submodules_2, identity_as_block_matrix], fun γ hγ b c => ?_⟩, ?_, fun γ hγ => ?_, fun γ b x hx => ?_⟩
  · have ring_int_embedding := SymplecticGroup.mem_iff'.1 hγ
    have delta_x_expansion_sum : γᵀ * (J (Fin g) R * γ) = J (Fin g) R := by rwa [← Matrix.mul_assoc]
    have delta_eq_difference : ∀ {k : Type} (X : Matrix (fin_g_coproduct g) k R), γᵀ * (J (Fin g) R * (γ * X)) = J (Fin g) R * X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ring_int_embedding]
    refine ⟨block_matrix_top_left_projection .., fun γ' b' c' => ?_, fun t a v S ha => ?_⟩
    · simp only [block_matrix_expansion_bounded_integer_lifts_and_rational_submodules_2, block_matrix_mul_formula, make_tuple, transpose_add, transpose_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, delta_eq_difference, add_zero, zero_add]
      congr 1 <;> module
    · have hu := SymplecticGroup.symplectic_det hγ
      have a1 : γ * a * γ⁻¹ * γ = γ * a := nonsing_inv_mul_cancel_right _ _ hu
      generalize γ * a * γ⁻¹ = a' at a1 ⊢
      have a2 : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := by
        have u1 := (isUnit_iff_isUnit_det _).2 hu
        refine u1.mul_left_inj.1 (((isUnit_transpose _).2 u1).mul_right_inj.1 ?_)
        rw [neg_mul, mul_neg, Matrix.mul_assoc (J _ _), a1, delta_eq_difference, Matrix.mul_assoc, ← Matrix.mul_assoc γᵀ,
          ← transpose_mul, a1, transpose_mul, Matrix.mul_assoc, delta_x_expansion_sum]
        exact eq_neg_of_add_eq_zero_left ha
      have a3 : ∀ {k : Type} (X : Matrix (fin_g_coproduct g) k R), a'ᵀ * (J (Fin g) R * X) = -(J (Fin g) R * (a' * X)) := fun X => by
        rw [← Matrix.mul_assoc, a2, Matrix.neg_mul, Matrix.mul_assoc]
      simp only [block_matrix_expansion_bounded_integer_lifts_and_rational_submodules_2, zero_block_decomposition, block_matrix_mul_formula, make_tuple, transpose_add, transpose_sub, transpose_smul, transpose_mul,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, delta_x_expansion_sum, a3, a1, add_zero,
        zero_add]
      congr 1 <;> module
  · refine ⟨⟨⟨⟨{γ | fixes_low_vectors γ}, fun {γ δ} h h' j => ?_⟩, fun j => one_mulVec _⟩, fun {γ} h j => ?_⟩, fun _ => Iff.rfl⟩
    · rw [Submonoid.coe_mul, ← mulVec_mulVec, h', h]
    · conv_lhs => rw [← h j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
      exact one_mulVec _
  · obtain ⟨a, ha, v, S, hS, e⟩ := (symplectic_group_lagrangian_stabilizer γ.1).1 ⟨γ.2, hγ⟩
    have e' := e ▸ of_block_matrix a v S
    refine ⟨(h1 ℚ _).2 ⟨_, ?_, _, _, IsSymm.smul (IsSymm.map ?_ _) _, e'⟩, ⟨a, ha⟩, v, _, by rw [e, block_matrix_top_left_projection], e'⟩
    · have left_kernel_of_one_minus_eps : (J (Fin g) ℤ).map (Int.castRingHom ℚ) = J (Fin g) ℚ := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have := congrArg (·.map (Int.castRingHom ℚ)) (SymplecticGroup.mem_iff'.1 ha)
      simp only [Matrix.map_mul, left_kernel_of_one_minus_eps] at this
      exact SymplecticGroup.mem_iff'.2 this
    · rw [IsSymm, transpose_add, transpose_add, symplectic_form_vector_is_skew, hS]
      abel
  · obtain ⟨K, hK⟩ : ∃ K, K = bᵀ * J (Fin g) ℤ * b := ⟨_, rfl⟩
    have matrix_right_inverse : ∀ i j, K j i = -K i j := fun i j => congrFun (congrFun (hK ▸ symplectic_form_vector_is_skew b : Kᵀ = -K) i) j
    let n : Fin r → Fin r → ℤ := fun i j => -round (x i j + K i j / 2)
    let S : neighborhood_structure r ℤ := of fun i j => if i ≤ j then n i j else n j i + K j i
    obtain ⟨p1, p2⟩ := (symplectic_group_lagrangian_stabilizer _).2 ⟨γ.1, γ.2, b, S, Matrix.ext fun i j => by
      rw [← hK]
      show (if j ≤ i then n j i else n i j + K i j) = (if i ≤ j then n i j else n j i + K j i) + K i j
      have := matrix_right_inverse i j
      split_ifs with a1 a2 a2
      · obtain rfl := le_antisymm a1 a2
        omega
      · omega
      · rfl
      · exact absurd (le_of_not_ge a1) a2, rfl⟩
    refine ⟨⟨_, p1⟩, p2, _, of_block_matrix _ b S, fun i j => ?_⟩
    rw [← hK]
    simp only [S, n, Matrix.smul_apply, map_apply, Matrix.add_apply, of_apply, smul_eq_mul]
    split_ifs
    · convert abs_sub_round (x i j + K i j / 2) using 2
      push_cast
      ring
    · rw [matrix_right_inverse j i, ← hx.apply i j]
      convert abs_sub_round (x j i + K j i / 2) using 2
      push_cast
      ring

end theta_series_lie_algebra.pade_approximation_main
