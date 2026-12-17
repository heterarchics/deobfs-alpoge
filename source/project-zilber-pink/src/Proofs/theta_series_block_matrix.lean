import Proofs.symplectic_block_matrix_3

set_option autoImplicit false

open Matrix matrix_quadratic_form_bounds

namespace theta_series_lie_algebra

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g r : ℕ}

theorem fin_injection_inl_inl_cast (i : Fin g) : g_inverse_lipschitz g r (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd r i) := rfl
theorem fin_injection_inl_inr_cast (i : Fin g) : g_inverse_lipschitz g r (Sum.inl (Sum.inr i)) = Sum.inr (Fin.castAdd r i) := rfl
theorem fin_injection_inr_inl_nat_add (j : Fin r) : g_inverse_lipschitz g r (Sum.inr (Sum.inl j)) = Sum.inl (Fin.natAdd g j) := rfl
theorem sum_inr_inr_nat_add_embedding (j : Fin r) : g_inverse_lipschitz g r (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd g j) := rfl

theorem block_matrix_via_embedding_eq {R : Type} [Field R] (a : matrix_over g R) (v : is_product_function g r R) (v' : Matrix (Fin r) (fin_g_coproduct g) R)
    (S c d : neighborhood_structure r R) (x y : fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) :
    fromBlocks_2 a v v' S c d (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp [fromBlocks_2, Matrix.reindex_apply]

theorem matrix_ext_via_embedding {R : Type} {A B : matrix_over (g + r) R} (h : ∀ x y, A (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) = B (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y)) :
    A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  exact h x y

theorem linear_combination_theta_series_lie_algebra {R : Type} [Field R] (c c' t : R) (a a' : matrix_over g R) (v v' : is_product_function g r R) (S S' : neighborhood_structure r R) :
    submodule_of_sub c a v S + t • submodule_of_sub c' a' v' S' = submodule_of_sub (c + t * c') (a + t • a') (v + t • v') (S + t • S') := by
  refine matrix_ext_via_embedding fun x y => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, submodule_of_sub, block_matrix_via_embedding_eq, smul_eq_mul]
  rcases x with x | x | x <;> rcases y with y | y | y
  all_goals
    try simp [Matrix.one_apply, Matrix.add_mul, Matrix.smul_mul]
  all_goals
    try (split_ifs <;> ring)
  all_goals
    try ring

theorem top_left_block_theta_series_lie_algebra {R : Type} [Field R] (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R) :
    submatrix_top_left_sum_type (submodule_of_sub c a v S) = a := by
  ext i j
  have hi : Sum.map (Fin.castAdd r) (Fin.castAdd r) i = g_inverse_lipschitz g r (Sum.inl i) := by rcases i with i | i <;> rfl
  have hj : Sum.map (Fin.castAdd r) (Fin.castAdd r) j = g_inverse_lipschitz g r (Sum.inl j) := by rcases j with j | j <;> rfl
  simp only [submatrix_top_left_sum_type, Matrix.submatrix_apply, hi, hj, submodule_of_sub, block_matrix_via_embedding_eq, fromBlocks_apply₁₁]

theorem is_symmetric {R : Type} [Field R] (p q : is_product_function g r R) : (make_tuple p q).IsSymm := by
  rw [Matrix.IsSymm, make_tuple, transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, J_transpose]
  first | (simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel) | noncomm_ring

theorem injective_theta_series_lie_algebra {R : Type} [Field R] (c c' : R) (a a' : matrix_over g R) (v v' : is_product_function g r R) (S S' : neighborhood_structure r R) :
    submodule_of_sub c a v S = submodule_of_sub c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := by
  constructor
  · intro h
    have hE : ∀ x y, fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)) x y =
        fromBlocks a' (fromCols 0 v') (fromRows (-(v'ᵀ * J (Fin g) R)) 0) (fromBlocks (-c' • 1) S' 0 (c' • 1)) x y :=
      fun x y => by
        have := congrFun (congrFun h (g_inverse_lipschitz g r x)) (g_inverse_lipschitz g r y)
        simpa only [submodule_of_sub, block_matrix_via_embedding_eq] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hr : r = 0
      · exact Or.inl hr
      · right
        have j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
        have := hE (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j))
        simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inl j); simpa using this
    · ext i j; have := hE (Sum.inl i) (Sum.inr (Sum.inr j)); simpa using this
    · ext i j; have := hE (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)); simpa using this
  · rintro ⟨hc, rfl, rfl, rfl⟩
    rcases hc with hr | rfl
    · subst hr
      refine matrix_ext_via_embedding fun x y => ?_
      simp only [submodule_of_sub, block_matrix_via_embedding_eq]
      rcases x with x | x | x <;> rcases y with y | y | y <;> first | rfl | exact x.elim0 | exact y.elim0
    · rfl

theorem matrix_mul_via_embedding {R : Type} [Field R] (A B : matrix_over (g + r) R) (x y : fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) :
    (A * B) (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) = ∑ z : fin_g_coproduct g ⊕ (Fin r ⊕ Fin r), A (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r z) * B (g_inverse_lipschitz g r z) (g_inverse_lipschitz g r y) := by
  rw [Matrix.mul_apply]
  exact (Fintype.sum_equiv (g_inverse_lipschitz g r) _ _ fun z => rfl).symm

theorem reindex_mul_commutes {R : Type} [Field R] (X Y : Matrix (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) X * reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) Y = reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (X * Y) := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem reindex_sub_commutes {R : Type} [Field R] (X Y : Matrix (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) R) :
    reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) X - reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) Y = reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (X - Y) := by
  ext i j; simp [reindex_apply]

theorem fromCols_fromRows_zero_product {R : Type} [Field R] (v : is_product_function g r R) (w : Matrix (Fin r) (fin_g_coproduct g) R) :
    fromCols (0 : is_product_function g r R) v * fromRows w (0 : Matrix (Fin r) (fin_g_coproduct g) R) = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem scalar_mul_fromCols {R : Type} [Field R] (a : matrix_over g R) (v : is_product_function g r R) :
    a * fromCols (0 : is_product_function g r R) v = fromCols 0 (a * v) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

theorem fromCols_mul_fromBlocks_2 {R : Type} [Field R] (v : is_product_function g r R) (P Q D : neighborhood_structure r R) :
    fromCols (0 : is_product_function g r R) v * fromBlocks P Q 0 D = fromCols 0 (v * D) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromRows_mul_scalar {R : Type} [Field R] (w : Matrix (Fin r) (fin_g_coproduct g) R) (a : matrix_over g R) :
    fromRows w (0 : Matrix (Fin r) (fin_g_coproduct g) R) * a = fromRows (w * a) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem fromBlocks_mul_fromRows_2 {R : Type} [Field R] (P Q D : neighborhood_structure r R) (w : Matrix (Fin r) (fin_g_coproduct g) R) :
    fromBlocks P Q 0 D * fromRows w (0 : Matrix (Fin r) (fin_g_coproduct g) R) = fromRows (P * w) 0 := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromRows_mul_fromCols_2 {R : Type} [Field R] (w : Matrix (Fin r) (fin_g_coproduct g) R) (v : is_product_function g r R) :
    fromRows w (0 : Matrix (Fin r) (fin_g_coproduct g) R) * fromCols (0 : is_product_function g r R) v = fromBlocks 0 (w * v) 0 0 := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

theorem commutator_of_embedded_elements {R : Type} [Field R] (c c' : R) (a a' : matrix_over g R) (v v' : is_product_function g r R) (S S' : neighborhood_structure r R)
    (ha : anti_commutes_with_J a) (ha' : anti_commutes_with_J a') :
    submodule_of_sub c a v S * submodule_of_sub c' a' v' S' - submodule_of_sub c' a' v' S' * submodule_of_sub c a v S =
      submodule_of_sub 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (make_tuple v v' + (2 * c') • S - (2 * c) • S') := by
  have a_sq_le_j : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left ha
  have h_frobenius_comm : a'ᵀ * J (Fin g) R = -(J (Fin g) R * a') := eq_neg_of_add_eq_zero_left ha'
  have h_reg_cond : -(vᵀ * J (Fin g) R) * a' + (-c) • -(v'ᵀ * J (Fin g) R) -
      (-(v'ᵀ * J (Fin g) R) * a + (-c') • -(vᵀ * J (Fin g) R)) =
      -((a * v' - a' * v + c' • v - c • v')ᵀ * J (Fin g) R) := by
    simp only [transpose_sub, transpose_add, transpose_smul, transpose_mul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_assoc, a_sq_le_j, h_frobenius_comm, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_smul]
    first | module | abel | noncomm_ring
  show reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) _ * reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) _ - reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) _ * reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) _ =
    reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) _
  rw [reindex_mul_commutes, reindex_mul_commutes, reindex_sub_commutes]
  congr 1
  simp only [fromBlocks_multiply]
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [fromCols_fromRows_zero_product, scalar_mul_fromCols, fromCols_mul_fromBlocks_2, fromRows_mul_scalar, fromBlocks_mul_fromRows_2, fromRows_mul_fromCols_2, fromBlocks_multiply]
  congr 1
  · ext i j; simp; abel
  · ext i (j | j) <;> simp [Matrix.mul_smul] <;> ring
  · ext (i | i) j
    · have h1 := congrFun (congrFun h_reg_cond i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1
      simp [Matrix.smul_mul] at h1 ⊢
      linear_combination h1
    · simp
  · ext (i | i) (j | j) <;> simp [make_tuple, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] <;> ring

theorem embedded_zero_is_zero {R : Type} [Field R] : submodule_of_sub (0 : R) (0 : matrix_over g R) (0 : is_product_function g r R) 0 = 0 := by
  refine matrix_ext_via_embedding fun x y => ?_
  simp only [submodule_of_sub, block_matrix_via_embedding_eq]
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp

theorem zero_matrix_is_skew_adjoint {R : Type} [Field R] : anti_commutes_with_J (0 : matrix_over g R) := by simp [anti_commutes_with_J]

theorem embedded_smul_compat {R : Type} [Field R] (t c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R) :
    t • submodule_of_sub c a v S = submodule_of_sub (t * c) (t • a) (t • v) (t • S) := by
  have := linear_combination_theta_series_lie_algebra 0 c t 0 a 0 v 0 S
  rw [embedded_zero_is_zero, zero_add] at this
  rw [this]; simp

theorem fromBlocks_zero_embedding (S : neighborhood_structure r ℚ) :
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 = submodule_of_sub (0 : ℚ) 0 (0 : is_product_function g r ℚ) S := by
  refine matrix_ext_via_embedding fun x y => ?_
  simp only [submodule_of_sub, block_matrix_via_embedding_eq]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [fin_injection_inl_inl_cast, fin_injection_inl_inr_cast, fin_injection_inr_inl_nat_add, sum_inr_inr_nat_add_embedding, reindex_apply]

theorem membership_in_subalgebra_iff_embedded (𝔲 : Sub r) (A : matrix_over (g + r) ℚ) : A ∈ pair_well_formed g 𝔲 ↔ ∃ S ∈ 𝔲, A = submodule_of_sub 0 0 0 S := by
  let K : LieSubalgebra ℚ (matrix_over (g + r) ℚ) :=
    { carrier := {A | ∃ S ∈ 𝔲, A = submodule_of_sub (0 : ℚ) 0 (0 : is_product_function g r ℚ) S}
      add_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨S + S', add_mem hS hS', ?_⟩
        have := linear_combination_theta_series_lie_algebra (0 : ℚ) 0 1 (0 : matrix_over g ℚ) 0 (0 : is_product_function g r ℚ) 0 S S'
        simpa using this
      zero_mem' := ⟨0, zero_mem _, embedded_zero_is_zero.symm⟩
      smul_mem' := by
        rintro t _ ⟨S, hS, rfl⟩
        refine ⟨t • S, Submodule.smul_mem _ t hS, ?_⟩
        rw [embedded_smul_compat]; simp
      lie_mem' := by
        rintro _ _ ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
        refine ⟨0, zero_mem _, ?_⟩
        rw [Ring.lie_def, commutator_of_embedded_elements _ _ _ _ _ _ _ _ zero_matrix_is_skew_adjoint zero_matrix_is_skew_adjoint]
        simp [make_tuple] }
  have hK : pair_well_formed g 𝔲 = K := by
    apply le_antisymm
    · refine LieSubalgebra.lieSpan_le.2 ?_
      rintro _ ⟨S, hS, rfl⟩
      exact ⟨S, hS, fromBlocks_zero_embedding S⟩
    · rintro _ ⟨S, hS, rfl⟩
      rw [← fromBlocks_zero_embedding]
      exact LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩
  rw [hK]; rfl

theorem mk_decomposition_and_projections (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (is_product_function g r ℚ)) (L : Sub r) (hT : principal_element_conditions 𝔥 B L) :
    (∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub c a v S) ∧
      zeta_eval_pair (mk ε 𝔥 B L) = 𝔥 ∧ poly_q_is (mk ε 𝔥 B L) = B ∧ p_ne_two_jet_integral_uniqueness (mk ε 𝔥 B L) = L := by
  obtain ⟨exists_integer_valued_element_sharing_kernel, -, hav, h_dim_bound⟩ := hT
  let K : LieSubalgebra ℚ (matrix_over (g + r) ℚ) :=
    { carrier := {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub c a v S}
      add_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, boolean_component_weight, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨c + c', fun h => by rw [hc h, hc' h, add_zero], a + a', add_mem ha ha', v + v', add_mem boolean_component_weight hv',
          S + S', add_mem hS hS', ?_⟩
        have := linear_combination_theta_series_lie_algebra c c' 1 a a' v v' S S'
        simpa using this
      zero_mem' := ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, embedded_zero_is_zero.symm⟩
      smul_mem' := by
        rintro t _ ⟨c, hc, a, ha, v, boolean_component_weight, S, hS, rfl⟩
        refine ⟨t * c, fun h => by rw [hc h, mul_zero], t • a, 𝔥.smul_mem t ha, t • v, Submodule.smul_mem _ t boolean_component_weight,
          t • S, Submodule.smul_mem _ t hS, ?_⟩
        exact embedded_smul_compat t c a v S
      lie_mem' := by
        rintro _ _ ⟨c, hc, a, ha, v, boolean_component_weight, S, hS, rfl⟩ ⟨c', hc', a', ha', v', hv', S', hS', rfl⟩
        refine ⟨0, fun _ => rfl, a * a' - a' * a, ?_, a * v' - a' * v + c' • v - c • v', ?_,
          make_tuple v v' + (2 * c') • S - (2 * c) • S', ?_, ?_⟩
        · have := 𝔥.lie_mem ha ha'
          rwa [Ring.lie_def] at this
        · exact sub_mem (add_mem (sub_mem (hav a ha v' hv') (hav a' ha' v boolean_component_weight)) (Submodule.smul_mem _ _ boolean_component_weight))
            (Submodule.smul_mem _ _ hv')
        · exact sub_mem (add_mem (h_dim_bound v boolean_component_weight v' hv') (Submodule.smul_mem _ _ hS)) (Submodule.smul_mem _ _ hS')
        · rw [Ring.lie_def]
          exact commutator_of_embedded_elements c c' a a' v v' S S' (exists_integer_valued_element_sharing_kernel a ha) (exists_integer_valued_element_sharing_kernel a' ha') }
  have hK : mk ε 𝔥 B L = K := by
    apply le_antisymm
    · exact LieSubalgebra.lieSpan_le.2 fun A hA => hA
    · intro A hA
      exact LieSubalgebra.subset_lieSpan hA
  have hmem : ∀ A, A ∈ mk ε 𝔥 B L ↔ ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = submodule_of_sub c a v S := by
    intro A; rw [hK]; rfl
  refine ⟨hmem, ?_, ?_, ?_⟩
  · have h_set_eq_singleton : {a | submodule_of_sub (0 : ℚ) a (0 : is_product_function g r ℚ) 0 ∈ mk ε 𝔥 B L} = (𝔥 : Set (matrix_over g ℚ)) := by
      ext a
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', ha', v, -, S, -, h⟩
        rw [(injective_theta_series_lie_algebra _ _ _ _ _ _ _ _).1 h |>.2.1]; exact ha'
      · intro ha; exact ⟨0, fun _ => rfl, a, ha, 0, zero_mem _, 0, zero_mem _, rfl⟩
    show LieSubalgebra.lieSpan ℚ _ {a | submodule_of_sub (0 : ℚ) a (0 : is_product_function g r ℚ) 0 ∈ mk ε 𝔥 B L} = 𝔥
    rw [h_set_eq_singleton, LieSubalgebra.lieSpan_eq]
  · have h_set_eq_singleton : {v | submodule_of_sub (0 : ℚ) (0 : matrix_over g ℚ) v 0 ∈ mk ε 𝔥 B L} = (B : Set (is_product_function g r ℚ)) := by
      ext v
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', hv', S, -, h⟩
        rw [(injective_theta_series_lie_algebra _ _ _ _ _ _ _ _).1 h |>.2.2.1]; exact hv'
      · intro boolean_component_weight; exact ⟨0, fun _ => rfl, 0, zero_mem _, v, boolean_component_weight, 0, zero_mem _, rfl⟩
    show Submodule.span ℚ {v | submodule_of_sub (0 : ℚ) (0 : matrix_over g ℚ) v 0 ∈ mk ε 𝔥 B L} = B
    rw [h_set_eq_singleton, Submodule.span_eq]
  · have h_set_eq_singleton : {S | submodule_of_sub (0 : ℚ) (0 : matrix_over g ℚ) (0 : is_product_function g r ℚ) S ∈ mk ε 𝔥 B L} = (L : Set (neighborhood_structure r ℚ)) := by
      ext S
      simp only [Set.mem_setOf_eq, hmem, SetLike.mem_coe]
      constructor
      · rintro ⟨c, -, a', -, v', -, S', hS', h⟩
        rw [(injective_theta_series_lie_algebra _ _ _ _ _ _ _ _).1 h |>.2.2.2]; exact hS'
      · intro hS; exact ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, hS, rfl⟩
    show Submodule.span ℚ {S | submodule_of_sub (0 : ℚ) (0 : matrix_over g ℚ) (0 : is_product_function g r ℚ) S ∈ mk ε 𝔥 B L} = L
    rw [h_set_eq_singleton, Submodule.span_eq]

def symplectic_form_matrix_theta_series_lie_algebra (g r : ℕ) (R : Type) [Field R] : Matrix (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) R :=
  fromBlocks (J (Fin g) R) 0 0 (fromBlocks (0 : neighborhood_structure r R) (-1) 1 0)

theorem J_reindex_eq_symplectic_form {R : Type} [Field R] (x y : fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) :
    J (Fin (g + r)) R (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) = symplectic_form_matrix_theta_series_lie_algebra g r R x y := by
  have kernel_nonzero : ∀ (i : Fin g) (j : Fin r), Fin.castAdd r i ≠ Fin.natAdd g j := fun i j h => by
    have := congrArg Fin.val h; simp at this; omega
  have hne' : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j h => kernel_nonzero i j h.symm
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [symplectic_form_matrix_theta_series_lie_algebra, J, fin_injection_inl_inl_cast, fin_injection_inl_inr_cast, fin_injection_inr_inl_nat_add, sum_inr_inr_nat_add_embedding, Matrix.one_apply, kernel_nonzero, hne']

theorem J_equals_reindexed_symplectic_form {R : Type} [Field R] : J (Fin (g + r)) R = reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (symplectic_form_matrix_theta_series_lie_algebra g r R) :=
  matrix_ext_via_embedding fun x y => by rw [J_reindex_eq_symplectic_form]; simp [reindex_apply]

theorem skew_adjoint_iff_sylvester_equation {R : Type} [Field R] (X : Matrix (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) R) :
    anti_commutes_with_J (reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) X) ↔ Xᵀ * symplectic_form_matrix_theta_series_lie_algebra g r R + symplectic_form_matrix_theta_series_lie_algebra g r R * X = 0 := by
  unfold anti_commutes_with_J
  rw [J_equals_reindexed_symplectic_form, transpose_reindex, reindex_mul_commutes, reindex_mul_commutes]
  constructor
  · intro h
    have h2 : reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (Xᵀ * symplectic_form_matrix_theta_series_lie_algebra g r R + symplectic_form_matrix_theta_series_lie_algebra g r R * X) = reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) 0 := by
      have e0 : (reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r)) (0 : Matrix (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) R) = 0 := by
        ext i j; simp [reindex_apply]
      rw [e0, ← h]; ext i j; simp [reindex_apply]
    exact (reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r)).injective h2
  · intro h
    have h2 : reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (Xᵀ * symplectic_form_matrix_theta_series_lie_algebra g r R) + reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (symplectic_form_matrix_theta_series_lie_algebra g r R * X) =
        reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (Xᵀ * symplectic_form_matrix_theta_series_lie_algebra g r R + symplectic_form_matrix_theta_series_lie_algebra g r R * X) := by ext i j; simp [reindex_apply]
    rw [h2, h]; ext i j; simp [reindex_apply]

theorem embedded_preserves_predicate {R : Type} [Field R] (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R)
    (ha : anti_commutes_with_J a) (hS : S.IsSymm) : anti_commutes_with_J (submodule_of_sub c a v S) := by
  have left_kernel_of_one_minus_eps : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  show anti_commutes_with_J (reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) _)
  rw [skew_adjoint_iff_sylvester_equation, symplectic_form_matrix_theta_series_lie_algebra, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  rw [show (0 : Matrix (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm]
  congr 1
  · simpa [anti_commutes_with_J] using ha
  · ext i (j | j)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      have hJ' : ∀ m, J (Fin g) R m i = -J (Fin g) R i m := fun m => left_kernel_of_one_minus_eps m i
      simp only [hJ', mul_neg, Finset.sum_neg_distrib]
      simp only [mul_comm (J (Fin g) R i _)]
      ring
  · ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] <;> ring
  · have hS' : ∀ i j, S j i = S i j := fun i j => by
      have := congrFun (congrFun hS i) j; simpa using this
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hS', eq_comm] <;> ring

theorem low_vector_action_under_reindex {R : Type} [Field R] (M : matrix_over (g + r) R) (j : Fin r) (x : fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) :
    (M *ᵥ low R g j) (g_inverse_lipschitz g r x) = M (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r (Sum.inr (Sum.inl j))) := by
  simp [Matrix.mulVec, dotProduct, low, Pi.single_apply, fin_injection_inr_inl_nat_add]

theorem embedded_times_low_eigenvalue {R : Type} [Field R] (c : R) (a : matrix_over g R) (v : is_product_function g r R) (S : neighborhood_structure r R) (j : Fin r) :
    submodule_of_sub c a v S *ᵥ low R g j = -c • low R g j := by
  funext i
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  rw [low_vector_action_under_reindex, Pi.smul_apply, smul_eq_mul]
  have hl : low R g j (g_inverse_lipschitz g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
    rw [show low R g j = Pi.single (g_inverse_lipschitz g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
    simp only [(g_inverse_lipschitz g r).injective.eq_iff]
  rw [hl]
  simp only [submodule_of_sub, block_matrix_via_embedding_eq]
  rcases x with x | x | x <;> simp [Matrix.one_apply, eq_comm] <;> (try (split_ifs <;> simp))

theorem eigenvector_decomposition_theta_series_lie_algebra {R : Type} [Field R] (A : matrix_over (g + r) R) (c : R) (hA : anti_commutes_with_J A)
    (diag_conjugator_low_eigenvalue : ∀ j, A *ᵥ low R g j = -c • low R g j) : ∃ a v S, anti_commutes_with_J a ∧ S.IsSymm ∧ A = submodule_of_sub c a v S := by
  have left_kernel_of_one_minus_eps : ∀ m i, J (Fin g) R m i = -J (Fin g) R i m := fun m i => by
    have := congrFun (congrFun (J_transpose (Fin g) R) i) m
    simpa using this
  set X : Matrix (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) R := A.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) with hX
  have h_mul_le_9 : A = reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) X := by ext i j; simp [hX, reindex_apply]
  have exists_integer_valued_element_sharing_kernel : Xᵀ * symplectic_form_matrix_theta_series_lie_algebra g r R + symplectic_form_matrix_theta_series_lie_algebra g r R * X = 0 := (skew_adjoint_iff_sylvester_equation X).1 (h_mul_le_9 ▸ hA)
  have hcol : ∀ x j, X x (Sum.inr (Sum.inl j)) = if x = Sum.inr (Sum.inl j) then -c else 0 := fun x j => by
    have h1 := congrFun (diag_conjugator_low_eigenvalue j) (g_inverse_lipschitz g r x)
    rw [low_vector_action_under_reindex, Pi.smul_apply, smul_eq_mul] at h1
    have hl : low R g j (g_inverse_lipschitz g r x) = if x = Sum.inr (Sum.inl j) then 1 else 0 := by
      rw [show low R g j = Pi.single (g_inverse_lipschitz g r (Sum.inr (Sum.inl j))) 1 from rfl, Pi.single_apply]
      simp only [(g_inverse_lipschitz g r).injective.eq_iff]
    rw [hl] at h1
    simp only [hX, Matrix.submatrix_apply]
    rw [h1]; split_ifs <;> simp
  rw [← Matrix.fromBlocks_toBlocks X, symplectic_form_matrix_theta_series_lie_algebra, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add] at exists_integer_valued_element_sharing_kernel
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at exists_integer_valued_element_sharing_kernel
  rw [show (0 : Matrix (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) (fin_g_coproduct g ⊕ (Fin r ⊕ Fin r)) R) = fromBlocks 0 0 0 0 from
    fromBlocks_zero.symm, Matrix.fromBlocks_inj] at exists_integer_valued_element_sharing_kernel
  obtain ⟨e1, e2, -, eventually_property_c_at_top⟩ := exists_integer_valued_element_sharing_kernel
  refine ⟨X.toBlocks₁₁, Matrix.of fun i j => X (Sum.inl i) (Sum.inr (Sum.inr j)),
    Matrix.of fun i j => X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)), e1, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun eventually_property_c_at_top (Sum.inr i)) (Sum.inr j)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂] at h
    show X (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)) = X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))
    linear_combination -h
  · rw [h_mul_le_9]
    show reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) X = reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) _
    congr 1
    ext (x | x | x) (y | y | y)
    · rfl
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inr x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] at h
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      have hJ' : ∀ m, J (Fin g) R y m = -J (Fin g) R m y := fun m => left_kernel_of_one_minus_eps y m
      simp only [hJ', mul_neg, neg_mul, Finset.sum_neg_distrib] at h
      simp only [mul_comm (J (Fin g) R _ y)] at h ⊢
      linear_combination -h
    · rw [hcol]
      rcases eq_or_ne x y with rfl | hxy
      · simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      · simp [Matrix.one_apply, hxy, Ne.symm hxy, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · rfl
    · have h := congrFun (congrFun e2 y) (Sum.inl x)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, hcol] at h
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      linear_combination h
    · rw [hcol]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    · have h := congrFun (congrFun eventually_property_c_at_top (Sum.inl x)) (Sum.inr y)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂, hcol] at h
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      split_ifs at h ⊢ <;> linear_combination -h

theorem main_result_instance_theta_series_lie_algebra : seminorm_axioms := by
  intro g r
  refine ⟨fun R _ c c' t a a' v v' S S' => ⟨linear_combination_theta_series_lie_algebra c c' t a a' v v' S S', injective_theta_series_lie_algebra c c' a a' v v' S S',
    top_left_block_theta_series_lie_algebra c a v S, is_symmetric v v', fun ha ha' => commutator_of_embedded_elements c c' a a' v v' S S' ha ha'⟩,
    fun R _ A c => ⟨fun h => eigenvector_decomposition_theta_series_lie_algebra A c h.1 h.2, ?_⟩, fun 𝔲 A => membership_in_subalgebra_iff_embedded 𝔲 A, fun ε 𝔥 B L hT => mk_decomposition_and_projections ε 𝔥 B L hT⟩
  rintro ⟨a, v, S, ha, hS, rfl⟩
  exact ⟨embedded_preserves_predicate c a v S ha hS, embedded_times_low_eigenvalue c a v S⟩

end theta_series_lie_algebra
