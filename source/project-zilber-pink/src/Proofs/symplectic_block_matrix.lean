import Proofs.submatrix_restriction
import Proofs.integer_matrix_mod_equivalence
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_iff_map mem_extension_implies_mem commutator_preserves_extension lie_subalgebra_of_predicate ad_real_span_closure normalizer_iff_bracket_in_subalgebra indicator_vec imag_det_def pp good_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R]
def reindex_symplectic_extension (c : R) (v : theta_series_lie_algebra.is_product_function g r R) (S : neighborhood_structure r R) : matrix_over (g + r) R := reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r)
  (fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)))
def symplectic_form_pair (p q : theta_series_lie_algebra.is_product_function g r R) : neighborhood_structure r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def modular_pair_from_lifted_values (A : matrix_over (g + r) R) : theta_series_lie_algebra.is_product_function g r R := A.submatrix (g_inverse_lipschitz g r ∘ .inl) (g_inverse_lipschitz g r ∘ .inr ∘ .inr)
def right_block_submatrix (A : matrix_over (g + r) R) : neighborhood_structure r R := A.submatrix (g_inverse_lipschitz g r ∘ .inr ∘ .inl) (g_inverse_lipschitz g r ∘ .inr ∘ .inr)
def cauchy_approximation (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R) : theta_series_lie_algebra.is_product_function g r R →ₗ[R] theta_series_lie_algebra.is_product_function g r R where
  toFun w := of fun i j => (P *ᵥ orbit_embedding w) (i, j)
  map_add' a b := Matrix.ext fun i j => congrFun (mulVec_add P (orbit_embedding a) (orbit_embedding b)) (i, j)
  map_smul' c a := Matrix.ext fun i j => congrFun (mulVec_smul P c (orbit_embedding a)) (i, j)
theorem pair_matrix_linear_map_mul (P Q : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R) (w : theta_series_lie_algebra.is_product_function g r R) : cauchy_approximation (P * Q) w = cauchy_approximation P (cauchy_approximation Q w) :=
  Matrix.ext fun i j => congrFun (mulVec_mulVec (orbit_embedding w) P Q).symm (i, j)
theorem subst_scaling (c : R) (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R) (w : theta_series_lie_algebra.is_product_function g r R) : cauchy_approximation (c • P) w = c • cauchy_approximation P w :=
  Matrix.ext fun i j => congrFun (smul_mulVec c P (orbit_embedding w)) (i, j)
theorem closedness_under_twist (u : matrix_over g R) (w : theta_series_lie_algebra.is_product_function g r R) : cauchy_approximation (extract_witness_from_existential_bounded_field_degree_framework (Fin r) u) w = u * w := by
  ext i j
  simp [-Fintype.sum_sum_type, cauchy_approximation, extract_witness_from_existential_bounded_field_degree_framework, mulVec, dotProduct, orbit_embedding, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
variable {S : Type} [CommRing S] (f : R →+* S)
theorem vec_mat_map_ring_hom (P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) R) (w : theta_series_lie_algebra.is_product_function g r R) : (cauchy_approximation P w).map f = cauchy_approximation (P.map f) (w.map f) :=
  Matrix.ext fun i j => RingHom.map_mulVec f P (orbit_embedding w) (i, j)
theorem bilinear_form_map_compat (p q : theta_series_lie_algebra.is_product_function g r R) : (symplectic_form_pair p q).map f = symplectic_form_pair (p.map f) (q.map f) := by
  rw [symplectic_form_pair, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J]; rfl
theorem trace_map_compat (χ X : neighborhood_structure r R) : f (χ * X).trace = (χ.map f * X.map f).trace := by
  simp [trace, mul_apply]
theorem sub_smul_map_commute {m n : Type} (c : R) (X : Matrix m n R) : (c • X).map f = f c • X.map f := by ext; simp
theorem triple_operation_map_compat (c : R) (v : theta_series_lie_algebra.is_product_function g r R) (X : neighborhood_structure r R) : (reindex_symplectic_extension c v X).map f = reindex_symplectic_extension (f c) (v.map f) (X.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective x
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective y
  simp only [reindex_symplectic_extension, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite f, J, mul_apply]
theorem bilinear_form_scaled_by_congruence {u : matrix_over g R} {k : R} (h : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (p q : theta_series_lie_algebra.is_product_function g r R) :
    symplectic_form_pair (u * p) (u * q) = k • symplectic_form_pair p q := by
  have : ∀ p q : theta_series_lie_algebra.is_product_function g r R, (u * q)ᵀ * J (Fin g) R * (u * p) = k • (qᵀ * J (Fin g) R * p) := fun p q => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [symplectic_form_pair, this, this, symplectic_form_pair, smul_sub]

theorem congr_pred {u u' : matrix_over (g + r) R} {k : R} (i : u' * u = 1)
    (row : ∀ j, u (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (m : uᵀ * J (Fin (g + r)) R * u = k • J (Fin (g + r)) R) : (submatrix_top_left_sum_type u)ᵀ * J (Fin g) R * submatrix_top_left_sum_type u = k • J (Fin g) R ∧
      (∃ u₁, submatrix_top_left_sum_type u * u₁ = 1) ∧ ∀ A c v X, u' * reindex_symplectic_extension c v X = A * u' →
        v - c • modular_pair_from_lifted_values u = submatrix_top_left_sum_type u * modular_pair_from_lifted_values A ∧ X + symplectic_form_pair v (modular_pair_from_lifted_values u) - c • (right_block_submatrix u + (right_block_submatrix u)ᵀ) = k • right_block_submatrix A := by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨n, h_scaled_construction⟩ : ∃ n, u.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r ∘ .inl) = fromRows (submatrix_top_left_sum_type u) (fromRows n 0) :=
    ⟨u.submatrix (g_inverse_lipschitz g r ∘ .inr ∘ .inl) (g_inverse_lipschitz g r ∘ .inl), by
      ext ((x | x) | x | x) (y | y) <;> try rfl
      all_goals exact (congrFun (row x) _).trans (Pi.single_eq_of_ne (by simp [g_inverse_lipschitz, small_nats_distinct_mod_p]) _)⟩
  have u0 : u.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) = fromRows (modular_pair_from_lifted_values u) (fromRows (right_block_submatrix u) 1) := by
    ext (x | x | x) y <;> try rfl
    exact (congrFun (row x) _).trans (by simp [g_inverse_lipschitz, Pi.single_apply, one_apply, eq_comm])
  have j : (J (Fin (g + r)) R).submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) = fromBlocks (J (Fin g) R) 0 0 (fromBlocks 0 (-1) 1 0) := by
    ext ((x | x) | x | x) ((y | y) | y | y) <;> simp [g_inverse_lipschitz, J, one_apply, small_nats_distinct_mod_p, fun a b => (small_nats_distinct_mod_p (g₀ := g) (g₁ := r) a b).symm]
  have block_extract_lower_right : ∀ {p q : Type} (a : p → fin_g_coproduct g ⊕ Fin r ⊕ Fin r) (b : q → fin_g_coproduct g ⊕ Fin r ⊕ Fin r) (A' A : matrix_over (g + r) R),
      A' * u = u * A → (u.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r ∘ a))ᵀ * ((J (Fin (g + r)) R).submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) *
        (A'.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) * u.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r ∘ b))) =
      k • ((J (Fin (g + r)) R).submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) * A.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r ∘ b)).submatrix a id :=
    fun a b A' A e => by
      rw [submatrix_mul_equiv A' u _ (g_inverse_lipschitz g r), submatrix_mul_equiv (J _ R) _ _ (g_inverse_lipschitz g r),
        submatrix_mul_equiv (J _ R) A _ (g_inverse_lipschitz g r), transpose_submatrix, submatrix_mul_equiv uᵀ _ _ (g_inverse_lipschitz g r), e,
        ← mul_assoc, ← mul_assoc, m, smul_mul_assoc]
      rfl
  rw [j] at block_extract_lower_right
  have c0 : ∀ A : matrix_over (g + r) R, ∃ x, A.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) = fromRows (modular_pair_from_lifted_values A) (fromRows (right_block_submatrix A) x) :=
    fun A => ⟨A.submatrix (g_inverse_lipschitz g r ∘ .inr ∘ .inr) (g_inverse_lipschitz g r ∘ .inr ∘ .inr), by ext (x | x | x) y <;> rfl⟩
  have s1 : ∀ {q : Type} (a : Matrix (fin_g_coproduct g) q R) (b : Matrix (Fin r ⊕ Fin r) q R), (fromRows a b).submatrix .inl id = a :=
    fun _ _ => rfl
  have s2 : ∀ {q : Type} (a : Matrix (fin_g_coproduct g) q R) (b c : Matrix (Fin r) q R),
    (fromRows a (fromRows b c)).submatrix (.inr ∘ .inr) id = c := fun _ _ _ => rfl
  have h1 := block_extract_lower_right .inl .inl 1 1 (by simp)
  have h2 := block_extract_lower_right .inl (.inr ∘ .inr) 1 1 (by simp)
  rw [h_scaled_construction, submatrix_one_equiv, show (1 : matrix_over (g + r) R).submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r ∘ .inl) = fromRows 1 0 by
    ext (x | x) y <;> simp [one_apply]] at h1
  rw [h_scaled_construction, u0, submatrix_one_equiv, show (1 : matrix_over (g + r) R).submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r ∘ .inr ∘ .inr) =
    fromRows 0 (fromRows 0 1) by ext (x | x | x) y <;> simp [one_apply]] at h2
  simp only [fromBlocks_mul_fromRows, s1, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, smul_zero, Matrix.mul_neg,
    ← Matrix.mul_assoc] at h1 h2
  obtain ⟨k', hk⟩ : ∃ k' : R, submatrix_top_left_sum_type u * (k' • (-J (Fin g) R * ((submatrix_top_left_sum_type u)ᵀ * J (Fin g) R))) = 1 := by
    rcases isEmpty_or_nonempty (fin_g_coproduct g) with _ | ⟨⟨x⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    have a : k • (J (Fin (g + r)) R * (u' * (-J (Fin (g + r)) R * u'ᵀ))) = 1 := by
      rw [← smul_mul_assoc, ← m, mul_assoc, ← mul_assoc u, i', one_mul, mul_assoc, ← mul_assoc (J _ R), mul_neg, J_squared,
        neg_neg, one_mul, ← transpose_mul, i, transpose_one]
    have b := congrFun (congrFun a (g_inverse_lipschitz g r (.inl x))) (g_inverse_lipschitz g r (.inl x))
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_comm] at b
    exact ⟨_, mul_eq_one_comm.1 (by
      rw [smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul, b, one_smul, neg_mul, J_squared, neg_neg])⟩
  refine ⟨h1, ⟨_, hk⟩, fun A c v X e => ?_⟩
  have e' : reindex_symplectic_extension c v X * u = u * A := by
    rw [← one_mul (reindex_symplectic_extension c v X), ← i', mul_assoc u, e, mul_assoc, mul_assoc, i, mul_one]
  have h3 := block_extract_lower_right .inl (.inr ∘ .inr) _ _ e'
  have h4 := block_extract_lower_right (.inr ∘ .inr) (.inr ∘ .inr) _ _ e'
  obtain ⟨x, hx⟩ := c0 A
  rw [u0, hx, reindex_symplectic_extension, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h3 h4
  rw [h_scaled_construction] at h3
  have fa : ∀ a b c d : neighborhood_structure r R, fromRows a b + fromRows c d = fromRows (a + c) (b + d) := fun _ _ _ _ => by
    ext (x | x) y <;> rfl
  simp only [fromBlocks_mul_fromRows, s1, s2, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, Matrix.mul_neg, Matrix.neg_mul, fromRows_mul, fa,
    transpose_one, Matrix.mul_smul, Matrix.smul_mul, neg_smul, ← Matrix.mul_assoc] at h3 h4
  refine ⟨sub_eq_zero.1 ?_, by clear * - h4; rw [← h4, symplectic_form_pair, smul_add]; module⟩
  clear * - h1 h2 h3 hk
  have z : (submatrix_top_left_sum_type u)ᵀ * J (Fin g) R * (v - c • modular_pair_from_lifted_values u - submatrix_top_left_sum_type u * modular_pair_from_lifted_values A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, ← h3,
      eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h2)]
    module
  rw [← Matrix.one_mul (_ - _), ← hk, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, z]
  simp
end

theorem rational_divisible_by_all_naturals_is_zero {x : ℚ} (h : ∀ N : ℕ, 0 < N → ∃ z : ℤ, x = N * z) : x = 0 := by
  obtain ⟨a, rfl⟩ := h 1 one_pos
  obtain ⟨z, e⟩ := h (a.natAbs + 1) (Nat.succ_pos _)
  have : a = ((a.natAbs + 1 : ℕ) : ℤ) * z := by
    rw [Nat.cast_one, one_mul] at e
    exact Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, Int.cast_natCast, ← e])
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨z, this⟩ (by omega)]
theorem eigenvalue_condition_iff {D : ℕ} {P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ} {w : theta_series_lie_algebra.is_product_function g r ℚ} :
    symplectic_structure D P w ↔ cauchy_approximation (P.map (Int.castRingHom ℚ)) w = (D : ℚ) • w :=
  ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩
theorem idempotent_matrix_eigenvalue {D : ℕ} {P : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ} (h : P * P = (D : ℤ) • P) (w : theta_series_lie_algebra.is_product_function g r ℚ) :
    symplectic_structure D P (cauchy_approximation (P.map (Int.castRingHom ℚ)) w) := eigenvalue_condition_iff.2 (by
  rw [← pair_matrix_linear_map_mul, ← Matrix.map_mul, h, sub_smul_map_commute, subst_scaling, map_natCast])
theorem lift {m n : Type} (N : ℕ) (x : Matrix m n (ZMod N)) : ∃ y : Matrix m n ℤ, y.map (Int.castRingHom (ZMod N)) = x := by
  choose y h using fun i j => ZMod.intCast_surjective (x i j)
  exact ⟨of y, Matrix.ext h⟩
theorem ext_orthogonal_bound (E : Ext) (T : triplet_structure (g + r)) : combined_lie_algebra ⊥ T ≤ theta_series_lie_algebra.minimal_sub_object T := sup_le le_rfl fun A h => by
  obtain ⟨S, y, rfl⟩ := (isunit_equiv_mod_p E).1 h
  rw [(Submodule.mem_bot ℚ).1 y, mk_zero_x E.weight_div_mul_left.1]
  exact zero_mem _

theorem trace_divisibility_and_approximation (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : triplet_structure (g + r)} {u} (mm : compatible_isomorphism_structure σ T T' u) {𝔨 B L} (t : principal_element_conditions 𝔨 B L)
    (ad : theta_series_lie_algebra.good_sequence_properties (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ symplectic_structure D P w) (hP : ∀ N : ℕ, 0 < N → number_theoretic_transfer.p_adic_valuation_bound_spectral_decomposition_core N (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (submatrix_top_left_sum_type (u N)) * P - P' * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (submatrix_top_left_sum_type (u N))))
    (N : ℕ) (triangular_action_conditions : 0 < N) : (∀ χ : neighborhood_structure r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y,
      (N : ℤ) ∣ (χ * symplectic_form_pair (cauchy_approximation P' x) (cauchy_approximation P' y)).trace) ∧ ∃ b n, ∀ c v X, omega_is_good (reindex_symplectic_extension c v X) ∈ combined_lie_algebra ⊥ T' →
      number_theoretic_transfer.p_adic_valuation_bound_spectral_decomposition_core N ((D : ℤ) • (v - c • b) - cauchy_approximation P' (v - c • b)) ∧ ∀ χ : neighborhood_structure r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → (N : ℤ) ∣ (χ * (X + symplectic_form_pair v b - c • n)).trace := by
  obtain ⟨u', matrix_mul_instance_degree_bound, valuation_prime_not_dvd⟩ := ((E.p_adic_main_theorem.2.1 g r).1 σ T T' u mm).1
  obtain ⟨k, -, hk⟩ := mm.mul N triangular_action_conditions
  let φ := Int.castRingHom (ZMod N)
  have dvd_map : ∀ z : ℤ, (N : ℤ) ∣ z ↔ φ z = 0 := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z N).symm
  obtain ⟨h1, ⟨u₁, h2⟩, h3⟩ := congr_pred (u := (u N).map φ) (u' := (u' N).map φ) (k := φ k)
    (by
      have : (_ : matrix_over _ ℤ).map φ = (_ : matrix_over _ ℤ).map φ := poly_q.equiv_mod_iff_map_eq.1 (valuation_prime_not_dvd N triangular_action_conditions)
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at this)
    (fun j => funext fun x => by simp [mm.row, Pi.single_apply]) (by
      have : (_ : matrix_over _ ℤ).map φ = (_ : matrix_over _ ℤ).map φ := poly_q.equiv_mod_iff_map_eq.1 hk
      rwa [Matrix.map_mul, Matrix.map_mul, sub_smul_map_commute, map_J] at this)
  have cm : ∀ w, cauchy_approximation (P'.map φ) (submatrix_top_left_sum_type ((u N).map φ) * w) = submatrix_top_left_sum_type ((u N).map φ) * cauchy_approximation (P.map φ) w := fun w => by
    have : (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (submatrix_top_left_sum_type (u N)) * P).map φ = (P' * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (submatrix_top_left_sum_type (u N))).map φ := Matrix.ext fun i j =>
      sub_eq_zero.1 ((map_sub φ _ _).symm.trans ((dvd_map _).1 (hP N triangular_action_conditions i j)))
    rw [Matrix.map_mul, Matrix.map_mul, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_map _ _ (map_zero φ)] at this
    rw [← closedness_under_twist, ← closedness_under_twist, ← pair_matrix_linear_map_mul, ← pair_matrix_linear_map_mul]
    exact congrArg (cauchy_approximation · w) this.symm
  have twist_unit : ∀ χ X : neighborhood_structure r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → X.map (Int.castRingHom ℚ) ∈ L →
      (χ.map φ * (φ k • X.map φ)).trace = 0 := fun χ X h x => by
    rw [Matrix.mul_smul, trace_smul, ← trace_map_compat, show (χ * X).trace = 0 from
      (Int.cast_eq_zero (α := ℚ) (n := (χ * X).trace)).1 ((trace_map_compat (Int.castRingHom ℚ) χ X).trans (h _ x)),
      map_zero, smul_zero]
  refine ⟨fun χ h x y => (dvd_map _).2 ?_, modular_pair_from_lifted_values (u N), right_block_submatrix (u N) + (right_block_submatrix (u N))ᵀ, fun c v X h => ?_⟩
  · obtain ⟨x', ex⟩ := lift N (u₁ * x.map φ)
    obtain ⟨y', eval_mv_poly_map⟩ := lift N (u₁ * y.map φ)
    rw [trace_map_compat, bilinear_form_map_compat, vec_mat_map_ring_hom, vec_mat_map_ring_hom, ← Matrix.one_mul (x.map φ), ← Matrix.one_mul (y.map φ), ← h2, Matrix.mul_assoc,
      Matrix.mul_assoc, ← ex, ← eval_mv_poly_map, cm, cm, bilinear_form_scaled_by_congruence h1, ← vec_mat_map_ring_hom, ← vec_mat_map_ring_hom, ← bilinear_form_map_compat]
    refine twist_unit χ _ h ?_
    rw [bilinear_form_map_compat, vec_mat_map_ring_hom, vec_mat_map_ring_hom]
    exact t.2.2.2 _ ((hB _).2 (idempotent_matrix_eigenvalue pp _)) _ ((hB _).2 (idempotent_matrix_eigenvalue pp _))
  obtain ⟨A, ⟨hA, -⟩, e⟩ := (E.p_adic_main_theorem.2.2 g r _ _ _ _ ⊥ matrix_mul_instance_degree_bound fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).2 N triangular_action_conditions
    (reindex_symplectic_extension c v X) ⟨h, by
      rw [show omega_is_good (reindex_symplectic_extension c v X) = submodule_of_sub _ 0 _ _ from triple_operation_map_compat (Int.castRingHom ℚ) c v X,
        ((E.weight_div_mul_left.1 g r).1 ℚ _ 0 0 0 0 _ 0 _ 0).2.2.1]
      exact zero_mem _⟩
  obtain ⟨c', -, a, -, w, hw, S, hS, eA⟩ := (mk_iff E t).1
    (((E.weight_div_mul_left.2.2.2.2.1 g r).2.2 T mm.src).2.1 _ ad.2.2 (ext_orthogonal_bound E T hA))
  have e1 : (modular_pair_from_lifted_values A).map (Int.castRingHom ℚ) = w := (congrArg modular_pair_from_lifted_values eA).trans (Matrix.ext fun _ _ => fromBlocks_decomp ..)
  have e2 : (right_block_submatrix A).map (Int.castRingHom ℚ) = S := (congrArg right_block_submatrix eA).trans (Matrix.ext fun _ _ => fromBlocks_decomp ..)
  have g_inverse_lipschitz : cauchy_approximation P (modular_pair_from_lifted_values A) = (D : ℤ) • modular_pair_from_lifted_values A := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    beta_reduce
    rw [vec_mat_map_ring_hom, sub_smul_map_commute, e1, map_natCast]; exact eigenvalue_condition_iff.1 ((hB w).1 hw))
  obtain ⟨r1, r2⟩ := h3 (A.map φ) (φ c) (v.map φ) (X.map φ) (by
    have : (_ : matrix_over _ ℤ).map φ = (_ : matrix_over _ ℤ).map φ := poly_q.equiv_mod_iff_map_eq.1 e
    rwa [Matrix.map_mul, Matrix.map_mul, triple_operation_map_compat] at this)
  have minimum_exponential_sum_implies_zero_derivative : (v - c • modular_pair_from_lifted_values (u N)).map φ = submatrix_top_left_sum_type ((u N).map φ) * (modular_pair_from_lifted_values A).map φ := by
    rw [Matrix.map_sub _ (map_sub φ), sub_smul_map_commute]; exact r1
  refine ⟨fun i j => (dvd_map _).2 (congrFun (congrFun (show Matrix.map _ φ = 0 from ?_) i) j), fun χ h => (dvd_map _).2 ?_⟩
  · rw [Matrix.map_sub _ (map_sub φ), sub_smul_map_commute, vec_mat_map_ring_hom, minimum_exponential_sum_implies_zero_derivative, cm, ← vec_mat_map_ring_hom, g_inverse_lipschitz, sub_smul_map_commute, Matrix.mul_smul, sub_self]
  · rw [trace_map_compat, Matrix.map_sub _ (map_sub φ), Matrix.map_add _ (map_add φ), sub_smul_map_commute, bilinear_form_map_compat,
      Matrix.map_add _ (map_add φ)]
    exact (congrArg (fun x => (χ.map φ * x).trace) r2).trans (twist_unit χ _ h (e2 ▸ hS))
end theta_series_lie_algebra.derivation_eval_structure
