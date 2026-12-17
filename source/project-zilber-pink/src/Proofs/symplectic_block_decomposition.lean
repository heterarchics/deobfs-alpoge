import Proofs.nilpotent_block_matrix_id

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.galois_descent_framework
open Matrix Complex matrix_quadratic_form_bounds Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem tuple_add {R : Type} [Field R] (c c' : R) (a a' : matrix_over g R) (v v' : is_product_function g r R) (S S' : theta_series_lie_algebra.neighborhood_structure r R) :
    submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') :=
  (map_add (tuple_to_linear_map g r R) (c, a, v, S) (c', a', v', S')).symm

theorem block_matrix_congruence {R : Type} [Field R] {c : R} {a a' : matrix_over g R} {v v' : is_product_function g r R} {S S' : theta_series_lie_algebra.neighborhood_structure r R} (h1 : a = a')
    (h2 : v = v') (h3 : S = S') : submodule_of_sub c a v S = submodule_of_sub c a' v' S' := by rw [h1, h2, h3]

theorem symm_matrix_block_decomposition (A : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) (h : A.IsSymm) : multiplicative_map_preserves_nilpotent A =
    submodule_of_sub 0 (multiplicative_map_preserves_nilpotent (A.submatrix (Fin.castAdd r) (Fin.castAdd r))) (fromRows (A.submatrix (Fin.castAdd r) (Fin.natAdd g)) 0)
      (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  refine matrix_ext_on_blocks fun x y => ?_
  rw [block_formula, transpose_fromRows, J, fromCols_mul_fromBlocks]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [multiplicative_map_preserves_nilpotent, g_inverse_lipschitz, h.apply]

theorem bracket_identity (v : is_product_function g r ℝ) (p : Matrix (Fin g) (Fin r) ℝ) :
    make_tuple v (fromRows p 0) = -(pᵀ * v.toRows₂ + v.toRows₂ᵀ * p) := by
  conv_lhs => rw [← fromRows_toRows v]
  simp only [make_tuple, transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp
  abel

def symplectic_block_from_XZ (X Z : Matrix (Fin g) (Fin g) ℝ) : matrix_over g ℝ := fromBlocks (X * Z) (-(X * Z * X)) Z (-(Z * X))
def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (j : matrix_over g ℝ) (v : is_product_function g r ℝ) : matrix_over (g + r) ℝ := submodule_of_sub 0 j (-(j * v)) (-((2 : ℝ)⁻¹ • make_tuple v (j * v)))

theorem embed_block_uniform_bound (g r : ℕ) (B : ℝ) : ∃ C : ℝ, ∀ (X Z : Matrix (Fin g) (Fin g) ℝ) (v : is_product_function g r ℝ), (∀ a b, |X a b| ≤ B) →
    (∀ a b, |Z a b| ≤ B) → (∀ a b, |v a b| ≤ B) → ∀ a b, |approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (symplectic_block_from_XZ X Z) v a b| ≤ C := by
  have c0 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × is_product_function g r ℝ => symplectic_block_from_XZ p.1 p.2.1 :=
    Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c1 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × is_product_function g r ℝ =>
      approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (symplectic_block_from_XZ p.1 p.2.1) p.2.2 := by
    refine (tuple_to_linear_map g r ℝ).continuous_of_finiteDimensional.comp (f := fun p : Matrix (Fin g) (Fin g) ℝ ×
      Matrix (Fin g) (Fin g) ℝ × is_product_function g r ℝ => ((0 : ℝ), symplectic_block_from_XZ p.1 p.2.1, -(symplectic_block_from_XZ p.1 p.2.1 * p.2.2),
        -((2 : ℝ)⁻¹ • make_tuple p.2.2 (symplectic_block_from_XZ p.1 p.2.1 * p.2.2)))) ?_
    unfold make_tuple
    fun_prop
  have k : ∀ {m n : Type}, IsCompact {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} := fun {m n} => by
    have := isCompact_univ_pi fun _ : m => isCompact_univ_pi fun _ : n => isCompact_Icc (a := -B) (b := B)
    have e : {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} =
        (Set.univ.pi fun _ : m => Set.univ.pi fun _ : n => Set.Icc (-B) B : Set (m → n → ℝ)) :=
      Set.ext fun A => ⟨fun h a _ b _ => abs_le.1 (h a b), fun h a b => abs_le.2 (h a trivial b trivial)⟩
    rw [e]
    exact this
  obtain ⟨C, hC⟩ := (k.prod (k.prod k)).bddAbove_image
    (f := fun p => ∑ q : fin_g_coproduct (g + r) × fin_g_coproduct (g + r), |approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (symplectic_block_from_XZ p.1 p.2.1) p.2.2 q.1 q.2|)
    (continuous_finsetSum _ fun q _ => (c1.matrix_elem q.1 q.2).abs).continuousOn
  exact ⟨C, fun X Z v h1 h2 h3 a b => (Finset.single_le_sum (f := fun q : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) =>
    |approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (symplectic_block_from_XZ X Z) v q.1 q.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b))).trans
      (hC ⟨(X, Z, v), ⟨h1, h2, h3⟩, rfl⟩)⟩

theorem t_block_decomposition_identity {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) :
    submodule_of_sub 0 (cast_to_complex (delta_i T)) (-(cast_to_complex (delta_i T) * abs_ev T)) (-(at_5 T).map im - (2 : ℝ)⁻¹ • make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T)) +
      multiplicative_map_preserves_nilpotent (T.map im) = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (symplectic_block_from_XZ ((delta_i T).map re) ((delta_i T).map im)⁻¹) (abs_ev T) := by
  have e1 : symplectic_block_from_XZ ((delta_i T).map re) ((delta_i T).map im)⁻¹ = cast_to_complex (delta_i T) + multiplicative_map_preserves_nilpotent ((delta_i T).map im) := by
    simp [symplectic_block_from_XZ, cast_to_complex, multiplicative_map_preserves_nilpotent, fromBlocks_add]
  have e2 : multiplicative_map_preserves_nilpotent ((delta_i T).map im) * abs_ev T = -fromRows ((twist_unit T).map im) 0 := by
    rw [multiplicative_map_preserves_nilpotent, abs_ev, fromBlocks_mul_fromRows, fromRows_neg]
    simp [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (show ((delta_i T).map im).PosDef from h.2.2).isUnit)]
  rw [symm_matrix_block_decomposition _ (h.1.map _), e1, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, Matrix.add_mul, e2, tuple_add, add_zero]
  refine block_matrix_congruence rfl ?_ ?_
  · show _ + fromRows ((twist_unit T).map im) 0 = -(_ + -_)
    abel
  · have g_inverse_lipschitz : make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T + -fromRows ((twist_unit T).map im) 0) =
        make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T) - make_tuple (abs_ev T) (fromRows ((twist_unit T).map im) 0) := by
      rw [← sub_eq_add_neg]
      exact map_sub (bilinear_form_from_column g r ℝ (abs_ev T)) _ _
    show _ - _ + _ = -((2 : ℝ)⁻¹ • make_tuple _ _)
    rw [g_inverse_lipschitz, bracket_identity]
    ext i j
    simp [at_5, real_cast_bound_at_level, Matrix.mul_apply]
    ring

theorem map_additive_real (p q : is_product_function g r ℝ) : real_cast_bound_at_level (make_tuple p q) = make_tuple (real_cast_bound_at_level p) (real_cast_bound_at_level q) := by
  have left_kernel_of_one_minus_eps : real_cast_bound_at_level (J (Fin g) ℝ) = J (Fin g) ℂ := map_j_ideal ofRealHom
  have hs : ∀ A B : theta_series_lie_algebra.neighborhood_structure r ℝ, real_cast_bound_at_level (A - B) = real_cast_bound_at_level A - real_cast_bound_at_level B := fun A B => by ext; simp [real_cast_bound_at_level]
  simp only [make_tuple, hs, complexify_preserves_matrix_mul, left_kernel_of_one_minus_eps]
  rfl

theorem Z_satisfies_relation (l1 : inverse_sq_list) (m1 : seminorm_axioms) (galois_division_valuation : complex_conjugation_axioms) (𝔥 : Lie (g + r)) {T : triplet_structure (g + r)} (h : theta_series_lie_algebra.good_sequence_properties 𝔥 T) :
    real_cast_bound_at_level (submodule_of_sub 0 (cast_to_complex (delta_i T)) (-(cast_to_complex (delta_i T) * abs_ev T))
      (-(at_5 T).map im - (2 : ℝ)⁻¹ • make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T))) ∈ theta_series_lie_algebra.cons_bit 𝔥 := by
  obtain ⟨a1, hp, a3⟩ := h
  have sp : real_cast_bound_at_level (cast_to_complex (delta_i T)) ∈ symm_submodule g := antisymmetric_map ofRealHom ((l1 g).1 (delta_i T) a1.2).2.1
  rw [(galois_division_valuation g r T a1).2.2.1] at a3
  have prime_bound : bilinear_form_from_column g r ℂ (real_cast_bound_at_level (abs_ev T)) (real_cast_bound_at_level (cast_to_complex (delta_i T) * abs_ev T)) = real_cast_bound_at_level (make_tuple (abs_ev T) (cast_to_complex (delta_i T) * abs_ev T)) :=
    (map_additive_real _ _).symm
  have successor_index_selector := complexify_preserves_matrix_mul (cast_to_complex (delta_i T)) (abs_ev T)
  generalize cast_to_complex (delta_i T) * abs_ev T = w at *
  generalize make_tuple (abs_ev T) w = β at *
  have ackermann_bound_by_A : tuple_to_linear_map g r ℂ (I, real_cast_bound_at_level (cast_to_complex (delta_i T)), I • real_cast_bound_at_level (abs_ev T) - real_cast_bound_at_level w, (2 * I) • at_5 T - (2 : ℂ)⁻¹ • real_cast_bound_at_level β) ∈ theta_series_lie_algebra.cons_bit 𝔥 := a3
  have hcj : ∀ c a b S, matrix_conjugate (tuple_to_linear_map g r ℂ (c, a, b, S)) = tuple_to_linear_map g r ℂ (starRingEnd ℂ c, matrix_conjugate a, matrix_conjugate b, matrix_conjugate S) :=
    (lie_representation_data m1 𝔥 hp).conj
  have commutator_in_r : ∀ c a b S c' a' b' S', a ∈ symm_submodule g → a' ∈ symm_submodule g → ad (tuple_to_linear_map g r ℂ (c, a, b, S)) (tuple_to_linear_map g r ℂ (c', a', b', S')) =
      tuple_to_linear_map g r ℂ (0, ad a a', a * b' - a' * b + c' • b - c • b', bilinear_form_from_column g r ℂ b b' + (2 * c') • S - (2 * c) • S') :=
    (lie_representation_data m1 𝔥 hp).commutator_x
  have a_le_t_minus_invR_times_J_with_Q : matrix_conjugate _ ∈ theta_series_lie_algebra.cons_bit 𝔥 := lie_submodule_idempotent 𝔥 ackermann_bound_by_A
  rw [hcj] at a_le_t_minus_invR_times_J_with_Q
  have R : tuple_to_linear_map g r ℂ (0, real_cast_bound_at_level (cast_to_complex (delta_i T)), -real_cast_bound_at_level w, -(2 : ℂ) • real_cast_bound_at_level ((at_5 T).map im) - (2 : ℂ)⁻¹ • real_cast_bound_at_level β) ∈ theta_series_lie_algebra.cons_bit 𝔥 := by
    convert (theta_series_lie_algebra.cons_bit 𝔥).smul_mem (2 : ℂ)⁻¹ (add_mem ackermann_bound_by_A a_le_t_minus_invR_times_J_with_Q) using 1
    rw [← map_add, ← map_smul]
    refine congrArg _ (Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [real_cast_bound_at_level, matrix_conjugate] <;> ring
  have W : tuple_to_linear_map g r ℂ (1, 0, real_cast_bound_at_level (abs_ev T), at_5 T + matrix_conjugate (at_5 T)) ∈ theta_series_lie_algebra.cons_bit 𝔥 := by
    convert (theta_series_lie_algebra.cons_bit 𝔥).smul_mem (-(2⁻¹ * I)) (sub_mem ackermann_bound_by_A a_le_t_minus_invR_times_J_with_Q) using 1
    rw [← map_sub, ← map_smul]
    refine congrArg _ (Prod.ext (by apply Complex.ext <;> simp; norm_num) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [real_cast_bound_at_level, matrix_conjugate] <;> ring
  have U := bilinear_on_spans 𝔥 _ W _ R
  rw [commutator_in_r _ _ _ _ _ _ _ _ (zero_mem _) sp, map_neg, prime_bound, ← successor_index_selector] at U
  convert add_mem R ((theta_series_lie_algebra.cons_bit 𝔥).smul_mem (4 : ℂ)⁻¹ U) using 1
  rw [← map_smul, ← map_add]
  refine (map_ring_hom_special_eigenspace_transform_2 ofRealHom _ _ _ _).trans ?_
  show tuple_to_linear_map g r ℂ (ofRealHom 0, real_cast_bound_at_level (cast_to_complex (delta_i T)), real_cast_bound_at_level (-w), real_cast_bound_at_level (-(at_5 T).map im - (2 : ℝ)⁻¹ • β)) = _
  refine congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [ad_map_apply]) (Prod.ext ?_ ?_)))
  · ext
    simp [real_cast_bound_at_level]
  · ext
    simp [real_cast_bound_at_level]
    ring

theorem kernel_rank_uniqueness_from_axioms (l1 : inverse_sq_list) (m_divisible_by_three : pade_approximation_main) (lie_algebra_decomp : axiom_dimension_formula) (m1 : seminorm_axioms) (galois_division_valuation : complex_conjugation_axioms) (pair_descent : orbit_topology_axioms) : kernel_rank_uniqueness := by
  refine fun g r => ⟨fun 𝔥 T₀ h₀ => ⟨dominance_characterization l1 m_divisible_by_three lie_algebra_decomp m1 galois_division_valuation pair_descent 𝔥 T₀ h₀, fun T Δ h => ?_, ?_, fun Δ => ?_⟩,
    fun c hc => ?_⟩
  · have a := shift _ (bilinear_on_spans 𝔥) T Δ h
    have b := shift _ (bilinear_on_spans 𝔥) (T + Δ) (-Δ) (by rw [exp_neg_2]; exact neg_mem h)
    rw [add_neg_cancel_right] at b
    exact ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩
  · rw [(complex_structure_identities galois_division_valuation h₀.1).2.1, Matrix.smul_mul, matrix_product_nilpotent, smul_zero]
  · rw [(complex_structure_identities galois_division_valuation h₀.1).2.1, Matrix.mul_assoc, (complex_structure_identities galois_division_valuation h₀.1).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, tau_matrix, extract_row_from_torus, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.mul_one]
    module
  obtain ⟨C, hC⟩ := embed_block_uniform_bound g r (max 1 (1 / (c * c)))
  refine ⟨1 + g * (1 + g) + g + C, fun 𝔥 T hT h => ⟨_, (theta_series_lie_algebra.cons_bit 𝔥).smul_mem (-I) (Z_satisfies_relation l1 m1 galois_division_valuation 𝔥 h), fun i j => ?_⟩⟩
  obtain ⟨-, k_leq_R_bound, -, block_matrix_assembly, le_two_pow_T⟩ := hT.2.1
  obtain ⟨Z, integer_matrix_one, -, power_p_minus_one_in_closure⟩ := matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry.det_norm_mul_vec_bound ((delta_i T).map im) (c * c) (mul_pos hc hc) fun m => le_trans (by
    rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (k_leq_R_bound a) (sq_nonneg _)) hc.le) (block_matrix_assembly m)
  have k := hC ((delta_i T).map re) Z (abs_ev T) (fun a b => le_max_of_le_left ((le_two_pow_T a b).trans (by norm_num)))
    (fun a b => le_max_of_le_right (power_p_minus_one_in_closure a b)) (fun a b => le_max_of_le_left (hT.2.2.1 a b)) i j
  rw [← inv_eq_right_inv integer_matrix_one, ← t_block_decomposition_identity h.1] at k
  generalize submodule_of_sub 0 (cast_to_complex (delta_i T)) _ _ = E at k ⊢
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (le_trans (le_of_eq ?_) k))
  · have := (bounded_element_subalgebra_membership hT).re
    have p : (0 : ℝ) ≤ 1 + g * (1 + g) + g := by positivity
    rcases i with i | i <;> rcases j with j | j <;> simp [real_cast_bound_at_level, this, p]
  · rcases i with i | i <;> rcases j with j | j <;> simp [real_cast_bound_at_level, multiplicative_map_preserves_nilpotent, add_comm]

end theta_series_lie_algebra.galois_descent_framework
