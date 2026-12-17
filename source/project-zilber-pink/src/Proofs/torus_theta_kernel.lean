import Proofs.matrix_lattice_congruence
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J₀ J' : Matrix ι ι ℝ} {Θ tiling_type : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ}

abbrev index_type_sum_torus_fourier_theta_series (ι ρ : Type) := ι ⊕ (ρ ⊕ ρ)
abbrev block_matrix_type (ι ρ R : Type) := Matrix (index_type_sum_torus_fourier_theta_series ι ρ) (index_type_sum_torus_fourier_theta_series ι ρ) R
def operator_trace_invariance {R : Type} [CommRing R] (ρ : Type) [DecidableEq ρ] (Ω : Matrix ι ι R) : block_matrix_type ι ρ R :=
  fromBlocks Ω 0 0 (fromBlocks 0 (-1) 1 0)
def general_block_matrix {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    block_matrix_type ι ρ R := fromBlocks a (fromCols 0 b) (fromRows q 0) (fromBlocks (k • 1) c 0 1)
abbrev vector_extension_sum_elim {ι ρ R : Type} (x : ι → R) (t n : ρ → R) : index_type_sum_torus_fourier_theta_series ι ρ → R := Sum.elim x (Sum.elim t n)
def separable_element (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (v : Matrix ι ρ ℂ) (s : Matrix ρ ρ ℂ) (y : index_type_sum_torus_fourier_theta_series ι ρ → ℂ) : ℂ :=
  L Ω (y ∘ .inl) Θ (v *ᵥ (-(y ∘ .inr ∘ .inr))) *
    ex ((-(y ∘ .inr ∘ .inr)) ⬝ᵥ (s *ᵥ (-(y ∘ .inr ∘ .inr)) + y ∘ .inr ∘ .inl) / 2)
omit [DecidableEq ρ] in
theorem gaussian_kernel_substitution (x : ι → ℂ) (t m : ρ → ℂ) :
    separable_element Ω Θ v s (vector_extension_sum_elim x t (-m)) = L Ω x Θ (v *ᵥ m) * ex (m ⬝ᵥ (s *ᵥ m + t) / 2) := by
  have : -((vector_extension_sum_elim x t (-m)) ∘ Sum.inr ∘ Sum.inr) = m := neg_neg m
  rw [separable_element, this]; rfl
theorem surjectivity_of_torus_fourier_theta_series {ι ρ : Type} (y : index_type_sum_torus_fourier_theta_series ι ρ → ℂ) : ∃ x t m, y = vector_extension_sum_elim x t (-m) :=
  ⟨y ∘ .inl, y ∘ .inr ∘ .inl, -(y ∘ .inr ∘ .inr), by ext (i | i | i) <;> simp⟩
theorem integrality_of {ι ρ : Type} {c : ℂ} {x : ι → ℂ} {t m : ρ → ℂ} :
    c • vector_extension_sum_elim x t (-m) ∈ three_way_index_sum_type (index_type_sum_torus_fourier_theta_series ι ρ) ↔ c • x ∈ three_way_index_sum_type ι ∧ c • t ∈ three_way_index_sum_type ρ ∧ c • m ∈ three_way_index_sum_type ρ := by
  refine ⟨fun ⟨a, h⟩ => ⟨⟨a ∘ .inl, funext fun i => congrFun h (.inl i)⟩, ⟨a ∘ .inr ∘ .inl,
    funext fun i => congrFun h (.inr (.inl i))⟩, neg_mem_iff.1 ⟨a ∘ .inr ∘ .inr, funext fun i =>
      (congrFun h (.inr (.inr i))).trans (by simp)⟩⟩, fun ⟨⟨a, h⟩, ⟨b, h'⟩, h''⟩ => ?_⟩
  obtain ⟨d, h''⟩ := neg_mem h''
  refine ⟨vector_extension_sum_elim a b d, ?_⟩
  ext (i | i | i)
  exacts [congrFun h i, congrFun h' i, (congrFun h'' i).trans (by simp)]
omit [DecidableEq ι] in
theorem block_matrix_action_on {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) (x : ι → R) (t m : ρ → R) :
    general_block_matrix a b q k c *ᵥ vector_extension_sum_elim x t (-m) = vector_extension_sum_elim (a *ᵥ x - b *ᵥ m) (q *ᵥ x + k • t - c *ᵥ m) (-m) := by
  simp [general_block_matrix, fromBlocks_mulVec, smul_mulVec, mulVec_neg, sub_eq_add_neg, ← Sum.elim_add_add, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem block_matrix_map_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) (b : Matrix ι ρ R)
    (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    (general_block_matrix a b q k c).map f = general_block_matrix (a.map f) (b.map f) (q.map f) (f k) (c.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [general_block_matrix, one_apply, apply_ite f]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem map_ring_hom_torus_fourier_theta_series {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) :
    (operator_trace_invariance ρ a).map f = operator_trace_invariance ρ (a.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [operator_trace_invariance, one_apply, apply_ite f]
theorem complex_structure_matrix.positive_definite_preserved_by (F : complex_structure_matrix Ω) : complex_structure_matrix (operator_trace_invariance ρ Ω) :=
  ⟨by simp [operator_trace_invariance, fromBlocks_transpose, F.ad_L_anticommutes_with, fromBlocks_neg], by
    rw [← fromBlocks_one, ← fromBlocks_one (l := ρ), fromBlocks_neg, fromBlocks_neg]
    simp [operator_trace_invariance, fromBlocks_multiply, F.sq]⟩
theorem bilinear_form_identity_torus_fourier_theta_series_2 (b : Matrix ι ρ ℂ) (a : Matrix ι ι ℂ) (m : ρ → ℂ) (x : ι → ℂ) :
    m ⬝ᵥ (bᵀ * map_ofReal_formula Ω * a) *ᵥ x = alternating_bilinear_form_siegel_parabolic_covering Ω (b *ᵥ m) (a *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, alternating_bilinear_form_siegel_parabolic_covering]
theorem gaussian_kernel_block_transform (F : complex_structure_matrix Ω) (a : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (k : ℂ) (c : Matrix ρ ρ ℂ) (x : ι → ℂ) (t m : ρ → ℂ) :
    separable_element Ω Θ v s (general_block_matrix a b (-(bᵀ * map_ofReal_formula Ω * a)) k c *ᵥ vector_extension_sum_elim x t (-m)) = L Ω (a *ᵥ x) Θ ((v - b) *ᵥ m) *
      (ex ((m ⬝ᵥ (s - c) *ᵥ m + alternating_bilinear_form_siegel_parabolic_covering Ω (b *ᵥ m) (v *ᵥ m)) / 2) * ex (k * (m ⬝ᵥ t) / 2)) := by
  rw [block_matrix_action_on, gaussian_kernel_substitution, L_apply_x, L_apply_x, sub_mulVec, sub_add_eq_add_sub, add_sub_assoc (v *ᵥ m), mul_right_comm, mul_right_comm _ (Θ _),
    ← exp_addition_formula, ← exp_addition_formula, ← exp_addition_formula]
  congr 2
  have := F.special_perm_commutes_with_product (b *ᵥ m) (a *ᵥ x)
  simp only [neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, bilinear_form_identity_torus_fourier_theta_series_2, dotProduct_smul, smul_eq_mul, sub_mulVec]
  simp only [alternating_bilinear_form_siegel_parabolic_covering, mulVec_sub, sub_dotProduct, dotProduct_sub] at this ⊢
  linear_combination (-1 / 2) * this
def multilinear_decomposition_property {R : Type} [CommRing R] (U : block_matrix_type ι ρ R) : Prop := ∀ j, U (.inr (.inr j)) = Pi.single (.inr (.inr j)) 1
omit [Fintype ι] [Fintype ρ] in
theorem block_matrix_is_identity_on_rho {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) : multilinear_decomposition_property (general_block_matrix a b q k c) := fun j => by
  ext (i | i | i) <;> simp [general_block_matrix, one_apply, Pi.single_apply, eq_comm]
theorem multilinear_decomposition_property.fin_enum_to_poly_ring {U : block_matrix_type ι ρ ℤ} (h : multilinear_decomposition_property U) (y : index_type_sum_torus_fourier_theta_series ι ρ → ℂ) (j : ρ) : (map_ofReal_formula U *ᵥ y) (.inr (.inr j)) = y (.inr (.inr j)) := by
  simp [mulVec, dotProduct, int_matrix_to_complex_entry, h j, Pi.single_apply]
theorem multilinear_decomposition_property.mul {R : Type} [CommRing R] {U : block_matrix_type ι ρ R} (h : multilinear_decomposition_property U) (V : block_matrix_type ι ρ R) (j : ρ) :
    (U * V) (.inr (.inr j)) = V (.inr (.inr j)) := by
  ext a; simp [mul_apply, h j, Pi.single_apply]
omit [Fintype ι] [Fintype ρ] in
theorem multilinear_decomposition_property.map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {U : block_matrix_type ι ρ R} (h : multilinear_decomposition_property U) : multilinear_decomposition_property (U.map f) :=
  fun j => by ext a; simp [h j, Pi.single_apply, apply_ite f]
theorem gaussian_kernel_periodic_shift (D : theta_structure_torus_fourier_theta_series Ω χ J₀ Θ) {N : ℕ} {y w : index_type_sum_torus_fourier_theta_series ι ρ → ℂ} (hy : (N : ℂ) • y ∈ three_way_index_sum_type _) (hw : w ∈ three_way_index_sum_type _)
    (h0 : ∀ j, ((2 * N : ℂ) • w) (.inr (.inr j)) = 0) : separable_element Ω Θ v s (y + (2 * N : ℂ) • w) = separable_element Ω Θ v s y := by
  obtain ⟨x, t, m, rfl⟩ := surjectivity_of_torus_fourier_theta_series y
  obtain ⟨x', t', m', rfl⟩ := surjectivity_of_torus_fourier_theta_series w
  rw [← one_smul ℂ (vector_extension_sum_elim _ _ _), integrality_of, one_smul, one_smul] at hw
  obtain ⟨a, -, c⟩ := integrality_of.1 hy
  obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued 1 c hw.2.1
  have : vector_extension_sum_elim x t (-m) + (2 * N : ℂ) • vector_extension_sum_elim x' t' (-m') = vector_extension_sum_elim (x + (2 * N : ℂ) • x') (t + (2 * N : ℂ) • t') (-m) := by
    ext (i | i | i)
    exacts [rfl, rfl, by rw [Pi.add_apply, h0, add_zero]; rfl]
  rw [this, gaussian_kernel_substitution, gaussian_kernel_substitution, D.l_function_periodic_even a hw.1]
  congr 1; refine ex_periodic_mod_two n ?_
  simp only [alternating_bilinear_form_siegel_parabolic_covering, map_one, one_mulVec, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at hn ⊢
  linear_combination hn
theorem theta_equality_under_congruence (D : theta_structure_torus_fourier_theta_series Ω χ J₀ Θ) {N K : ℕ} {X Y : block_matrix_type ι ρ ℤ} (hX : multilinear_decomposition_property X) (hY : multilinear_decomposition_property Y) (h : congruent_mod_n K X Y) (hd : 2 * N ^ 2 ∣ K)
    {y : index_type_sum_torus_fourier_theta_series ι ρ → ℂ} (hy : (N : ℂ) • y ∈ three_way_index_sum_type _) : separable_element Ω Θ v s (map_ofReal_formula X *ᵥ y) = separable_element Ω Θ v s (map_ofReal_formula Y *ᵥ y) := by
  obtain ⟨w, hw, e⟩ := h.congruent_mod_implies_quadratic_form_approx_2N hd hy
  rw [e, gaussian_kernel_periodic_shift D (scalar_matrix_commute_lattice Y hy) hw fun j => ?_]
  have := congrFun e (.inr (.inr j))
  rwa [Pi.add_apply, hX.fin_enum_to_poly_ring, hY.fin_enum_to_poly_ring, left_eq_add] at this
def matrix_offdiag_left {ι ρ R : Type} (U : block_matrix_type ι ρ R) : Matrix ι ρ R := U.submatrix .inl (.inr ∘ .inr)
def matrix_offdiag_right {ι ρ R : Type} (U : block_matrix_type ι ρ R) : Matrix ρ ρ R := U.submatrix (.inr ∘ .inl) (.inr ∘ .inr)
omit [DecidableEq ι] in
theorem block_matrix_congruence_iff {R : Type} [CommRing R] (O a : Matrix ι ι R) (p b : Matrix ι ρ R) (q : Matrix ρ ι R) (t c : Matrix ρ ρ R)
    (k : R) : (fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1))ᵀ * operator_trace_invariance ρ O *
      fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1) = k • operator_trace_invariance ρ O ↔
    aᵀ * O * a = k • O ∧ (aᵀ * O * p = 0 ∧ aᵀ * O * b - qᵀ = 0) ∧ (pᵀ * O * a = 0 ∧ bᵀ * O * a + q = 0) ∧
      (pᵀ * O * p = 0 ∧ pᵀ * O * b - tᵀ = -(k • 1)) ∧ bᵀ * O * p + t = k • 1 ∧ bᵀ * O * b + (c - cᵀ) = 0 := by
  simp [← Matrix.ext_iff, operator_trace_invariance, mul_apply, one_apply, forall_and, sub_eq_add_neg, and_assoc, apply_ite (Neg.neg : R → R)]
  tauto
theorem product_sum_eval {R : Type} [CommRing R] {O : Matrix ι ι R} (hO : O * O = -1) {U : block_matrix_type ι ρ R} (h : multilinear_decomposition_property U) {k k' : R}
    (hk : k' * k = 1) (e : Uᵀ * operator_trace_invariance ρ O * U = k • operator_trace_invariance ρ O) :
    U = general_block_matrix U.toBlocks₁₁ (matrix_offdiag_left U) (-((matrix_offdiag_left U)ᵀ * O * U.toBlocks₁₁)) k (matrix_offdiag_right U) ∧
      U.toBlocks₁₁ᵀ * O * U.toBlocks₁₁ = k • O ∧ matrix_offdiag_right U - (matrix_offdiag_right U)ᵀ = -((matrix_offdiag_left U)ᵀ * O * matrix_offdiag_left U) := by
  have h1 : U = fromBlocks U.toBlocks₁₁ (fromCols (U.submatrix .inl (.inr ∘ .inl)) (matrix_offdiag_left U))
      (fromRows (U.submatrix (.inr ∘ .inl) .inl) 0) (fromBlocks (U.submatrix (.inr ∘ .inl) (.inr ∘ .inl)) (matrix_offdiag_right U) 0 1) := by
    ext (i | i | i) (j | j | j) <;> first | rfl | simp [h i, one_apply, Pi.single_apply, eq_comm]
  rw [h1, block_matrix_congruence_iff] at e
  obtain ⟨e1, ⟨e2, -⟩, ⟨-, g_inverse_lipschitz⟩, -, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := e
  have i_two_ge_one : (U.toBlocks₁₁ * ((-k') • O)) * (U.toBlocks₁₁ᵀ * O) = 1 := mul_eq_one_comm.1 (by
    rw [← mul_assoc, e1, smul_mul_assoc, mul_smul_comm, hO, smul_smul]; simp [mul_comm k, hk])
  have p0 : U.submatrix .inl (.inr ∘ .inl) = 0 := by rw [← Matrix.one_mul (U.submatrix _ _), ← i_two_ge_one, Matrix.mul_assoc, e2]; simp
  rw [p0, Matrix.mul_zero, zero_add] at eventually_property_c_at_top
  refine ⟨?_, e1, eq_neg_of_add_eq_zero_right bounded_height_and_index_main_implication⟩
  rw [general_block_matrix, ← eventually_property_c_at_top, ← p0, ← eq_neg_of_add_eq_zero_right g_inverse_lipschitz]; exact h1
theorem sigma_exponent_inner_product {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K)) {m t : ρ → ℂ}
    (hm : (N : ℂ) • m ∈ three_way_index_sum_type ρ) (ht : (N : ℂ) • t ∈ three_way_index_sum_type ρ) : σ (ex (m ⬝ᵥ t / 2)) = ex (k * (m ⬝ᵥ t) / 2) := by
  obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued 1 hm ht
  obtain ⟨c, hc⟩ := hd
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hc' : (K : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right, alternating_bilinear_form_siegel_parabolic_covering, map_one, one_mulVec] at hn
  have h1 : m ⬝ᵥ t / 2 = (n * c : ℤ) * (1 / K : ℂ) := by push_cast; field_simp; rw [hc', ← hn]; ring
  rw [mul_div_assoc, h1, ring_aut_integer_multiple_exponent h]; congr 1; ring
theorem inverse_mod_n_product {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : (k' : ZMod N) * k = 1 := by
  have := ring_aut_integer_multiple_exponent h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  have := exp_rational_eq_implies_zmod_eq hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
  push_cast at this; exact this.symm
theorem sigma_exponent_divisibility {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  convert ring_aut_integer_multiple_exponent h e using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem congruence_iff_mod_reduction {a b : Type} {N : ℕ} {X Y : Matrix a b ℤ} :
    matrices_congruent_mod_n N X Y ↔ X.map (Int.castRingHom (ZMod N)) = Y.map (Int.castRingHom (ZMod N)) := by
  simp only [matrices_congruent_mod_n, ← Matrix.ext_iff, map_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero, eq_intCast]
theorem reduce_mod_n_eq_map (N : ℕ) (X : Matrix ι ι ℤ) : t_pow_r_eq N X = X.map (Int.castRingHom (ZMod N)) := rfl
theorem neg_product_map_commutes {a b c d R : Type} [Fintype b] [Fintype c] [CommRing R] (f : ℤ →+* R) (X : Matrix b a ℤ) (Y : Matrix b c ℤ)
    (Z : Matrix c d ℤ) : (-(Xᵀ * Y * Z)).map f = -((X.map f)ᵀ * Y.map f * Z.map f) := by
  ext; simp [mul_apply]
def projective_three_points (Ω a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) : block_matrix_type ι ρ ℤ := general_block_matrix a b (-(bᵀ * Ω * a)) k c
theorem symplectic_matrix_reduction_commutes (a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) :
    map_ofReal_formula (projective_three_points Ω a b k c) = general_block_matrix (map_ofReal_formula a) (lifting_with_ring_hom b) (-((lifting_with_ring_hom b)ᵀ * map_ofReal_formula Ω * map_ofReal_formula a)) k (lifting_with_ring_hom c) :=
  (block_matrix_map_ring_hom (Int.castRingHom ℂ) _ _ _ _ _).trans (by rw [neg_product_map_commutes]; rfl)
theorem theta_transformation_lattice_sum (F : complex_structure_matrix Ω) {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K))
    {a : Matrix ι ι ℤ} {b : Matrix ι ρ ℤ} {c : Matrix ρ ρ ℤ} {x : ι → ℂ} {t m : ρ → ℂ} (hm : (N : ℂ) • m ∈ three_way_index_sum_type ρ)
    (ht : (N : ℂ) • t ∈ three_way_index_sum_type ρ) : σ (separable_element Ω Θ v s (vector_extension_sum_elim x t (-m))) = κ * separable_element Ω tiling_type v' s' (map_ofReal_formula (projective_three_points Ω a b k c) *ᵥ vector_extension_sum_elim x t (-m)) ↔
      σ (L Ω x Θ (v *ᵥ m)) = κ * ex ((m ⬝ᵥ (s' - lifting_with_ring_hom c) *ᵥ m + alternating_bilinear_form_siegel_parabolic_covering Ω (lifting_with_ring_hom b *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)) *
        L Ω (map_ofReal_formula a *ᵥ x) tiling_type ((v' - lifting_with_ring_hom b) *ᵥ m) := by
  rw [symplectic_matrix_reduction_commutes, gaussian_kernel_block_transform F, gaussian_kernel_substitution, dotProduct_add, add_div, exp_addition_formula, map_mul, map_mul, sigma_exponent_inner_product hK hd h hm ht, ← mul_assoc,
    ← mul_assoc _ (ex _), ← mul_assoc κ, mul_left_inj' (complex_exp_ne_zero_torus_fourier_theta_series _), div_mul_eq_mul_div,
    eq_div_iff ((map_ne_zero σ).2 (complex_exp_ne_zero_torus_fourier_theta_series _)), mul_assoc κ, mul_comm (ex _)]

structure symplectic_family_condition (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ tiling_type : (ι → ℂ) → ℂ) (v v' : Matrix ι ρ ℂ) (s s' : Matrix ρ ρ ℂ)
    (U : ℕ → block_matrix_type ι ρ ℤ) : Prop where
  am : spectral_data_structure_torus_fourier_theta_series (operator_trace_invariance ρ Ω) σ (separable_element Ω Θ v s) (separable_element Ω tiling_type v' s') U
  row : ∀ N, multilinear_decomposition_property (U N)
variable {U : ℕ → block_matrix_type ι ρ ℤ}
theorem symplectic_family_condition.product_sum_eval (M : symplectic_family_condition Ω σ Θ tiling_type v v' s s' U) (F : complex_structure_matrix Ω) {K : ℕ} (hK : 0 < K) : ∃ k : ℤ, σ (ex (1 / K)) = ex (k / K) ∧
    congruent_mod_n K (U K) (projective_three_points Ω (U K).toBlocks₁₁ (matrix_offdiag_left (U K)) k (matrix_offdiag_right (U K))) ∧ congruent_mod_n K ((U K).toBlocks₁₁ᵀ * Ω * (U K).toBlocks₁₁) (k • Ω) ∧
    matrices_congruent_mod_n K (matrix_offdiag_right (U K) - (matrix_offdiag_right (U K))ᵀ) (-((matrix_offdiag_left (U K))ᵀ * Ω * matrix_offdiag_left (U K))) := by
  obtain ⟨k, h1, h2⟩ := M.am.mul K hK
  obtain ⟨k', h3⟩ := ring_aut_maps_rational_exponent σ.symm hK
  rw [zmod_matrix_equiv_iff, map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul, reduce_mod_n_eq_map K (operator_trace_invariance _ _), map_ring_hom_torus_fourier_theta_series] at h2
  obtain ⟨a, b, c⟩ := torus_fourier_theta_series.product_sum_eval (by rw [← reduce_mod_n_eq_map, ← map_mul, F.sq]; simp) ((M.row K).map _) (inverse_mod_n_product hK h1 h3) h2
  refine ⟨k, h1, zmod_matrix_equiv_iff.2 ?_, zmod_matrix_equiv_iff.2 ?_, congruence_iff_mod_reduction.2 ?_⟩
  · rw [projective_three_points, reduce_mod_n_eq_map K (general_block_matrix _ _ _ _ _), block_matrix_map_ring_hom, neg_product_map_commutes]; exact a
  · rw [map_mul, map_mul, int_matrix_to_zmod_smul]; exact b
  · rw [neg_product_map_commutes, Matrix.map_sub _ (map_sub _)]; exact c
theorem symplectic_family_condition.homogenize_with_none (M : symplectic_family_condition Ω σ Θ tiling_type v v' s s' U) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (V : Val σ (separable_element Ω Θ v s) (separable_element Ω tiling_type v' s') U κ) :
    Val σ Θ tiling_type (fun N => (U N).toBlocks₁₁) κ ∧ spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type (fun N => (U N).toBlocks₁₁) ∧
      approximation_condition_torus_fourier_theta_series Ω σ Θ tiling_type (fun N => (U N).toBlocks₁₁) κ v v' s s' (fun N => matrix_offdiag_left (U N)) fun N => matrix_offdiag_right (U N) := by
  have z : ∀ c : ℂ, c • (0 : ρ → ℂ) ∈ three_way_index_sum_type ρ := fun c => by simpa using zero_mem (three_way_index_sum_type ρ)
  have a : ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ x m, (N : ℂ) • x ∈ three_way_index_sum_type ι → (N : ℂ) • m ∈ three_way_index_sum_type ρ → _ := fun N K hK hd x m hx hm =>
    (theta_transformation_lattice_sum D'.form hK hd (M.product_sum_eval D'.form hK).choose_spec.1 hm (z _)).1 ((V.2 N K hK hd _ (integrality_of.2 ⟨hx, z _, hm⟩)).trans
      (congrArg _ (theta_equality_under_congruence D' (M.row K) (block_matrix_is_identity_on_rho _ _ _ _ _) (M.product_sum_eval D'.form hK).choose_spec.2.1 hd (integrality_of.2 ⟨hx, z _, hm⟩))))
  have b : Val σ Θ tiling_type (fun N => (U N).toBlocks₁₁) κ := ⟨V.1, fun N K hK hd x hx => by
    simpa [L_apply_x, sesquilinear_form_zero_right, complex_exponential_at_zero_equals_one] using a N K hK hd x 0 hx (z _)⟩
  have c : ∀ N N', 0 < N' → N ∣ N' → congruent_mod_n N (U N).toBlocks₁₁ (U N').toBlocks₁₁ := fun N N' p q i j =>
    M.am.galois_equivariant_pair_implies_approx_sequence N N' p q (.inl i) (.inl j)
  exact ⟨b, ⟨c, fun K hK => let ⟨k, p, _, q, _⟩ := M.product_sum_eval D'.form hK; ⟨k, p, q⟩, κ, b⟩, fun N K hK hd m hm x hx => by
    rw [a N K hK hd x m hx hm, D'.l_function_matrix_equiv (c _ _ hK hd) dvd_rfl hx]⟩
theorem existence_of_k_from_valuation_data (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) (hκ : κ ≠ 0) {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}
    (galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → matrices_congruent_mod_n N (B N) (B N') ∧ matrices_congruent_mod_n N (C N) (C N'))
    (sk : ∀ N, 0 < N → matrices_congruent_mod_n N (C N - (C N)ᵀ) (-((B N)ᵀ * Ω * B N))) (l : approximation_condition_torus_fourier_theta_series Ω σ Θ tiling_type u κ v v' s s' B C) :
    ∃ k : ℕ → ℤ, symplectic_family_condition Ω σ Θ tiling_type v v' s s' fun N => projective_three_points Ω (u N) (B N) (k N) (C N) := by
  choose! k h1 h2 using h.mul
  refine ⟨k, ⟨fun N N' a b => zmod_matrix_equiv_iff.2 ?_, fun N hN => ⟨k N, h1 N hN, zmod_matrix_equiv_iff.2 ?_⟩, κ, hκ, fun N K hK hd y hy => ?_⟩,
    fun N => block_matrix_is_identity_on_rho _ _ _ _ _⟩
  · have hN := Nat.pos_of_dvd_of_pos b a
    have e := exp_rational_eq_implies_zmod_eq hN ((h1 N hN).symm.trans (sigma_exponent_divisibility a b (h1 N' a)))
    simp only [projective_three_points, reduce_mod_n_eq_map, block_matrix_map_ring_hom, neg_product_map_commutes, congruence_iff_mod_reduction.1 (galois_equivariant_pair_implies_approx_sequence N N' a b).1, congruence_iff_mod_reduction.1 (galois_equivariant_pair_implies_approx_sequence N N' a b).2,
      congruence_iff_mod_reduction.1 (h.galois_equivariant_pair_implies_approx_sequence N N' a b), eq_intCast, e]
  · have e1 := zmod_matrix_equiv_iff.1 (h2 N hN)
    have e2 := congruence_iff_mod_reduction.1 (sk N hN)
    have g_inverse_lipschitz : (t_pow_r_eq N Ω)ᵀ = -t_pow_r_eq N Ω := by rw [← int_matrix_to_zmod_transpose, D'.form.ad_L_anticommutes_with, map_neg]
    rw [neg_product_map_commutes, Matrix.map_sub _ (map_sub _), transpose_map] at e2
    rw [map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul] at e1 ⊢
    simp only [reduce_mod_n_eq_map] at e1 g_inverse_lipschitz
    simp only [projective_three_points, reduce_mod_n_eq_map, block_matrix_map_ring_hom, map_ring_hom_torus_fourier_theta_series, neg_product_map_commutes, eq_intCast]
    rw [general_block_matrix, block_matrix_congruence_iff]
    generalize Int.castRingHom (ZMod N) = f at e1 e2 g_inverse_lipschitz ⊢
    simp [e1, e2, g_inverse_lipschitz, ← Matrix.mul_assoc]
  · obtain ⟨x, t, m, rfl⟩ := surjectivity_of_torus_fourier_theta_series y
    obtain ⟨a, b, c⟩ := integrality_of.1 hy
    have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    exact (theta_transformation_lattice_sum D'.form hK hd (h1 K hK) c b).2 ((l N K hK hd m c).at h D' hN dvd_rfl hK hd a)
theorem symplectic_family_condition.action_preserves_membership (M : symplectic_family_condition Ω σ Θ tiling_type v v' s s' U) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) :
    ∃ W, symplectic_family_condition Ω σ.symm tiling_type Θ v' v s' s W ∧ ∀ N, 0 < N → t_pow_r_eq N (W N) * t_pow_r_eq N (U N) = 1 ∧ t_pow_r_eq N (U N) * t_pow_r_eq N (W N) = 1 := by
  have F := D'.form.positive_definite_preserved_by (ρ := ρ)
  have : ∀ N, ∃ w, multilinear_decomposition_property w ∧ (0 < N → t_pow_r_eq N (U N) * t_pow_r_eq N w = 1) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨_, M.row 0, by simp⟩
    obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := ring_aut_maps_rational_exponent σ.symm hN
    rw [zmod_matrix_equiv_iff, map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul] at hu
    have h1 : t_pow_r_eq N (U N) * t_pow_r_eq N ((-k') • (operator_trace_invariance ρ Ω * ((U N)ᵀ * operator_trace_invariance ρ Ω))) = 1 := mul_eq_one_comm.1 (by
      rw [int_matrix_to_zmod_smul, map_mul, map_mul, int_matrix_to_zmod_transpose, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, ← map_mul, F.sq, smul_smul]
      simp [inverse_mod_n_product hN hk hk'])
    generalize (-k') • (operator_trace_invariance ρ Ω * ((U N)ᵀ * operator_trace_invariance ρ Ω)) = w at h1
    refine ⟨Matrix.of (vector_extension_sum_elim (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) fun j => Pi.single (.inr (.inr j)) 1),
      fun j => rfl, fun _ => Eq.trans (congrArg _ ?_) h1⟩
    ext (i | i | i) a
    exacts [rfl, rfl, by
      rw [← ((M.row N).map _).mul (t_pow_r_eq N w) i, ← reduce_mod_n_eq_map, h1]; simp [int_matrix_to_zmod_entrywise, one_apply, Pi.single_apply, eq_comm]]
  choose w r hw using this
  have hw' := fun N hN => mul_eq_one_comm.1 (hw N hN)
  have cg : ∀ N, 0 < N → congruent_mod_n N (U N * w N) 1 := fun N hN => zmod_matrix_equiv_iff.2 (by simpa using hw N hN)
  obtain ⟨κ, hκ, boolean_component_weight⟩ := M.am.val
  refine ⟨w, ⟨⟨fun N N' hN' hd => ?_, fun N hN => ?_, σ.symm κ⁻¹, by simpa using hκ, fun N N' hN' hd y hy => ?_⟩, r⟩,
    fun N hN => ⟨hw' N hN, hw N hN⟩⟩
  · have h2 := zmod_matrix_equiv_iff.1 ((cg N' hN').congruent_mod_divisor hd)
    rw [map_mul, map_one, ← zmod_matrix_equiv_iff.1 (M.am.galois_equivariant_pair_implies_approx_sequence N N' hN' hd)] at h2
    rw [zmod_matrix_equiv_iff, ← mul_one (t_pow_r_eq N (w N)), ← h2, ← mul_assoc, hw' N (Nat.pos_of_dvd_of_pos hd hN'), one_mul]
  · obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := ring_aut_maps_rational_exponent σ.symm hN
    refine ⟨k', hk', ?_⟩
    rw [zmod_matrix_equiv_iff, map_mul, map_mul, int_matrix_to_zmod_transpose, int_matrix_to_zmod_smul] at hu ⊢
    calc _ = (k' : ZMod N) • ((t_pow_r_eq N (w N))ᵀ * ((k : ZMod N) • t_pow_r_eq N (operator_trace_invariance ρ Ω)) * t_pow_r_eq N (w N)) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, inverse_mod_n_product hN hk hk', one_smul]
      _ = (k' : ZMod N) • ((t_pow_r_eq N (U N) * t_pow_r_eq N (w N))ᵀ * t_pow_r_eq N (operator_trace_invariance ρ Ω) * (t_pow_r_eq N (U N) * t_pow_r_eq N (w N))) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hw N hN]; simp
  · have := boolean_component_weight N N' hN' hd _ (scalar_matrix_commute_lattice (w N') hy)
    rw [mulVec_mulVec, ← map_mul, theta_equality_under_congruence D' (fun j => ((M.row N').mul _ j).trans (r N' j))
      (fun j => by ext; simp [one_apply, Pi.single_apply, eq_comm]) (cg N' hN') hd hy, map_one, one_mulVec] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]
theorem quadratic_form_affine_transformation (F : complex_structure_matrix Ω) {γ : Matrix ι ι ℂ} (hγ : γᵀ * map_ofReal_formula Ω * γ = map_ofReal_formula Ω) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ)
    (y : index_type_sum_torus_fourier_theta_series ι ρ → ℂ) : separable_element Ω Θ (γ * v + b) (s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * map_ofReal_formula Ω * b - bᵀ * map_ofReal_formula Ω * (γ * v))))
      (general_block_matrix γ b (-(bᵀ * map_ofReal_formula Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * map_ofReal_formula Ω * b)) *ᵥ y) = separable_element Ω (fun y => Θ (γ *ᵥ y)) v s y := by
  obtain ⟨x, t, m, rfl⟩ := surjectivity_of_torus_fourier_theta_series y
  have d : ∀ p q : Matrix ι ρ ℂ, m ⬝ᵥ (pᵀ * map_ofReal_formula Ω * q) *ᵥ m = alternating_bilinear_form_siegel_parabolic_covering Ω (p *ᵥ m) (q *ᵥ m) := fun p q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, alternating_bilinear_form_siegel_parabolic_covering]
  rw [gaussian_kernel_block_transform F, gaussian_kernel_substitution, operator_composition_under_linear_map hγ, add_sub_cancel_right, mulVec_mulVec, ← exp_addition_formula]
  congr 2
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, d, sesquilinear_form_add_right_torus_fourier_theta_series, F.self,
    smul_eq_mul]
  linear_combination (1 / 4) * F.special_perm_commutes_with_product (b *ᵥ m) ((γ * v) *ᵥ m)

end matrix_quadratic_form_bounds.torus_fourier_theta_series
