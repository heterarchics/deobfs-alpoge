import Proofs.l_function_theta_shift
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def tag_of (N : ℕ) (c : ι → Fin N) : ι → ℂ := (N : ℂ)⁻¹ • cast_vec_int_to_rat fun i => (c i : ℕ)
def l_function_with_root_of_unity (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (N : ℕ) (y : ι → ℂ) (c : ι → Fin N) : ℂ := L Ω (tag_of N c) Θ y
structure good_pair_conditions_torus_fourier_theta_series (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) : Prop where
  nz : ∀ y, is_real_vector y → l_function_with_root_of_unity Ω Θ 2 y ≠ 0
  inj : ∀ N, 0 < N → ∀ y y', is_real_vector y → is_real_vector y' → valid_params_probabilistic_independence_bounds (l_function_with_root_of_unity Ω Θ (2 * N) y) (l_function_with_root_of_unity Ω Θ (2 * N) y') →
    ∃ v ∈ three_way_index_sum_type ι, y' = y + (2 * N : ℂ) • v
  g_S_bound : ∀ N, 0 < N → ∀ x : (ι → Fin (2 * N)) → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (ι → Fin (2 * N)) ℂ), P.IsHomogeneous k →
    (∀ y, is_real_vector y → MvPolynomial.eval (l_function_with_root_of_unity Ω Θ (2 * N) y) P = 0) → MvPolynomial.eval x P = 0) →
    ∃ y, is_real_vector y ∧ valid_params_probabilistic_independence_bounds (l_function_with_root_of_unity Ω Θ (2 * N) y) x
omit [Fintype ι] [DecidableEq ι] in
theorem scaled_root_of_unity_in_lattice {N : ℕ} (hN : 0 < N) (c : ι → Fin N) : (N : ℂ) • tag_of N c ∈ three_way_index_sum_type ι := by
  rw [tag_of, smul_inv_smul₀ (by exact_mod_cast hN.ne')]; exact integer_vector_in_lattice _
omit [Fintype ι] [DecidableEq ι] in
theorem lattice_decomposition_root_of_unity {N : ℕ} (hN : 0 < N) {x : ι → ℂ} (hx : (N : ℂ) • x ∈ three_way_index_sum_type ι) : ∃ c m, x = tag_of N c + cast_vec_int_to_rat m := by
  obtain ⟨a, ha⟩ := hx
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, ∃ (b : Fin N) (k : ℤ), a i = (b : ℕ) + N * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    exact ⟨⟨(a i % N).toNat, by omega⟩, a i / N, by rw [Int.toNat_of_nonneg p, Int.emod_add_mul_ediv]⟩
  choose b k e using this
  refine ⟨b, k, smul_right_injective _ h1 ?_⟩
  change (N : ℂ) • x = _
  rw [← ha]; ext i; simp [tag_of, int_vec_to_complex_entry, e i, h1, mul_add]
theorem good_pair_conditions_torus_fourier_theta_series.spectrum_ncard (F : good_pair_conditions_torus_fourier_theta_series Ω Θ) (N : ℕ) {y : ι → ℂ} (hy : is_real_vector y) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ three_way_index_sum_type ι ∧ L Ω x Θ y ≠ 0 :=
  let ⟨c, hc⟩ := Function.ne_iff.1 (F.nz y hy)
  ⟨_, divisor_scalar_preserves_lattice (Dvd.intro _ rfl) (scaled_root_of_unity_in_lattice two_pos c), hc⟩
theorem polynomial_eval_preserves_property {κ' : Type} {f : (ι → ℂ) → κ' → ℂ} (h : ∀ c, holomorphic_function fun y => f y c) (P : MvPolynomial κ' ℂ) :
    holomorphic_function fun y => MvPolynomial.eval (f y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using poly_const_torus_fourier_theta_series a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)
theorem ring_equiv_polynomial_eval_commute {κ' : Type} (σ : ℂ ≃+* ℂ) (x : κ' → ℂ) (P : MvPolynomial κ' ℂ) :
    σ (MvPolynomial.eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) P)) = MvPolynomial.eval (fun c => σ (x c)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, -MvPolynomial.eval_map]
theorem homogeneous_poly_scaling_torus_fourier_theta_series {κ' : Type} {P : MvPolynomial κ' ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ' → ℂ) :
    MvPolynomial.eval (fun c => s * x c) P = s ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hd]; ring
omit [Fintype ι] [DecidableEq ι] in
theorem is_real_vector.add {x y : ι → ℂ} (hx : is_real_vector x) (hy : is_real_vector y) : is_real_vector (x + y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem is_real_vector.sub_2 {x y : ι → ℂ} (hx : is_real_vector x) (hy : is_real_vector y) : is_real_vector (x - y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem is_real_vector.bounded_div_instance {x : ι → ℂ} (hx : is_real_vector x) (n : ℕ) : is_real_vector ((n : ℂ)⁻¹ • x) := fun i => by simp [hx i]

def block_sign_matrix (ι : Type) [DecidableEq ι] : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℤ :=
  fromBlocks (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks (-1) (-1) (-1) 1)
theorem block_sign_matrix_conjugation (Ω : Matrix ι ι ℤ) : (block_sign_matrix ι)ᵀ * fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) * block_sign_matrix ι =
    (((2 : ℕ) : ℤ) ^ 2) • fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) := by
  have : (((2 : ℕ) : ℤ) ^ 2) • Ω = Ω + Ω + (Ω + Ω) := by module
  simp only [fromBlocks_smul, this, smul_zero]
  simp [block_sign_matrix, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
theorem determinant_blockwise (a b c d : Matrix ι ι ℤ) : over_morphism_component_properties (fromBlocks a b c d) = fromBlocks (over_morphism_component_properties a) (over_morphism_component_properties b) (over_morphism_component_properties c) (over_morphism_component_properties d) := by
  ext (i | i) (j | j) <;> rfl
theorem sign_matrix_commutes_block_diag_real (J : Matrix ι ι ℝ) : over_morphism_component_properties (block_sign_matrix ι) * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) =
    fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * over_morphism_component_properties (block_sign_matrix ι) := by
  simp [block_sign_matrix, determinant_blockwise, fromBlocks_multiply]
theorem sign_matrix_commutes_block_diag_int (J : Matrix ι ι ℤ) : fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * block_sign_matrix ι =
    block_sign_matrix ι * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) := by
  simp [block_sign_matrix, fromBlocks_multiply]
theorem sign_matrix_eigenvector_decomposition (p q : ι → ℂ) : ((2 : ℕ) : ℂ)⁻¹ • map_ofReal_formula (block_sign_matrix ι) *ᵥ Sum.elim (Sum.elim p q) (Sum.elim p q) =
    Sum.elim (Sum.elim (p + q) (p - q)) (Sum.elim 0 0) := by
  simp only [block_sign_matrix, mapMatrix_block_diagonal, map_neg, map_one, fromBlocks_mulVec, neg_mulVec, one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  ext ((i | i) | (i | i)) <;> simp <;> ring
def bound_a_pow_c {ι : Type} (Θ : (ι → ℂ) → ℂ) (y : ι ⊕ ι → ℂ) : ℂ := Θ (y ∘ .inl) * Θ (y ∘ .inr)
def omega_T_property {ι : Type} (u : ℕ → Matrix ι ι ℤ) (N : ℕ) := fromBlocks (u N) 0 0 (u N)
theorem lifted_multiplicativity {N : ℕ} {y y' q q' : ι → ℂ} {c d : ℂ} (h : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N y y' c) (h' : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N q q' d) :
    matrix_entrywise_polynomial_growth_bound (fromBlocks Ω 0 0 Ω) σ (bound_a_pow_c Θ) (bound_a_pow_c tiling_type) (omega_T_property u) N (Sum.elim y q) (Sum.elim y' q') (c * d) := h.height_prod_le h'
theorem unlift_multiplicativity {N : ℕ} {p p' q q' : ι → ℂ} {c : ℂ}
    (h : matrix_entrywise_polynomial_growth_bound (fromBlocks Ω 0 0 Ω) σ (bound_a_pow_c Θ) (bound_a_pow_c tiling_type) (omega_T_property u) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ three_way_index_sum_type ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ three_way_index_sum_type ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N p p' a ∧ matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N q q' b ∧ a * b = c := multiplicative_block_decompose h h1 h2
theorem good_pair_conditions_torus_fourier_theta_series.nonvanishing_lifted (F : good_pair_conditions_torus_fourier_theta_series Ω Θ) (N : ℕ) {p q : ι → ℂ} (hp : is_real_vector p) (hq : is_real_vector q) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ three_way_index_sum_type (ι ⊕ ι) ∧
    L (fromBlocks Ω 0 0 Ω) x (bound_a_pow_c Θ) (Sum.elim p q) ≠ 0 := by
  obtain ⟨x, ⟨m, hm⟩, a⟩ := F.spectrum_ncard N hp
  obtain ⟨z, ⟨n, hn⟩, b⟩ := F.spectrum_ncard N hq
  refine ⟨Sum.elim x z, ⟨Sum.elim m n, ?_⟩, (L_block_diagonal_product Θ Θ _ _).trans_ne (mul_ne_zero a b)⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
structure lifting_data_structure_torus_fourier_theta_series (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ tiling_type : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop where
  D : ∃ χ J, theta_structure_torus_fourier_theta_series Ω χ J Θ
  D' : ∃ χ J, theta_structure_torus_fourier_theta_series Ω χ J tiling_type
  h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u
  v : Val σ Θ tiling_type u κ
  F : good_pair_conditions_torus_fourier_theta_series Ω Θ
  F' : good_pair_conditions_torus_fourier_theta_series Ω tiling_type
namespace lifting_data_structure_torus_fourier_theta_series
variable (S : lifting_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u κ) {N : ℕ} (hN : 0 < N)
include S hN
theorem doubling_step_existence {y : ι → ℂ} (hy : is_real_vector y) : ∃ y' c, is_real_vector y' ∧ matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) y y' c := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.action_preserves_membership D'
  have hM : 0 < 2 * N := by omega
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  set W := w (2 * (2 * N) ^ 2)
  have adjusted_weight : congruent_mod_n (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * W) 1 := zmod_matrix_equiv_iff.2 (by simpa using (hw _ hK).2)
  have unit_of_not_dvd : congruent_mod_n (2 * (2 * N) ^ 2) (W * u (2 * (2 * N) ^ 2)) 1 := zmod_matrix_equiv_iff.2 (by simpa using (hw _ hK).1)
  have rat : ∀ t, has_rational_scaling t → ∃ t' a, is_real_vector t' ∧ ∀ z, ((2 * N : ℕ) : ℂ) • z ∈ three_way_index_sum_type ι →
      σ (L Ω (map_ofReal_formula W *ᵥ z) Θ t) = a * L Ω z tiling_type t' := by
    rintro t ⟨n, hn, ht⟩
    have h1 : 0 < n * (2 * N) := by positivity
    have p := ((v.pm h1).transpose_2 h D.form h1 (divisor_scalar_preserves_lattice (Dvd.intro _ rfl) ht)).divisibility_lift_from_elements h D' h1 (Dvd.intro_left _ rfl)
    rw [zero_add, zero_add] at p
    generalize κ * _ / _ = a at p
    refine ⟨_, a, (has_rational_scaling.mul ⟨n, hn, ht⟩ (u (2 * (n * (2 * N)) ^ 2))).threshold_count, fun z hz => (p _ (scalar_matrix_commute_lattice W hz)).trans ?_⟩
    rw [mulVec_mulVec, ← map_mul, D'.l_function_matrix_equiv adjusted_weight dvd_rfl hz, map_one, one_mulVec]
  have ext : ∀ x, ((2 * N : ℕ) : ℂ) • x ∈ three_way_index_sum_type ι → ∃ (c : _) (ρ : ℂ), L Ω x Θ = ρ • L Ω (map_ofReal_formula W *ᵥ tag_of (2 * N) c) Θ ∧
      L Ω (map_ofReal_formula (u (2 * (2 * N) ^ 2)) *ᵥ x) tiling_type = σ ρ • L Ω (tag_of (2 * N) c) tiling_type := fun x hx => by
    have hz := scalar_matrix_commute_lattice (u (2 * (2 * N) ^ 2)) hx
    obtain ⟨c, m, e⟩ := lattice_decomposition_root_of_unity hM hz
    have e1 := D.l_function_matrix_equiv unit_of_not_dvd dvd_rfl hx
    rw [map_one, one_mulVec, map_mul, ← mulVec_mulVec] at e1
    rw [← e1]
    have e2 := D.l_function_shift_integer (map_ofReal_formula W *ᵥ tag_of (2 * N) c) (W *ᵥ m)
    have g_inverse_lipschitz := D'.l_function_shift_integer (tag_of (2 * N) c) m
    rw [← int_matrix_vec_mul_compat_complex, ← mulVec_add] at e2
    rw [← e] at e2 g_inverse_lipschitz
    refine ⟨c, _, e2, g_inverse_lipschitz.trans (congrArg (· • _) ?_)⟩
    obtain ⟨t, ht, h0⟩ : ∃ t, has_rational_scaling t ∧ L Ω (map_ofReal_formula W *ᵥ tag_of (2 * N) c) Θ t ≠ 0 := by
      by_contra! hn
      exact L_injective _ D.ne (funext ((L_preserves_theta_submodule D.form D.jet_implies _).1.poly_eq_on_dense (poly_const_torus_fourier_theta_series 0) hn))
    obtain ⟨t', a, -, r⟩ := rat t ht
    have r1 := r _ hz
    rw [← map_ne_zero σ] at h0
    rw [e2, g_inverse_lipschitz, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul σ, mul_left_comm,
      ← r _ (scaled_root_of_unity_in_lattice hM c)] at r1
    exact (mul_right_cancel₀ h0 r1).symm
  obtain ⟨y', hy', s, -, e⟩ := F'.g_S_bound N hN (fun c => σ (L Ω (map_ofReal_formula W *ᵥ tag_of (2 * N) c) Θ y)) (fun h0 => by
      obtain ⟨x, hx, h1⟩ := F.spectrum_ncard N hy
      obtain ⟨c, ρ, e1, -⟩ := ext x hx
      exact h1 (by rw [e1, Pi.smul_apply, (map_eq_zero σ).1 (congrFun h0 c), smul_zero])) fun k P hP h0 => by
    rw [← ring_equiv_polynomial_eval_commute, map_eq_zero]
    refine (polynomial_eval_preserves_property (fun c => (L_preserves_theta_submodule D.form D.jet_implies _).1) _).poly_eq_on_dense (poly_const_torus_fourier_theta_series 0) (fun t ht => ?_) y
    obtain ⟨t', a, ht', r⟩ := rat t ht
    rw [← map_eq_zero σ, ring_equiv_polynomial_eval_commute]
    simp only [r _ (scaled_root_of_unity_in_lattice hM _)]
    exact (homogeneous_poly_scaling_torus_fourier_theta_series hP a _).trans (mul_eq_zero_of_right _ (h0 t' ht'))
  refine ⟨y', s, hy', fun x hx => ?_⟩
  obtain ⟨c, ρ, e1, e2⟩ := ext x hx
  rw [e2, e1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, congrFun e c, mul_left_comm]; rfl
theorem is_lift_unique {y p q : ι → ℂ} {a b : ℂ} (hy : is_real_vector y) (hp : is_real_vector p) (hq : is_real_vector q) (h1 : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) y p a)
    (h2 : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) y q b) : ∃ v ∈ three_way_index_sum_type ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω v p)) := by
  obtain ⟨-, ⟨χ', J', D'⟩, h, -, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.action_preserves_membership D'
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  have adjusted_weight : congruent_mod_n (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * w (2 * (2 * N) ^ 2)) 1 :=
    zmod_matrix_equiv_iff.2 (by simpa using (hw _ hK).2)
  have index_three := (h2.const h2 (F.spectrum_ncard N hy)).1
  obtain ⟨v, boolean_component_weight, rfl⟩ := F'.inj N hN p q hp hq ⟨a / b, div_ne_zero (h1.const h1 (F.spectrum_ncard N hy)).1 index_three, funext fun c => by
    have hz := scaled_root_of_unity_in_lattice (by omega) c
    have := (h1 _ (scalar_matrix_commute_lattice (w (2 * (2 * N) ^ 2)) hz)).symm.trans (h2 _ (scalar_matrix_commute_lattice _ hz))
    rw [mulVec_mulVec, ← map_mul, D'.l_function_matrix_equiv adjusted_weight dvd_rfl hz, map_one, one_mulVec] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff index_three, mul_comm]; exact this.symm⟩
  exact ⟨v, boolean_component_weight, rfl, (h2.const (h1.shift D' boolean_component_weight) (F.spectrum_ncard N hy)).2⟩
omit hN in
theorem trivial_parameters : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) (p q p' q' : ι → ℂ) (a b : ℂ), 0 < N → is_real_vector p → is_real_vector q →
    matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N * N₀) p p' a → matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N * N₀) q q' b → ∃ c d,
      matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) (p + q) (p' + q') c ∧ matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) (p - q) (p' - q') d ∧
        c * d * (κ * κ) = a * b * (a * b) := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, -⟩ := S
  have h2 : spectral_data_structure_torus_fourier_theta_series _ σ (bound_a_pow_c Θ) (bound_a_pow_c tiling_type) (omega_T_property u) := h.height_prod_le
  have h4 : spectral_data_structure_torus_fourier_theta_series _ σ (bound_a_pow_c (bound_a_pow_c Θ)) (bound_a_pow_c (bound_a_pow_c tiling_type)) (omega_T_property (omega_T_property u)) := h2.height_prod_le
  have D2 : theta_structure_torus_fourier_theta_series _ _ _ (bound_a_pow_c Θ) := D.height_prod_le
  have ultraproduct_germs_and_hyperfilter : theta_structure_torus_fourier_theta_series _ _ _ (bound_a_pow_c (bound_a_pow_c Θ)) := D2.height_prod_le
  have E2 : theta_structure_torus_fourier_theta_series _ _ _ (bound_a_pow_c tiling_type) := D'.height_prod_le
  have weight_decomposition_proximity : theta_structure_torus_fourier_theta_series _ _ _ (bound_a_pow_c (bound_a_pow_c tiling_type)) := E2.height_prod_le
  obtain ⟨k, hk⟩ := h4.val
  obtain ⟨N₀, h0, H⟩ := transfer_multiplicative_relation ultraproduct_germs_and_hyperfilter ultraproduct_germs_and_hyperfilter weight_decomposition_proximity weight_decomposition_proximity h4 h4 hk hk two_pos
    (block_sign_matrix_conjugation Ω) (sign_matrix_commutes_block_diag_real J) (block_sign_matrix_conjugation Ω) fun N _ => zmod_matrix_equiv_iff.2 (congrArg _ (sign_matrix_commutes_block_diag_int (u N)))
  refine ⟨N₀, h0, fun N p q p₁ q₁ a b hN hp hq s1 s2 => ?_⟩
  have hM : 0 < 2 * N := by omega
  have H1 := H _ _ _ _ hM (lifted_multiplicativity (lifted_multiplicativity s1 s2) (lifted_multiplicativity s1 s2))
  have height_zero_real : is_real_vector (0 : ι → ℂ) := fun _ => rfl
  rw [sign_matrix_eigenvector_decomposition, sign_matrix_eigenvector_decomposition, mul_div_cancel_right₀ _ hk.1] at H1
  obtain ⟨c₁, c₂, t1, t2, sum_bounded_by_next_growth⟩ := unlift_multiplicativity H1 (F.nonvanishing_lifted N (hp.add hq) (hp.sub_2 hq)) (F.nonvanishing_lifted N height_zero_real height_zero_real)
  have implies_conjunction_of_properties := (t2.const (lifted_multiplicativity (v.pm hM) (v.pm hM)) (F.nonvanishing_lifted N height_zero_real height_zero_real)).2
  obtain ⟨c, d, opaque_implication_3, implies_four_properties, roundtrip⟩ := unlift_multiplicativity t1 (F.spectrum_ncard N (hp.add hq)) (F.spectrum_ncard N (hp.sub_2 hq))
  exact ⟨c, d, opaque_implication_3, implies_four_properties, by rw [roundtrip, ← implies_conjunction_of_properties, sum_bounded_by_next_growth]⟩
theorem theta_proportionality {p q p' q' : ι → ℂ} {a b : ℂ} (hp : is_real_vector p) (hq : is_real_vector q) (hp' : is_real_vector p') (hq' : is_real_vector q')
    (h1 : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) p p' a) (h2 : matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) q q' b) : ∃ c d,
      matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) (p + q) (p' + q') c ∧ matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) (p - q) (p' - q') d ∧
        c * d * κ ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨N₀, h0, H⟩ := S.trivial_parameters
  have h_coeff_eq_15 : 0 < N * N₀ := by positivity
  obtain ⟨p₁, a₁, r1, s1⟩ := S.doubling_step_existence h_coeff_eq_15 hp
  obtain ⟨q₁, b₁, r2, s2⟩ := S.doubling_step_existence h_coeff_eq_15 hq
  obtain ⟨l, hl, rfl, rfl⟩ := S.is_lift_unique hN hp r1 hp' (s1.divisibility_lift_from_elements S.h D' (by omega) ⟨N₀, by ring⟩) h1
  obtain ⟨m, hm, rfl, rfl⟩ := S.is_lift_unique hN hq r2 hq' (s2.divisibility_lift_from_elements S.h D' (by omega) ⟨N₀, by ring⟩) h2
  rw [← mul_assoc] at s1 s2
  obtain ⟨c, d, opaque_implication_3, implies_four_properties, sum_bounded_by_next_growth⟩ := H N _ _ _ _ _ _ hN hp hq s1 s2
  have implies_conjunction_of_properties := opaque_implication_3.shift D' (add_mem hl hm)
  have roundtrip := implies_four_properties.shift D' (sub_mem hl hm)
  rw [smul_add, add_add_add_comm] at implies_conjunction_of_properties
  rw [smul_sub, ← add_sub_add_comm] at roundtrip
  refine ⟨_, _, implies_conjunction_of_properties, roundtrip, ?_⟩
  have : ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω (l + m) (p₁ + q₁))) * ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω (l - m) (p₁ - q₁))) =
      ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω l p₁)) ^ 2 * ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω m q₁)) ^ 2 := by
    simp only [pow_two, ← exp_addition_formula, alternating_bilinear_form_siegel_parabolic_covering, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    congr 1; ring
  linear_combination c * d * κ ^ 2 * this + ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω l p₁)) ^ 2 * ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω m q₁)) ^ 2 * sum_bounded_by_next_growth
def six_zero_instance : AddSubgroup ((ι → ℂ) × (ι → ℂ)) where
  carrier := {p | is_real_vector p.1 ∧ is_real_vector p.2 ∧ ∃ c, matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) p.1 p.2 c}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, κ, S.v.pm (by omega)⟩
  add_mem' := fun ⟨a, b, _, h⟩ ⟨a', b', _, h'⟩ =>
    let ⟨c, _, h, _⟩ := S.theta_proportionality hN a a' b b' h h'; ⟨a.add a', b.add b', c, h⟩
  neg_mem' := fun ⟨a, b, _, h⟩ => by
    obtain ⟨_, c, -, h, -⟩ := S.theta_proportionality hN (fun _ => rfl) a (fun _ => rfl) b (S.v.pm (by omega)) h
    exact ⟨fun i => by simpa using a i, fun i => by simpa using b i, c, by simpa using h⟩
theorem quotient_in_local_ring {n K : ℕ} (hK : 0 < K) (hd : N * n ∣ K) {y y' : ι → ℂ} (h : (y, y') ∈ S.six_zero_instance hK) :
    ((n : ℂ)⁻¹ • y, (n : ℂ)⁻¹ • y') ∈ S.six_zero_instance hN := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨e, rfl⟩ := hd
  have h0 : (n : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at hK
  obtain ⟨w, d, r, s⟩ := S.doubling_step_existence hK (a.bounded_div_instance n)
  obtain ⟨-, r', d', s'⟩ := (S.six_zero_instance hK).nsmul_mem (x := (_, w)) ⟨a.bounded_div_instance n, r, d, s⟩ n
  simp only [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h0] at r' s'
  obtain ⟨v, boolean_component_weight, e1, -⟩ := S.is_lift_unique hK a r' b s' h
  refine ⟨a.bounded_div_instance n, b.bounded_div_instance n, d * ex (-(N * alternating_bilinear_form_siegel_parabolic_covering Ω ((e : ℂ) • v) w)), ?_⟩
  convert (s.divisibility_lift_from_elements S.h D' (by omega) (M := 2 * N) ⟨n * e, by ring⟩).shift D' (nat_scalar_preserves_lattice e boolean_component_weight) using 1
  change _ • y' = _
  rw [show y' = _ from e1, smul_add, inv_smul_smul₀ h0, smul_smul, smul_smul]
  congr 2; push_cast; field_simp
end lifting_data_structure_torus_fourier_theta_series

theorem homomorphism_is_exponential_dot_product {κ' : Type} [Fintype κ'] [DecidableEq κ'] {φ : (κ' → ℤ) → ℂ} (h0 : ∀ x, φ x ≠ 0)
    (h : ∀ x z, φ (x + z) = φ x * φ z) {a : κ' → ℂ} (ha : ∀ i, φ (Pi.single i 1) = ex (a i)) (x : κ' → ℤ) :
    φ x = ex (cast_vec_int_to_rat x ⬝ᵥ a) := by
  have z : φ 0 = 1 := mul_left_cancel₀ (h0 0) (by rw [← h, add_zero, mul_one])
  induction x using Pi.single_induction with
  | zero => simp [z, complex_exponential_at_zero_equals_one]
  | add x y p q => rw [h, p, q, map_add, add_dotProduct, exp_addition_formula]
  | single i n =>
    have : cast_vec_int_to_rat (Pi.single i n) ⬝ᵥ a = n * a i := by simp [dotProduct, int_vec_to_complex_entry, Pi.single_apply]
    rw [this]; clear this
    induction n using Int.induction_on with
    | zero => simp [z, complex_exponential_at_zero_equals_one]
    | succ n ih => rw [Pi.single_add, h, ih, ha, ← exp_addition_formula]; congr 1; push_cast; ring
    | pred n ih =>
      refine mul_right_cancel₀ (complex_exp_ne_zero_torus_fourier_theta_series (a i)) ?_
      rw [← exp_addition_formula, ← ha, ← h, ← Pi.single_add, sub_add_cancel, ih]; congr 1; push_cast; ring
theorem product_upper_set {κ' : Type} [Fintype κ'] [DecidableEq κ'] {f : (κ' → ℤ) → ℂ} (h0 : ∀ x, f x ≠ 0) (h1 : f 0 = 1)
    (h : ∀ x y, f (x + y) * f (x - y) = f x ^ 2 * f y ^ 2) :
    ∃ a : Matrix κ' κ' ℂ, a.IsSymm ∧ ∀ x, f ((4 : ℤ) • x) = ex (cast_vec_int_to_rat x ⬝ᵥ a *ᵥ cast_vec_int_to_rat x) := by
  have ev : ∀ y, f (-y) = f y := fun y => mul_left_cancel₀ (h0 y) (by simpa [h1, pow_two] using h 0 y)
  have two : ∀ x, f (x + x) = f x ^ 4 := fun x => by have := h x x; rw [sub_self, h1] at this; linear_combination this
  let p : (κ' → ℤ) → (κ' → ℤ) → ℂ := fun x y => f (x + y) / f (x - y)
  have p0 : ∀ x y, p x y ≠ 0 := fun x y => div_ne_zero (h0 _) (h0 _)
  have embed_to_r_vector : ∀ x y, p x y = p y x := fun x y => by simp only [p]; rw [add_comm, ← ev (x - y), neg_sub]
  have pa : ∀ x z y, p (x + z) y * p (x - z) y = p x y ^ 2 := fun x z y => by
    simp only [p]
    rw [div_mul_div_comm, add_right_comm, sub_add_eq_add_sub, h, add_sub_right_comm, sub_right_comm, h, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 (h0 z))]
  have pd : ∀ x y, p (x + x) y = p x y ^ 2 := fun x y => by
    have := pa x x y
    rwa [sub_self, embed_to_r_vector 0, show p y 0 = 1 by simp [p, h0], mul_one] at this
  have pb : ∀ x z y, p (x + z) y ^ 4 = p x y ^ 4 * p z y ^ 4 := fun x z y => by
    have := pa (x + z) (x - z) y
    rw [add_add_sub_cancel, add_sub_sub_cancel, pd, pd] at this
    linear_combination -(p (x + z) y ^ 2 + p x y ^ 2 * p z y ^ 2) * this
  have theta_log_map : ∀ z : ℂ, z ≠ 0 → z = ex (log z / (2 * Real.pi * I)) := fun z hz => by
    rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hz]
  refine ⟨Matrix.of fun i j => log (p (Pi.single i 1) (Pi.single j 1) ^ 4) / (2 * Real.pi * I),
    by ext i j; simp only [transpose_apply, of_apply, embed_to_r_vector (Pi.single j 1)], fun x => ?_⟩
  rw [show (4 : ℤ) • x = x + x + (x + x) by module, two, show f (x + x) = p x x by simp [p, h1]]
  refine homomorphism_is_exponential_dot_product (φ := fun z => p z x ^ 4) (fun z => pow_ne_zero 4 (p0 _ _)) (fun a b => pb a b x) (fun i => ?_) x
  refine (homomorphism_is_exponential_dot_product (φ := fun z => p (Pi.single i 1) z ^ 4) (fun z => pow_ne_zero 4 (p0 _ _))
    (fun a b => by simp only [embed_to_r_vector (Pi.single i 1), pb]) (fun j => theta_log_map _ (pow_ne_zero 4 (p0 _ _))) x).trans ?_
  rw [dotProduct_comm]; rfl

end matrix_quadratic_form_bounds.torus_fourier_theta_series
