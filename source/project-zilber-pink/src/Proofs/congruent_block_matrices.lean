module
public import Proofs.symplectic_generating_forms
public import Proofs.symplectic_theta_multiplier

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma matrix_unimodular_mod_n_iff {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (γ : Matrix ι ι ℤ) : congruent_identity_mod_n n γ ↔ γ.map (Int.cast : ℤ → ZMod n) = 1 := by
  constructor
  · intro h
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (h i j)
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    by_cases hij : i = j <;> simp [one_apply, hij]
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    have := congrFun (congrFun h i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.sub_apply, Int.cast_sub, this]
    by_cases hij : i = j <;> simp [one_apply, hij]

private lemma congruent_one_mul_gaussian_theta_transformations {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {γ δ : Matrix ι ι ℤ} (hγ : congruent_identity_mod_n n γ) (hδ : congruent_identity_mod_n n δ) :
    congruent_identity_mod_n n (γ * δ) := by
  rw [matrix_unimodular_mod_n_iff] at hγ hδ ⊢
  have := Matrix.map_mul (f := Int.castRingHom (ZMod n)) (L := γ) (M := δ)
  simp only [Int.coe_castRingHom] at this
  rw [this, hγ, hδ, Matrix.one_mul]

private lemma congruent_one_fromBlocks {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hA : congruent_identity_mod_n 2 A) (hB : ∀ i j, (2 : ℤ) ∣ B i j) (hC : ∀ i j, (2 : ℤ) ∣ C i j)
    (hD : congruent_identity_mod_n 2 D) : congruent_identity_mod_n 2 (fromBlocks A B C D) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [one_apply] using hA i j
  · simpa [one_apply] using hB i j
  · simpa [one_apply] using hC i j
  · simpa [one_apply] using hD i j

private lemma block_product_22_int (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block_product_21_complex (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma block_product_22_complex (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma mul_rule (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hu : IsUnit (denominator_block γ₂ τ).det) :
    denominator_block (γ₁ * γ₂) τ = denominator_block γ₁ (numerator_block γ₂ τ) * denominator_block γ₂ τ := by
  have is_unit_preserved_under_ring_map : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) =
      γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
    simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := numerator_block γ₂ τ with hτ₂
  set Q₂ := denominator_block γ₂ τ with hQ₂
  have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
    rw [hτ₂, numerator_block, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have h_denominator_eq : denominator_block γ₁ τ₂ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
  have h_q2_decomp : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
  have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
      G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
  rw [denominator_block, is_unit_preserved_under_ring_map, block_product_21_complex, block_product_22_complex, h_denominator_eq, h2, h1, h_q2_decomp]
  noncomm_ring

private def sign_from_zmod4 (a : ZMod 4) : ℂ := if a = 1 then 1 else -1

private lemma via_sign_zmod4 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    symplectic_sign_mod4 γ = sign_from_zmod4 ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) := rfl

private lemma sign_zmod4_multiplicative {a b : ZMod 4} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    sign_from_zmod4 (a * b) = sign_from_zmod4 a * sign_from_zmod4 b := by
  have e : (3 : ZMod 4) * 3 = 1 := by decide
  have n : (3 : ZMod 4) ≠ 1 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [sign_from_zmod4, e, n]

private lemma congruent_one_toBlocks22 {n : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : congruent_identity_mod_n n γ) : congruent_identity_mod_n n γ.toBlocks₂₂ := fun i j => by
  simpa [toBlocks₂₂, one_apply] using h (Sum.inr i) (Sum.inr j)

private lemma congruent_one_det_eq_one {n : ℕ} {D : Matrix (Fin g) (Fin g) ℤ}
    (h : congruent_identity_mod_n n D) : ((D.det : ℤ) : ZMod n) = 1 := by
  rw [matrix_unimodular_mod_n_iff] at h
  have := RingHom.map_det (Int.castRingHom (ZMod n)) D
  simp only [Int.coe_castRingHom, RingHom.mapMatrix_apply] at this
  rw [this, h, det_one]

private lemma det_blocks22_mod4_is_unit {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : congruent_identity_mod_n 2 γ) :
    ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 ∨ ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 3 := by
  have h2 := congruent_one_det_eq_one (congruent_one_toBlocks22 h)
  have h2' : γ.toBlocks₂₂.det % 2 = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (γ.toBlocks₂₂.det) 1 2).1 (by simpa using h2)
    simpa using this
  have h4 : γ.toBlocks₂₂.det % 4 = 1 ∨ γ.toBlocks₂₂.det % 4 = 3 := by omega
  rw [← ZMod.intCast_mod (γ.toBlocks₂₂.det) 4]
  have eventually_property_c_at_top : ((4 : ℕ) : ℤ) = 4 := rfl
  rcases h4 with h4 | h4 <;> rw [eventually_property_c_at_top, h4] <;> simp

private lemma matrix_product_div_four {M N : Matrix (Fin g) (Fin g) ℤ} (hM : ∀ i j, (2 : ℤ) ∣ M i j)
    (hN : ∀ i j, (2 : ℤ) ∣ N i j) (i j : Fin g) : (4 : ℤ) ∣ (M * N) i j := by
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => by
    have := mul_dvd_mul (hM i k) (hN k j)
    norm_num at this
    exact this

private lemma mul_mod2 {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : congruent_identity_mod_n 2 γ) (hδ : congruent_identity_mod_n 2 δ) :
    symplectic_sign_mod4 (γ * δ) = symplectic_sign_mod4 γ * symplectic_sign_mod4 δ := by
  have hC : ∀ i j, (2 : ℤ) ∣ γ.toBlocks₂₁ i j := fun i j => by
    simpa [toBlocks₂₁, one_apply] using hγ (Sum.inr i) (Sum.inl j)
  have hB : ∀ i j, (2 : ℤ) ∣ δ.toBlocks₁₂ i j := fun i j => by
    simpa [toBlocks₁₂, one_apply] using hδ (Sum.inl i) (Sum.inr j)
  have house_zero_eq_zero_house_function_and_theta_polynomials : (γ.toBlocks₂₁ * δ.toBlocks₁₂).map (Int.cast : ℤ → ZMod 4) = 0 := by
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast matrix_product_div_four hC hB i j)
  have hmul : ∀ M N : Matrix (Fin g) (Fin g) ℤ,
      (M * N).map (Int.cast : ℤ → ZMod 4) =
        M.map (Int.cast : ℤ → ZMod 4) * N.map (Int.cast : ℤ → ZMod 4) := fun M N => by
    simpa using Matrix.map_mul (f := Int.castRingHom (ZMod 4)) (L := M) (M := N)
  have differentiability_of_matrix_determinant : ∀ M : Matrix (Fin g) (Fin g) ℤ,
      ((M.det : ℤ) : ZMod 4) = (M.map (Int.cast : ℤ → ZMod 4)).det := fun M => by
    simpa using RingHom.map_det (Int.castRingHom (ZMod 4)) M
  have key : (((γ * δ).toBlocks₂₂.det : ℤ) : ZMod 4) =
      ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) * ((δ.toBlocks₂₂.det : ℤ) : ZMod 4) := by
    rw [differentiability_of_matrix_determinant, differentiability_of_matrix_determinant, differentiability_of_matrix_determinant, block_product_22_int, Matrix.map_add _ Int.cast_add, house_zero_eq_zero_house_function_and_theta_polynomials, zero_add, hmul, det_mul]
  rw [via_sign_zmod4, via_sign_zmod4, via_sign_zmod4, key,
    sign_zmod4_multiplicative (det_blocks22_mod4_is_unit hγ) (det_blocks22_mod4_is_unit hδ)]

private lemma reduction_of_4_congruent_is_one {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : congruent_identity_mod_n 4 γ) : symplectic_sign_mod4 γ = 1 := by
  rw [via_sign_zmod4, congruent_one_det_eq_one (congruent_one_toBlocks22 h)]
  simp [sign_from_zmod4]

private lemma congruence_divisor_downward {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hnm : n ∣ m) (h : congruent_identity_mod_n m γ) : congruent_identity_mod_n n γ := fun i j =>
  dvd_trans (Int.natCast_dvd_natCast.2 hnm) (h i j)

private lemma inverse_transpose_2_congruent {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (h : congruent_identity_mod_n 2 U) : congruent_identity_mod_n 2 (U⁻¹)ᵀ := by
  rw [matrix_unimodular_mod_n_iff] at h ⊢
  have hm := Matrix.map_mul (f := Int.castRingHom (ZMod 2)) (L := U) (M := U⁻¹)
  rw [mul_nonsing_inv _ hU] at hm
  have hm' : (U⁻¹).map (Int.cast : ℤ → ZMod 2) = 1 := by
    have h' : U.map (Int.castRingHom (ZMod 2)) = 1 := by simpa using h
    rw [h', Matrix.one_mul] at hm
    simpa using hm.symm
  rw [Matrix.transpose_map, hm', transpose_one]

private lemma symplectic_implies_2_congruent {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : generating_symplectic_forms δ) : δ ∈ symplecticGroup (Fin g) ℤ ∧ congruent_identity_mod_n 2 δ := by
  have h1 : congruent_identity_mod_n 2 (1 : Matrix (Fin g) (Fin g) ℤ) := fun i j => by simp
  have h0 : ∀ i j, (2 : ℤ) ∣ (0 : Matrix (Fin g) (Fin g) ℤ) i j := fun i j => by simp
  have h2 : ∀ (B : Matrix (Fin g) (Fin g) ℤ) i j, (2 : ℤ) ∣ (2 • B) i j := fun B i j => by
    simp [Matrix.smul_apply]
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, hU, threshold_bound_indexing_construction, rfl⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp, by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp⟩,
      congruent_one_fromBlocks h1 (h2 B) h0 h1⟩
  · exact ⟨SymplecticGroup.fromBlocks_mem_iff.2
      ⟨by simp [hB.eq, (Commute.ofNat_right B 2).eq], by simp, by simp⟩,
      congruent_one_fromBlocks h1 h0 (h2 B) h1⟩
  · have hinv : U * U⁻¹ = 1 := mul_nonsing_inv _ hU
    exact ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
      rw [← transpose_mul, mul_eq_one_comm.1 hinv]; simp⟩,
      congruent_one_fromBlocks threshold_bound_indexing_construction h0 h0 (inverse_transpose_2_congruent hU threshold_bound_indexing_construction)⟩

private lemma symplectic_factorization_existence (hT : metaplectic_lift_existence_gaussian_theta_transformations_2)
    (hL : symmetric_matrix_periodicity_property) (hU : unit_determinant_periodicity_property)
    {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : generating_symplectic_forms δ) :
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ ∧ ∃ s : ℂ, theta_transformation_property_gaussian_theta_transformations_3 δ τ s ∧
      s ^ 2 = symplectic_sign_mod4 δ * (denominator_block δ τ).det := by
  rcases h with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩ | ⟨U, differentiability_of_matrix_determinant, threshold_bound_indexing_construction, rfl⟩
  · obtain ⟨τ, hτ, s, hs, boolean_component_weight⟩ := hT g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [boolean_component_weight, via_sign_zmod4, toBlocks_fromBlocks₂₂, det_one]
    simp [sign_from_zmod4]
  · obtain ⟨τ, hτ, s, hs, boolean_component_weight⟩ := hL g B hB
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [boolean_component_weight, via_sign_zmod4, toBlocks_fromBlocks₂₂, det_one]
    simp [sign_from_zmod4]
  · obtain ⟨τ, hτ, s, hs, boolean_component_weight⟩ := hU g U differentiability_of_matrix_determinant threshold_bound_indexing_construction
    refine ⟨τ, hτ, s, hs, ?_⟩
    rw [boolean_component_weight, via_sign_zmod4, toBlocks_fromBlocks₂₂, det_transpose]
    have hm : U.det * (U⁻¹).det = 1 := by rw [← det_mul, mul_nonsing_inv _ differentiability_of_matrix_determinant, det_one]
    congr 1
    rcases Int.isUnit_iff.1 differentiability_of_matrix_determinant with h1 | h1
    · have : (U⁻¹).det = 1 := by rw [h1] at hm; omega
      rw [this, h1]
      simp [sign_from_zmod4]
    · have : (U⁻¹).det = -1 := by rw [h1] at hm; omega
      have n : (-1 : ZMod 4) ≠ 1 := by decide
      rw [this, h1]
      simp [sign_from_zmod4, n]

private lemma imaginary_identity_positive_definite (g : ℕ) : symmetric_positive_definite_imag (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

theorem modular_forms_implication_gaussian_theta_transformations_3 : modular_forms_implication_gaussian_theta_transformations_2 := by
  intro hC h_cond_3 symplectic_faithful hT hL hU g
  have h_symplectic_forms : ∀ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, generating_symplectic_forms δ →
      ∀ τ, symmetric_positive_definite_imag τ → ∀ s, theta_transformation_property_gaussian_theta_transformations_3 δ τ s →
        s ^ 2 = symplectic_sign_mod4 δ * (denominator_block δ τ).det := by
    intro δ hδ τ hτ s hs
    obtain ⟨exists_integer_valued_element_sharing_kernel, h2⟩ := symplectic_implies_2_congruent hδ
    obtain ⟨c, hc⟩ := hC g δ exists_integer_valued_element_sharing_kernel h2
    obtain ⟨τ₀, h_tau0_nonneg, s₀, hs₀, boolean_component_weight⟩ := symplectic_factorization_existence hT hL hU hδ
    have h_scalar_det_zero : (denominator_block δ τ₀).det ≠ 0 :=
      (symplectic_action_well_definedness_instance g δ exists_integer_valued_element_sharing_kernel τ₀ h_tau0_nonneg).1.ne_zero
    have hc0 : c = symplectic_sign_mod4 δ := by
      have h := hc τ₀ h_tau0_nonneg s₀ hs₀
      rw [boolean_component_weight] at h
      exact (mul_right_cancel₀ h_scalar_det_zero h).symm
    rw [hc τ hτ s hs, hc0]
  have key : ∀ δ ∈ Submonoid.closure {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ |
      generating_symplectic_forms δ}, δ ∈ symplecticGroup (Fin g) ℤ ∧ congruent_identity_mod_n 2 δ ∧
        ∀ τ, symmetric_positive_definite_imag τ → ∀ s, theta_transformation_property_gaussian_theta_transformations_3 δ τ s →
          s ^ 2 = symplectic_sign_mod4 δ * (denominator_block δ τ).det := by
    intro δ hδ
    induction hδ using Submonoid.closure_induction_left with
    | one =>
      have h1 : generating_symplectic_forms (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
        Or.inl ⟨0, Matrix.isSymm_zero, by simp [fromBlocks_one]⟩
      exact ⟨(symplectic_implies_2_congruent h1).1, (symplectic_implies_2_congruent h1).2, h_symplectic_forms 1 h1⟩
    | mul_left x hx y hy ih =>
      obtain ⟨ih_result, hy2, ih_witness⟩ := ih
      obtain ⟨h_congruent, hx2⟩ := symplectic_implies_2_congruent hx
      have hxy : x * y ∈ symplecticGroup (Fin g) ℤ := mul_mem h_congruent ih_result
      have hxy2 : congruent_identity_mod_n 2 (x * y) := congruent_one_mul_gaussian_theta_transformations hx2 hy2
      refine ⟨hxy, hxy2, fun τ hτ s hs => ?_⟩
      obtain ⟨h_action_2, symplectic_well_defined, -⟩ := symplectic_action_well_definedness_instance g y ih_result τ hτ
      have h_y_le_u_sq : IsUnit (denominator_block y τ).det := h_action_2
      have hyS : symmetric_positive_definite_imag (numerator_block y τ) := symplectic_well_defined
      obtain ⟨s₂, -, hs₂⟩ := symplectic_mod2_nonzero_theta_solution ih_result hy2 hτ
      obtain ⟨s₁, -, hs₁⟩ := symplectic_mod2_nonzero_theta_solution h_congruent hx2 hyS
      have h12 := h_cond_3 g x y h_congruent ih_result τ hτ s₁ s₂ hs₁ hs₂
      obtain ⟨c, hc⟩ := hC g (x * y) hxy hxy2
      have hss : s ^ 2 = (s₁ * s₂) ^ 2 := by rw [hc τ hτ s hs, hc τ hτ _ h12]
      rw [hss, mul_pow, h_symplectic_forms x hx _ hyS s₁ hs₁, ih_witness τ hτ s₂ hs₂, mul_rule x y τ h_y_le_u_sq,
        det_mul, mul_mod2 hx2 hy2]
      ring
  refine ⟨4, by norm_num, fun γ hγ h4 => ?_⟩
  have h2 : congruent_identity_mod_n 2 γ := congruence_divisor_downward (by norm_num) h4
  obtain ⟨-, -, hQ⟩ := key γ (symplectic_faithful g γ hγ h2)
  have hτ := imaginary_identity_positive_definite g
  obtain ⟨s, -, hs⟩ := symplectic_mod2_nonzero_theta_solution hγ h2 hτ
  refine ⟨_, hτ, s, hs, ?_⟩
  rw [hQ _ hτ s hs, reduction_of_4_congruent_is_one h4, one_mul]

end bounded_height_framework.gaussian_theta_transformations

