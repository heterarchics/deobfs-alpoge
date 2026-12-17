import Mathlib
import Proofs.lattice_matrix_transfer

set_option autoImplicit false

namespace complex_torus_lattice.P.positive_definite_transfer
open complex_torus_lattice Matrix
open scoped Kronecker

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem homogeneous_poly_eval_char {L : graded_system Γ ι} {L' : graded_system Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ (integer_matrix_cocycle ℝ a * L.j = L'.j * integer_matrix_cocycle ℝ a ∧ ∀ s ∈ Δ, integer_matrix_cocycle modular_family_torsion a * L.ρ s = L'.ρ s * integer_matrix_cocycle modular_family_torsion a) := Iff.rfl

theorem hom_trivial_subgroup_equivariance {L : graded_system Γ ι} {L' : graded_system Γ κ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' ⊥ ↔ integer_matrix_cocycle ℝ a * L.j = L'.j * integer_matrix_cocycle ℝ a := by
  rw [homogeneous_poly_eval_char]
  refine ⟨And.left, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]

theorem map_integer_scalar_matrix {R : Type} [Ring R] (n : ℕ) (a : Matrix κ ι ℤ) : integer_matrix_cocycle R (n • a) = n • integer_matrix_cocycle R a := by
  ext; simp

theorem matrix_to_real_identity {R : Type} [Ring R] : integer_matrix_cocycle R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem rep_inverse_mul_self (L : graded_system Γ ι) (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem real_matrix_scalar_cancel {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ℝ) (h : d • X = d • Y) : X = Y := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

theorem complex_matrix_scalar_cancel (restricted_product_properties_main : restricted_product_properties) {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n modular_family_torsion) (h : d • X = d • Y) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply] at this
  refine sub_eq_zero.1 (restricted_product_properties_main.2.1 (d : ℤ) (X i j - Y i j) (by exact_mod_cast hd.ne') ?_)
  rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ, this, sub_self]

theorem integer_matrix_divisibility_from_complex (restricted_product_properties_main : restricted_product_properties) {m n : Type} (d : ℕ) (a : Matrix m n ℤ) (M : Matrix m n modular_family_torsion) (h : integer_matrix_cocycle modular_family_torsion a = d • M) :
    ∃ c : Matrix m n ℤ, a = d • c := by
  have hd : ∀ i j, (d : ℤ) ∣ a i j := fun i j => restricted_product_properties_main.2.2.2.1 d (a i j) (M i j) (by
    have := congr_fun (congr_fun h i) j
    simp only [integer_matrix_cocycle, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Nat.cast_smul_eq_nsmul ℤ, ← this])
  choose c hc using hd
  exact ⟨of c, by ext i j; simp [hc i j]⟩

theorem normalizer_transitivity (restricted_product_properties_main : restricted_product_properties) (L : graded_system Γ ι) (L' : graded_system Γ κ) (hI : isometry_condition_complex_torus_lattice L L') (hN : compatible_tau_lie L' L') : compatible_tau_lie L L := by
  obtain ⟨hcard, T, hT, δ, hδ, T', hT'⟩ := hI
  have hTT' : T * T' = δ • 1 := by
    have h_delta_nonneg_2 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ : ℚ)⁻¹ • integer_matrix_cocycle ℚ T') * integer_matrix_cocycle ℚ T = 1 := by
      rw [Matrix.smul_mul, ← int_matrix_cast_mul, hT', map_integer_scalar_matrix, matrix_to_real_identity, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ h_delta_nonneg_2, one_smul]
    have h2 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 h1
    rw [Matrix.mul_smul, ← int_matrix_cast_mul] at h2
    have h3 : integer_matrix_cocycle ℚ (T * T') = integer_matrix_cocycle ℚ (δ • (1 : Matrix κ κ ℤ)) := by
      rw [map_integer_scalar_matrix, matrix_to_real_identity, ← Nat.cast_smul_eq_nsmul ℚ, ← h2, smul_smul, mul_inv_cancel₀ h_delta_nonneg_2, one_smul]
    ext i j
    have := congr_fun (congr_fun h3 i) j
    exact Int.cast_injective (α := ℚ) (by simpa only [integer_matrix_cocycle, Matrix.map_apply] using this)
  have e1 : ∀ (R : Type) [Ring R], integer_matrix_cocycle R T' * integer_matrix_cocycle R T = δ • (1 : Matrix ι ι R) := fun R _ => by
    rw [← int_matrix_cast_mul, hT', map_integer_scalar_matrix, matrix_to_real_identity]
  have e2 : ∀ (R : Type) [Ring R], integer_matrix_cocycle R T * integer_matrix_cocycle R T' = δ • (1 : Matrix κ κ R) := fun R _ => by
    rw [← int_matrix_cast_mul, hTT', map_integer_scalar_matrix, matrix_to_real_identity]
  have analytic_approx_2 : integer_matrix_cocycle ℝ T * L.j = L'.j * integer_matrix_cocycle ℝ T := (homogeneous_poly_eval_char.1 hT).1
  have iterated_tower_bounds_3 : ∀ s, integer_matrix_cocycle modular_family_torsion T * L.ρ s = L'.ρ s * integer_matrix_cocycle modular_family_torsion T := fun s => (homogeneous_poly_eval_char.1 hT).2 s (Subgroup.mem_top s)
  have not_in_t1 : integer_matrix_cocycle ℝ T' * L'.j = L.j * integer_matrix_cocycle ℝ T' := by
    apply real_matrix_scalar_cancel δ hδ
    calc δ • (integer_matrix_cocycle ℝ T' * L'.j) = integer_matrix_cocycle ℝ T' * L'.j * (integer_matrix_cocycle ℝ T * integer_matrix_cocycle ℝ T') := by
          rw [e2, Matrix.mul_smul, Matrix.mul_one]
      _ = integer_matrix_cocycle ℝ T' * (integer_matrix_cocycle ℝ T * L.j) * integer_matrix_cocycle ℝ T' := by rw [analytic_approx_2]; simp only [Matrix.mul_assoc]
      _ = (integer_matrix_cocycle ℝ T' * integer_matrix_cocycle ℝ T) * L.j * integer_matrix_cocycle ℝ T' := by simp only [Matrix.mul_assoc]
      _ = δ • (L.j * integer_matrix_cocycle ℝ T') := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  intro s a ha
  rw [hom_trivial_subgroup_equivariance] at ha
  have hb : T * a * T' ∈ Hom L' L' ⊥ := by
    rw [hom_trivial_subgroup_equivariance, int_matrix_cast_mul, int_matrix_cast_mul]
    simp only [Matrix.mul_assoc]
    rw [not_in_t1, ← Matrix.mul_assoc (integer_matrix_cocycle ℝ a), ha]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (integer_matrix_cocycle ℝ T) L.j, analytic_approx_2]
    simp only [Matrix.mul_assoc]
  obtain ⟨b', hb', hbs⟩ := hN s _ hb
  have h_equivariant := hom_trivial_subgroup_equivariance.1 hb'
  have key : integer_matrix_cocycle modular_family_torsion (T' * b' * T) * L.ρ s = (δ * δ) • (L.ρ s * integer_matrix_cocycle modular_family_torsion a) := by
    rw [int_matrix_cast_mul, int_matrix_cast_mul]
    calc integer_matrix_cocycle modular_family_torsion T' * integer_matrix_cocycle modular_family_torsion b' * integer_matrix_cocycle modular_family_torsion T * L.ρ s = integer_matrix_cocycle modular_family_torsion T' * (integer_matrix_cocycle modular_family_torsion b' * L'.ρ s) * integer_matrix_cocycle modular_family_torsion T := by
          simp only [Matrix.mul_assoc, iterated_tower_bounds_3]
      _ = integer_matrix_cocycle modular_family_torsion T' * (L'.ρ s * integer_matrix_cocycle modular_family_torsion (T * a * T')) * integer_matrix_cocycle modular_family_torsion T := by rw [hbs]
      _ = (integer_matrix_cocycle modular_family_torsion T' * (L'.ρ s * integer_matrix_cocycle modular_family_torsion T)) * integer_matrix_cocycle modular_family_torsion a * (integer_matrix_cocycle modular_family_torsion T' * integer_matrix_cocycle modular_family_torsion T) := by
          rw [int_matrix_cast_mul, int_matrix_cast_mul]; simp only [Matrix.mul_assoc]
      _ = (δ * δ) • (L.ρ s * integer_matrix_cocycle modular_family_torsion a) := by
          rw [← iterated_tower_bounds_3, ← Matrix.mul_assoc (integer_matrix_cocycle modular_family_torsion T'), e1 modular_family_torsion]
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have graded_eigenvector_fixed : integer_matrix_cocycle modular_family_torsion (T' * b' * T) = (δ * δ) • (L.ρ s * integer_matrix_cocycle modular_family_torsion a * L.ρ s⁻¹) := by
    calc integer_matrix_cocycle modular_family_torsion (T' * b' * T) = integer_matrix_cocycle modular_family_torsion (T' * b' * T) * (L.ρ s * L.ρ s⁻¹) := by rw [rep_inverse_mul_self, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]
  obtain ⟨c, hc⟩ := integer_matrix_divisibility_from_complex restricted_product_properties_main (δ * δ) _ _ graded_eigenvector_fixed
  have hc0 : integer_matrix_cocycle ℝ (T' * b' * T) * L.j = L.j * integer_matrix_cocycle ℝ (T' * b' * T) := by
    rw [int_matrix_cast_mul, int_matrix_cast_mul]
    simp only [Matrix.mul_assoc]
    rw [analytic_approx_2, ← Matrix.mul_assoc (integer_matrix_cocycle ℝ b'), h_equivariant, Matrix.mul_assoc, ← Matrix.mul_assoc (integer_matrix_cocycle ℝ T'), not_in_t1]
    simp only [Matrix.mul_assoc]
  refine ⟨c, hom_trivial_subgroup_equivariance.2 ?_, ?_⟩
  · apply real_matrix_scalar_cancel (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← map_integer_scalar_matrix, ← hc]
    exact hc0
  · apply complex_matrix_scalar_cancel restricted_product_properties_main (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← key, hc, map_integer_scalar_matrix, Matrix.smul_mul]

theorem normalizer_of_direct_sum (L : graded_system Γ ι) (L' : graded_system Γ κ) (h1 : compatible_tau_lie L L) (h2 : compatible_tau_lie L L') (h3 : compatible_tau_lie L' L) (h4 : compatible_tau_lie L' L') :
    compatible_tau_lie (L.G_sum L') (L.G_sum L') := by
  intro s a ha
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, a = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks a).symm⟩
  have hj : (L.G_sum L').j = fromBlocks L.j 0 0 L'.j := rfl
  have hr : (L.G_sum L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl
  rw [hom_trivial_subgroup_equivariance, hj] at ha
  simp only [integer_matrix_cocycle, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at ha
  rw [fromBlocks_inj] at ha
  obtain ⟨hA, hB, hC, hD⟩ := ha
  obtain ⟨A', hA', eA⟩ := h1 s A (hom_trivial_subgroup_equivariance.2 hA)
  obtain ⟨B', hB', eB⟩ := h3 s B (hom_trivial_subgroup_equivariance.2 hB)
  obtain ⟨C', hC', inverse_twelve_k_sq⟩ := h2 s C (hom_trivial_subgroup_equivariance.2 hC)
  obtain ⟨D', hD', scaled_product_param⟩ := h4 s D (hom_trivial_subgroup_equivariance.2 hD)
  refine ⟨fromBlocks A' B' C' D', hom_trivial_subgroup_equivariance.2 ?_, ?_⟩
  · rw [hj]
    simp only [integer_matrix_cocycle, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨hom_trivial_subgroup_equivariance.1 hA', hom_trivial_subgroup_equivariance.1 hB', hom_trivial_subgroup_equivariance.1 hC', hom_trivial_subgroup_equivariance.1 hD'⟩
  · rw [hr]
    simp only [integer_matrix_cocycle, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨eA, eB, inverse_twelve_k_sq, scaled_product_param⟩

section pow
variable {μ : Type} [Fintype μ] [DecidableEq μ]

def main_existence_theorem_homogeneous_approximation_4 {R : Type} (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) : Matrix ι ι R := of fun k k' => X (k, p) (k', q)

theorem block_components_determine_matrix {R : Type} {X Y : Matrix (ι × μ) (ι × μ) R} (h : ∀ p q, main_existence_theorem_homogeneous_approximation_4 X p q = main_existence_theorem_homogeneous_approximation_4 Y p q) : X = Y := by
  ext ⟨i, p⟩ ⟨i', q⟩
  exact congr_fun (congr_fun (h p q) i) i'

theorem block_diag_left_mul_block_component {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    main_existence_theorem_homogeneous_approximation_4 (blockDiagonal B * X) p q = B p * main_existence_theorem_homogeneous_approximation_4 X p q := by
  ext i i'
  simp only [main_existence_theorem_homogeneous_approximation_4, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem block_diag_right_mul_block_component {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    main_existence_theorem_homogeneous_approximation_4 (X * blockDiagonal B) p q = main_existence_theorem_homogeneous_approximation_4 X p q * B q := by
  ext i i'
  simp only [main_existence_theorem_homogeneous_approximation_4, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem commute_matrix_index_map {R : Type} [Ring R] (X : Matrix (ι × μ) (ι × μ) ℤ) (p q : μ) :
    main_existence_theorem_homogeneous_approximation_4 (integer_matrix_cocycle R X) p q = integer_matrix_cocycle R (main_existence_theorem_homogeneous_approximation_4 X p q) := by
  ext; rfl

theorem pow_j_is_block_diagonal_profinite_integer_matrix_evaluation (L : graded_system Γ ι) : (L.pow μ).j = blockDiagonal fun _ => L.j := rfl
theorem pow_rho_is_block_diagonal_profinite_integer_matrix_evaluation (L : graded_system Γ ι) (s : Γ) : (L.pow μ).ρ s = blockDiagonal fun _ => L.ρ s := rfl

theorem pow_preserves_equivalence (L : graded_system Γ ι) (h : compatible_tau_lie L L) : compatible_tau_lie (L.pow μ) (L.pow μ) := by
  intro s a ha
  rw [hom_trivial_subgroup_equivariance, pow_j_is_block_diagonal_profinite_integer_matrix_evaluation] at ha
  have hb : ∀ p q, ∃ b ∈ Hom L L ⊥, L.ρ s * integer_matrix_cocycle modular_family_torsion (main_existence_theorem_homogeneous_approximation_4 a p q) = integer_matrix_cocycle modular_family_torsion b * L.ρ s := by
    intro p q
    refine h s _ (hom_trivial_subgroup_equivariance.2 ?_)
    have := congrArg (fun X => main_existence_theorem_homogeneous_approximation_4 X p q) ha
    simpa only [block_diag_right_mul_block_component, block_diag_left_mul_block_component, commute_matrix_index_map] using this
  choose b hb hbs using hb
  let a' : Matrix (ι × μ) (ι × μ) ℤ := fun x y => b x.2 y.2 x.1 y.1
  have h_reindex : ∀ p q, main_existence_theorem_homogeneous_approximation_4 a' p q = b p q := fun p q => by ext; rfl
  refine ⟨a', hom_trivial_subgroup_equivariance.2 ?_, ?_⟩
  · rw [pow_j_is_block_diagonal_profinite_integer_matrix_evaluation]
    refine block_components_determine_matrix fun p q => ?_
    rw [block_diag_right_mul_block_component, block_diag_left_mul_block_component, commute_matrix_index_map, h_reindex]
    exact hom_trivial_subgroup_equivariance.1 (hb p q)
  · rw [pow_rho_is_block_diagonal_profinite_integer_matrix_evaluation]
    refine block_components_determine_matrix fun p q => ?_
    rw [block_diag_right_mul_block_component, block_diag_left_mul_block_component, commute_matrix_index_map, commute_matrix_index_map, h_reindex]
    exact hbs p q

theorem pow_preserves_character_property (χ : Γ → modular_family_torsion) (L : graded_system Γ ι) (h : hermitian_complex_structure χ L) : hermitian_complex_structure χ (L.pow μ) := by
  obtain ⟨E, hj, ⟨hE, hpos⟩, hs⟩ := h
  refine ⟨blockDiagonal fun _ => E, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [pow_j_is_block_diagonal_profinite_integer_matrix_evaluation, ← blockDiagonal_mul, hj]
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q <;> by_cases hi : i = i' <;> simp [blockDiagonal_apply, Matrix.one_apply, hp, hi]
  · have h_k_exists_2 : ∀ i i', E i' i = -E i i' := fun i i' => by
      simpa using congr_fun (congr_fun hE i) i'
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q
    · subst hp; simpa [blockDiagonal_apply] using h_k_exists_2 i i'
    · simp [blockDiagonal_apply, hp, Ne.symm hp]
  · have e : (L.pow μ).jᵀ * (blockDiagonal fun _ : μ => E).map (Int.cast : ℤ → ℝ) =
        (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix μ μ ℝ) := by
      rw [pow_j_is_block_diagonal_profinite_integer_matrix_evaluation, blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
      ext ⟨i, p⟩ ⟨i', q⟩
      by_cases hp : p = q <;> simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, hp]
    rw [e]
    exact hpos.kronecker PosDef.one
  · have hm : integer_matrix_cocycle modular_family_torsion (blockDiagonal fun _ : μ => E) = blockDiagonal fun _ => integer_matrix_cocycle modular_family_torsion E :=
      blockDiagonal_map _ _ Int.cast_zero
    rw [hm, pow_rho_is_block_diagonal_profinite_integer_matrix_evaluation, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1
    funext p
    exact hs s

end pow
end
end complex_torus_lattice.P.positive_definite_transfer

theorem complex_torus_lattice.P.main_theorem_assembly_4 (restricted_product_properties_main : complex_torus_lattice.restricted_product_properties) (h_elliptic_torsion_2 : complex_torus_lattice.elliptic_torsion_conjecture) : complex_torus_lattice.positive_definite_transfer := by
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨complex_torus_lattice.P.positive_definite_transfer.normalizer_transitivity restricted_product_properties_main L L', complex_torus_lattice.P.positive_definite_transfer.normalizer_of_direct_sum L L',
    fun μ _ _ => ⟨complex_torus_lattice.P.positive_definite_transfer.pow_preserves_equivalence L, fun χ => complex_torus_lattice.P.positive_definite_transfer.pow_preserves_character_property χ L⟩⟩
