import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.smul_cancellation_equivariance_properties
open Matrix
open Fintype (card)

def homogeneous_dynamical_system (R : Type) [Ring R] : Prop := ∀ (δ : ℕ) (x y : R), 0 < δ → δ • x = δ • y → x = y

theorem reals_nat_smul_cancellable : homogeneous_dynamical_system ℝ := fun δ x y hδ h => by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hδ.ne') h

theorem nat_smul_cancellable_under_restricted_product (morphism_evaluation_at_points : restricted_product_properties) : homogeneous_dynamical_system modular_family_torsion := fun δ x y hδ h => by
  refine sub_eq_zero.mp (morphism_evaluation_at_points.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self]

section alg
variable {κ ι : Type} {R : Type} [Ring R]

theorem matrix_nat_smul_cancellable (hR : homogeneous_dynamical_system R) {X Y : Matrix κ ι R} {δ : ℕ} (hδ : 0 < δ) (h : δ • X = δ • Y) : X = Y := by
  ext i j; exact hR δ _ _ hδ (by simpa using congrFun (congrFun h i) j)

theorem map_commutes_with_smul_smul_cancellation_equivariance_properties (δ : ℕ) (a : Matrix κ ι ℤ) : integer_matrix_cocycle R (δ • a) = δ • integer_matrix_cocycle R a := by ext; simp

theorem matrix_to_real_identity [DecidableEq ι] : integer_matrix_cocycle R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply]

theorem map_commutes_with_transpose (a : Matrix κ ι ℤ) : integer_matrix_cocycle R aᵀ = (integer_matrix_cocycle R a)ᵀ := rfl

theorem map_preserves_pseudo_inverse [Fintype κ] [DecidableEq ι] {a : Matrix ι κ ℤ} {T : Matrix κ ι ℤ} {δ : ℕ} (h : a * T = δ • 1) :
    integer_matrix_cocycle R a * integer_matrix_cocycle R T = δ • 1 := by rw [← int_matrix_cast_mul, h, map_commutes_with_smul_smul_cancellation_equivariance_properties, matrix_to_real_identity]

variable [Fintype ι] [Fintype κ]

theorem adjoint_conjugation_transfer (hR : homogeneous_dynamical_system R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (h2 : A * A' = δ • 1)
    (hc : A * J = J' * A) : A' * J' = J * A' := by
  refine matrix_nat_smul_cancellable hR hδ ?_
  calc δ • (A' * J') = A' * J' * (A * A') := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    _ = A' * (A * J) * A' := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = δ • (J * A') := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem almost_complex_structure_transfer (hR : homogeneous_dynamical_system R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (hc : A * J = J' * A) (left_kernel_of_one_minus_eps : J' * J' = -1) :
    J * J = -1 := by
  refine matrix_nat_smul_cancellable hR hδ ?_
  calc δ • (J * J) = A' * (A * J) * J := by
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = A' * (J' * J') * A := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
    _ = δ • (-1) := by rw [left_kernel_of_one_minus_eps, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h1, smul_neg]

theorem matrix_intertwining_composition {μ : Type} [Fintype μ] {A : Matrix κ ι R} {B : Matrix ι μ R} {J₁ : Matrix μ μ R}
    {J : Matrix ι ι R} {J' : Matrix κ κ R} (hB : B * J₁ = J * B) (hA : A * J = J' * A) :
    A * B * J₁ = J' * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

end alg

section int
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem one_sided_inverse_symmetry {A B : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : A * B = δ • 1) : B * A = δ • 1 := by
  have hd : A.det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, zero_mul, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hδ.ne') this.symm
  have e1 : A.det • (B * A) = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
    calc A.det • (B * A) = (A.adjugate * A) * (B * A) := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = A.adjugate * (A * B) * A := by simp only [Matrix.mul_assoc]
      _ = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
          rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, adjugate_mul, smul_comm]
  ext i j
  exact mul_left_cancel₀ hd (by simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun e1 i) j)

theorem rectangular_one_sided_inverse_symmetry (hc : card ι = card κ) {T : Matrix κ ι ℤ} {a : Matrix ι κ ℤ} {δ : ℕ} (hδ : 0 < δ)
    (h : a * T = δ • 1) : T * a = δ • 1 := by
  let e := Fintype.equivOfCardEq hc
  have h1 : a.submatrix id e * T.submatrix e id = δ • 1 := by
    rw [submatrix_mul_equiv, h, submatrix_id_id]
  have h2 := one_sided_inverse_symmetry hδ h1
  rw [← submatrix_mul T a e id e Function.bijective_id] at h2
  ext i j
  have := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [one_apply] using this

end int

section blocks
variable {ι κ : Type}

theorem int_matrix_to_real_fromBlocks {R : Type} [Ring R] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    integer_matrix_cocycle R (fromBlocks A 0 0 D) = fromBlocks (integer_matrix_cocycle R A) 0 0 (integer_matrix_cocycle R D) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

theorem block_diagonal_posdef_smul_cancellation_equivariance_properties [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have key : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec]
  rw [key]
  by_cases ha : x ∘ Sum.inl = 0
  · have hb : x ∘ Sum.inr ≠ 0 := fun hb => hx (by
      funext i; rcases i with i | i
      exacts [congrFun ha i, congrFun hb i])
    rw [ha]; simpa using hD.dotProduct_mulVec_pos hb
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos ha) (hD.posSemidef.dotProduct_mulVec_nonneg _)

end blocks

section sys
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mem_hom_iff_commutes {L : graded_system Γ ι} {L' : graded_system Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ integer_matrix_cocycle ℝ a * L.j = L'.j * integer_matrix_cocycle ℝ a ∧ ∀ s ∈ Δ, integer_matrix_cocycle modular_family_torsion a * L.ρ s = L'.ρ s * integer_matrix_cocycle modular_family_torsion a :=
  Iff.rfl

theorem disjoint_j_block_diagonal (L : graded_system Γ ι) (L' : graded_system Γ κ) : (L.G_sum L').j = fromBlocks L.j 0 0 L'.j := rfl
theorem disjoint_rho_block_diagonal (L : graded_system Γ ι) (L' : graded_system Γ κ) (s : Γ) : (L.G_sum L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl

theorem saturation_2 (morphism_evaluation_at_points : restricted_product_properties) (L : graded_system Γ ι) (L' : graded_system Γ κ) (Δ : Subgroup Γ) : truncation_cone_approximation (Hom L L' Δ) := by
  unfold truncation_cone_approximation
  intro m a hm ha
  rw [mem_hom_iff_commutes] at ha ⊢
  simp only [map_commutes_with_smul_smul_cancellation_equivariance_properties, Matrix.smul_mul, Matrix.mul_smul] at ha
  exact ⟨matrix_nat_smul_cancellable reals_nat_smul_cancellable hm ha.1, fun s hs => matrix_nat_smul_cancellable (nat_smul_cancellable_under_restricted_product morphism_evaluation_at_points) hm (ha.2 s hs)⟩

theorem equiv_reflexive_smul_cancellation_equivariance_properties (L : graded_system Γ ι) : isometry_condition_complex_torus_lattice L L := by
  unfold isometry_condition_complex_torus_lattice vanishing_degree_property
  exact ⟨rfl, 1, mem_hom_iff_commutes.2 ⟨by rw [matrix_to_real_identity, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [matrix_to_real_identity, Matrix.one_mul, Matrix.mul_one]⟩, 1, one_pos, 1, by simp⟩

theorem equiv_symmetric_smul_cancellation_equivariance_properties (morphism_evaluation_at_points : restricted_product_properties) {L : graded_system Γ ι} {L' : graded_system Γ κ} (h : isometry_condition_complex_torus_lattice L L') : isometry_condition_complex_torus_lattice L' L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  have hb := rectangular_one_sided_inverse_symmetry hc hδ ha
  rw [mem_hom_iff_commutes] at hT
  unfold isometry_condition_complex_torus_lattice vanishing_degree_property
  exact ⟨hc.symm, a, mem_hom_iff_commutes.2 ⟨adjoint_conjugation_transfer reals_nat_smul_cancellable hδ (map_preserves_pseudo_inverse ha) (map_preserves_pseudo_inverse hb) hT.1,
    fun s _ => adjoint_conjugation_transfer (nat_smul_cancellable_under_restricted_product morphism_evaluation_at_points) hδ (map_preserves_pseudo_inverse ha) (map_preserves_pseudo_inverse hb) (hT.2 s (Subgroup.mem_top s))⟩,
    δ, hδ, T, hb⟩

theorem equiv_transitive_smul_cancellation_equivariance_properties {L₁ L : graded_system Γ ι} {L' : graded_system Γ κ} (h₁ : isometry_condition_complex_torus_lattice L₁ L) (h : isometry_condition_complex_torus_lattice L L') : isometry_condition_complex_torus_lattice L₁ L' := by
  obtain ⟨_, T₁, hT₁, δ₁, hδ₁, a₁, ha₁⟩ := h₁
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  rw [mem_hom_iff_commutes] at hT₁ hT
  unfold isometry_condition_complex_torus_lattice vanishing_degree_property
  refine ⟨hc, T * T₁, mem_hom_iff_commutes.2 ⟨?_, fun s hs => ?_⟩, δ * δ₁, Nat.mul_pos hδ hδ₁, a₁ * a, ?_⟩
  · rw [int_matrix_cast_mul]; exact matrix_intertwining_composition hT₁.1 hT.1
  · rw [int_matrix_cast_mul]; exact matrix_intertwining_composition (hT₁.2 s hs) (hT.2 s hs)
  · calc a₁ * a * (T * T₁) = a₁ * (a * T) * T₁ := by simp only [Matrix.mul_assoc]
      _ = (δ * δ₁) • 1 := by
        rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha₁, mul_smul]

theorem equiv_preserves_smul_cancellation_equivariance_properties_2 {L : graded_system Γ ι} {L' : graded_system Γ κ} (h : isometry_condition_complex_torus_lattice L L') (χ : Γ → modular_family_torsion) (hp : hermitian_complex_structure χ L') :
    hermitian_complex_structure χ L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨E', hj, ⟨fourier_parity, implies_euclidean_plane⟩, lie_adj_intertwining⟩ := hp
  rw [mem_hom_iff_commutes] at hT
  unfold hermitian_complex_structure structure_involution_properties is_polarization_pair
  refine ⟨Tᵀ * E' * T, almost_complex_structure_transfer reals_nat_smul_cancellable hδ (map_preserves_pseudo_inverse ha) hT.1 hj, ⟨?_, ?_⟩, fun s => ?_⟩
  · simp [transpose_mul, fourier_parity, Matrix.mul_assoc]
  · have hj2 : L.jᵀ * (integer_matrix_cocycle ℝ T)ᵀ = (integer_matrix_cocycle ℝ T)ᵀ * L'.jᵀ := by
      rw [← transpose_mul, ← transpose_mul, hT.1]
    have e : L.jᵀ * integer_matrix_cocycle ℝ (Tᵀ * E' * T) = (integer_matrix_cocycle ℝ T)ᴴ * (L'.jᵀ * integer_matrix_cocycle ℝ E') * integer_matrix_cocycle ℝ T := by
      calc L.jᵀ * integer_matrix_cocycle ℝ (Tᵀ * E' * T) = L.jᵀ * (integer_matrix_cocycle ℝ T)ᵀ * integer_matrix_cocycle ℝ E' * integer_matrix_cocycle ℝ T := by
            rw [int_matrix_cast_mul, int_matrix_cast_mul, map_commutes_with_transpose]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hj2, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc]
    have inj : Function.Injective (integer_matrix_cocycle ℝ T).mulVec := by
      intro v w hvw
      have := congrArg (integer_matrix_cocycle ℝ a *ᵥ ·) hvw
      simp only [mulVec_mulVec, map_preserves_pseudo_inverse ha, smul_mulVec, one_mulVec] at this
      exact funext fun i => reals_nat_smul_cancellable δ _ _ hδ (by simpa using congrFun this i)
    rw [e]; exact implies_euclidean_plane.conjTranspose_mul_mul_same inj
  · have h1 := hT.2 s (Subgroup.mem_top s)
    have h2 : (L.ρ s)ᵀ * (integer_matrix_cocycle modular_family_torsion T)ᵀ = (integer_matrix_cocycle modular_family_torsion T)ᵀ * (L'.ρ s)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    calc (L.ρ s)ᵀ * integer_matrix_cocycle modular_family_torsion (Tᵀ * E' * T) * L.ρ s
        = (L.ρ s)ᵀ * (integer_matrix_cocycle modular_family_torsion T)ᵀ * integer_matrix_cocycle modular_family_torsion E' * (integer_matrix_cocycle modular_family_torsion T * L.ρ s) := by
          rw [int_matrix_cast_mul, int_matrix_cast_mul, map_commutes_with_transpose]; simp only [Matrix.mul_assoc]
      _ = (integer_matrix_cocycle modular_family_torsion T)ᵀ * ((L'.ρ s)ᵀ * integer_matrix_cocycle modular_family_torsion E' * L'.ρ s) * integer_matrix_cocycle modular_family_torsion T := by
          rw [h2, h1]; simp only [Matrix.mul_assoc]
      _ = χ s • integer_matrix_cocycle modular_family_torsion (Tᵀ * E' * T) := by
          rw [lie_adj_intertwining s, Matrix.mul_smul, Matrix.smul_mul, int_matrix_cast_mul, int_matrix_cast_mul, map_commutes_with_transpose]

theorem equiv_respects_disjoint_union {L L₁ : graded_system Γ ι} {L' L₁' : graded_system Γ κ} (h : isometry_condition_complex_torus_lattice L₁ L) (h' : isometry_condition_complex_torus_lattice L₁' L') :
    isometry_condition_complex_torus_lattice (L₁.G_sum L₁') (L.G_sum L') := by
  obtain ⟨_, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨_, T', hT', δ', h_delta_prime_bound, a', ha'⟩ := h'
  rw [mem_hom_iff_commutes] at hT hT'
  unfold isometry_condition_complex_torus_lattice vanishing_degree_property
  refine ⟨rfl, fromBlocks T 0 0 T', mem_hom_iff_commutes.2 ⟨?_, fun s hs => ?_⟩, δ * δ', Nat.mul_pos hδ h_delta_prime_bound,
    fromBlocks (δ' • a) 0 0 (δ • a'), ?_⟩
  · rw [int_matrix_to_real_fromBlocks, disjoint_j_block_diagonal, disjoint_j_block_diagonal, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.1, hT'.1]
  · rw [int_matrix_to_real_fromBlocks, disjoint_rho_block_diagonal, disjoint_rho_block_diagonal, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.2 s hs, hT'.2 s hs]
  · have e1 : δ' • a * T = (δ * δ') • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.smul_mul, ha, smul_smul, Nat.mul_comm]
    have e2 : δ • a' * T' = (δ * δ') • (1 : Matrix κ κ ℤ) := by rw [Matrix.smul_mul, ha', smul_smul]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e1, e2]
    rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero]

theorem equiv_preserves_smul_cancellation_equivariance_properties_3 {L : graded_system Γ ι} {L' : graded_system Γ κ} (χ : Γ → modular_family_torsion) (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ)
    (h : structure_involution_properties χ L E) (h' : structure_involution_properties χ L' E') : structure_involution_properties χ (L.G_sum L') (fromBlocks E 0 0 E') := by
  obtain ⟨hj, ⟨fourier_parity, implies_euclidean_plane⟩, lie_adj_intertwining⟩ := h
  obtain ⟨hj', ⟨hj_bound, hj_component⟩, third_witness⟩ := h'
  unfold structure_involution_properties is_polarization_pair
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [disjoint_j_block_diagonal, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [hj, hj']
  · rw [fromBlocks_transpose, fourier_parity, hj_bound, fromBlocks_neg]; simp
  · have e : (fromBlocks L.j 0 0 L'.j)ᵀ * (fromBlocks E 0 0 E').map (Int.cast : ℤ → ℝ) =
        fromBlocks (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) 0 0 (L'.jᵀ * E'.map (Int.cast : ℤ → ℝ)) := by
      rw [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]; simp
    rw [disjoint_j_block_diagonal, e]; exact block_diagonal_posdef_smul_cancellation_equivariance_properties implies_euclidean_plane hj_component
  · rw [disjoint_rho_block_diagonal, int_matrix_to_real_fromBlocks, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [lie_adj_intertwining s, third_witness s]

end sys
end complex_torus_lattice.P.smul_cancellation_equivariance_properties

open complex_torus_lattice.P.smul_cancellation_equivariance_properties in
theorem complex_torus_lattice.P.main_result_block_matrix_equivalence (h_restricted_prod : complex_torus_lattice.restricted_product_properties) : complex_torus_lattice.elliptic_torsion_conjecture := by
  unfold complex_torus_lattice.elliptic_torsion_conjecture complex_torus_lattice.paired_orthogonality
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨fun Δ => saturation_2 h_restricted_prod L L' Δ, equiv_reflexive_smul_cancellation_equivariance_properties L,
    fun h => ⟨equiv_symmetric_smul_cancellation_equivariance_properties h_restricted_prod h, fun L₁ h₁ => equiv_transitive_smul_cancellation_equivariance_properties h₁ h, fun χ hp => equiv_preserves_smul_cancellation_equivariance_properties_2 h χ hp⟩,
    fun L₁ L₁' h₁ h₁' => equiv_respects_disjoint_union h₁ h₁', fun χ E E' hE h_k_exists_2 => equiv_preserves_smul_cancellation_equivariance_properties_3 χ E E' hE h_k_exists_2⟩
