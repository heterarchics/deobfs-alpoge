import Proofs.hermitian_trace_subalgebra
import Proofs.polarization_effective_bound

namespace matrix_quadratic_forms_2

open Matrix bounded_star_subalgebra

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

section
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

private def curry_pair_fn (M : Matrix ι ι (Matrix κ κ S)) : Matrix (κ × ι) (κ × ι) S := of fun p q => M p.2 q.2 p.1 q.1

omit [DecidableEq κ] [DecidableEq ι] in
private theorem block_to_scalar_mul_hom (M M' : Matrix ι ι (Matrix κ κ S)) : curry_pair_fn (M * M') = curry_pair_fn M * curry_pair_fn M' := by
  ext p q
  simp [curry_pair_fn, mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] in
private theorem block_to_scalar_bijective : Function.Bijective (curry_pair_fn : Matrix ι ι (Matrix κ κ S) → _) :=
  ⟨fun _ _ e => by ext i k a b; exact congrFun₂ e (a, i) (b, k),
    fun T => ⟨of fun i k => of fun a b => T (a, i) (b, k), rfl⟩⟩

omit [Fintype κ] [DecidableEq κ] [Fintype ι] in
private theorem block_to_scalar_diagonal_eq_block_diag (A : Matrix κ κ S) :
    curry_pair_fn (diagonal fun _ : ι => A) = blockDiagonal fun _ => A := by
  ext p q
  simp only [curry_pair_fn, of_apply, diagonal_apply, blockDiagonal_apply]
  split_ifs <;> rfl

private theorem matrix_integrality_from_intertwining {T : Matrix κ κ ℤ} :
    T ∈ integer_centralizer_subring j ↔ j * T.map ((↑) : ℤ → ℝ) = T.map ((↑) : ℤ → ℝ) * j := by
  simp only [integer_centralizer_subring, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rfl

private theorem block_commute_with_complex_structure_iff {M : Matrix ι ι (Matrix κ κ ℤ)} :
    curry_pair_fn M ∈ integer_centralizer_subring (blockDiagonal fun _ : ι => j) ↔ ∀ i k, M i k ∈ integer_centralizer_subring j := by
  have e : (curry_pair_fn M).map ((↑) : ℤ → ℝ) = curry_pair_fn (M.map fun A => A.map (↑)) := rfl
  rw [matrix_integrality_from_intertwining, e, ← block_to_scalar_diagonal_eq_block_diag, ← block_to_scalar_mul_hom, ← block_to_scalar_mul_hom, block_to_scalar_bijective.1.eq_iff, ← ext_iff]
  simp only [diagonal_mul, mul_diagonal, map_apply, matrix_integrality_from_intertwining]

omit [DecidableEq κ] in
private theorem block_diag_pos_def_matrix_quadratic_forms {P : Matrix κ κ ℝ} (h : P.PosDef) : (blockDiagonal fun _ : ι => P).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_blockDiagonal_iff.2 fun _ => h.1) fun x hx => ?_
  have e : star x ⬝ᵥ (blockDiagonal fun _ : ι => P) *ᵥ x =
      ∑ i, star (fun a => x (a, i)) ⬝ᵥ P *ᵥ fun a => x (a, i) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type_right, blockDiagonal_apply]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  rw [e]
  exact Finset.sum_pos' (fun _ _ => h.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨p.2, Finset.mem_univ _, h.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, hp⟩)⟩

private theorem valid_polarization_structure.shifted_n (h : valid_polarization_structure j E) :
    valid_polarization_structure (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) where
  square := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
    simp only [h.square]
    rfl
  alternating := by
    rw [blockDiagonal_transpose, ← blockDiagonal_neg]
    simp only [h.alternating]
    rfl
  positive := by
    rw [blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
    exact block_diag_pos_def_matrix_quadratic_forms h.positive
  det_is_unit_5 := by
    rw [det_blockDiagonal]
    exact IsUnit.prod_univ_iff.2 fun _ => h.det_is_unit_5

end

private theorem valid_polarization_structure.approx_scalar_family (h : valid_polarization_structure j E) {F Γ : Matrix κ κ ℤ} {d : ℕ} (hd : d ≠ 0)
    (hΓ : Γ ∈ integer_centralizer_subring j) (hF : IsUnit F.det) (alt : Fᵀ = -F) (e : d • F = Γᵀ * E * Γ) : valid_polarization_structure j F := by
  refine ⟨h.square, alt, ?_, hF⟩
  have det_bound_divisibility : Γ.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hd)) hF.ne_zero this
  have hinj : Function.Injective (Γ.map ((↑) : ℤ → ℝ)).mulVec := by
    refine mulVec_injective_of_det_ne_zero ?_
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 det_bound_divisibility
  have e' : (d : ℝ) • F.map ((↑) : ℤ → ℝ) = (Γ.map (↑))ᵀ * E.map (↑) * Γ.map (↑) := by
    ext a b
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ e a b)
    simpa [mul_apply] using this
  have hpos := (h.positive.conjTranspose_mul_mul_same hinj).smul (inv_pos.2 (Nat.cast_pos.2 hd.bot_lt : (0 : ℝ) < d))
  rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, matrix_integrality_from_intertwining.1 hΓ, transpose_mul,
    mul_assoc jᵀ, mul_assoc jᵀ, ← e', Matrix.mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 hd)] at hpos

theorem equivalence_under_conjugation_matrix_quadratic_forms.block_diagonal_preserves_property_matrix_quadratic_forms {ι : Type} [Fintype ι] [DecidableEq ι] (h : valid_polarization_structure j E) [StarRing (integer_centralizer_subring j)]
    (hs : ∀ x : integer_centralizer_subring j, E * (star x).1 = x.1ᵀ * E) (hN : equivalence_under_conjugation_matrix_quadratic_forms (blockDiagonal fun _ : ι => j) N) :
    exists_conjugate_pair (integer_centralizer_subring j) ι N := by
  intro q hq
  let Ψ : Matrix ι ι (integer_centralizer_subring j) → Matrix (κ × ι) (κ × ι) ℤ := fun x => curry_pair_fn (x.map (integer_centralizer_subring j).subtype)
  have hP : valid_polarization_structure (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) := h.shifted_n
  set D : Matrix (κ × ι) (κ × ι) ℤ := blockDiagonal fun _ : ι => E with hD
  have hmul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y := fun x y => by simp only [Ψ, Matrix.map_mul, block_to_scalar_mul_hom]
  have house_one_le_one_house_function_and_theta_polynomials : Ψ 1 = 1 := by
    simp only [Ψ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (block_to_scalar_diagonal_eq_block_diag 1).trans blockDiagonal_one
  have hmem : ∀ x, Ψ x ∈ integer_centralizer_subring (blockDiagonal fun _ : ι => j) := fun x => block_commute_with_complex_structure_iff.2 fun i k => (x i k).2
  have h_nonzero_points_sum : ∀ x, D * Ψ xᴴ = (Ψ x)ᵀ * D := fun x => by
    have e : (Ψ x)ᵀ = curry_pair_fn (of fun i k => (x k i).1ᵀ) := rfl
    rw [e, hD, ← block_to_scalar_diagonal_eq_block_diag, ← block_to_scalar_mul_hom, ← block_to_scalar_mul_hom]
    congr 1
    ext1 i k
    rw [diagonal_mul, mul_diagonal]
    exact hs (x k i)
  obtain ⟨a, b, hab, U, hU, e⟩ := hN (fun k => D * Ψ (q k)) fun k => by
    obtain ⟨hu, hh, d, γ, hd, e⟩ := hq k
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine hP.approx_scalar_family hd (hmem γ) ?_ ?_ ?_
    · rw [det_mul]
      refine hP.det_is_unit_5.mul (IsUnit.of_mul_eq_one (Ψ y).det ?_)
      rw [← det_mul, ← hmul, hy, house_one_le_one_house_function_and_theta_polynomials, det_one]
    · rw [transpose_mul, hP.alternating, Matrix.mul_neg, ← h_nonzero_points_sum, hh]
    · rw [← h_nonzero_points_sum, mul_assoc, ← hmul, ← e, ← mul_smul_comm]
      rfl
  obtain ⟨M, rfl⟩ := block_to_scalar_bijective.2 U
  let u : Matrix ι ι (integer_centralizer_subring j) := of fun i k => ⟨M i k, block_commute_with_complex_structure_iff.1 hU i k⟩
  refine ⟨a, b, hab, u, ?_⟩
  rw [show curry_pair_fn M = Ψ u from rfl, ← mul_assoc, ← h_nonzero_points_sum, mul_assoc, mul_assoc, ← hmul, ← hmul,
    ((isUnit_iff_isUnit_det D).2 hP.det_is_unit_5).mul_right_inj, ← mul_assoc] at e
  exact map_injective Subtype.val_injective (block_to_scalar_bijective.1 e)

end matrix_quadratic_forms_2
