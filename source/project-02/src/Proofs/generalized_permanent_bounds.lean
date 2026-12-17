import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

namespace generalized_permanent_and_linear_independence

open Matrix Module

variable {k J : Type} [Field k] {r : ℕ}

theorem exists_nonsingular_sigma [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) :
    ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0 := by
  classical
  have hrk : A.rank = r := by
    simpa using LinearIndependent.rank_matrix (M := A) h
  have htop : Submodule.span k (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrk, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' k A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Basis κ k (Fin r → k) := Basis.mk hli (by rw [homogeneous_submodule_as_span, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent k (A.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hcol)).ne_zero

theorem nonsingular_submatrix_implies_linear_independent (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (h : (A.submatrix id σ).det ≠ 0) : LinearIndependent k A := by
  have hu : IsUnit (A.submatrix id σ) := (Matrix.isUnit_iff_isUnit_det _).mpr h.isUnit
  have height_bound_bilinear : LinearIndependent k (A.submatrix id σ).row := linearIndependent_rows_iff_isUnit.mpr hu
  exact LinearIndependent.of_comp (LinearMap.funLeft k k σ) height_bound_bilinear

variable (v : AbsoluteValue k ℝ) (ω : J → ℝ)

theorem weight_kernel_upper_bound [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J) :
    v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ top_determinant_sup v A ω :=
  le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    (Finite.bddAbove_range _) σ

theorem generalized_permanent_mul_det (g : Matrix (Fin r) (Fin r) k) (A : Matrix (Fin r) J k) :
    top_determinant_sup v (g * A) ω = v g.det * top_determinant_sup v A ω := by
  unfold top_determinant_sup
  rw [Real.mul_iSup_of_nonneg (v.nonneg _)]
  congr 1
  ext σ
  have hs : (g * A).submatrix id σ = g * A.submatrix id σ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hs, det_mul, map_mul, mul_assoc]

theorem generalized_permanent_either_attained_or_zero [Fintype J] (A : Matrix (Fin r) J k) :
    (∃ σ : Fin r → J, top_determinant_sup v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ top_determinant_sup v A ω = 0 := by
  rcases isEmpty_or_nonempty (Fin r → J) with h | h
  · exact Or.inr (Real.iSup_of_isEmpty _)
  · obtain ⟨σ, hσ⟩ :=
      exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det * ∏ j, ω (σ j))
    exact Or.inl ⟨σ, hσ.symm⟩

theorem generalized_permanent_one_le (A : Matrix (Fin r) J k) : 1 ≤ height_bound_valuation_norm_height_bounds v A ω :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left _ _)) (le_max_left _ _)

theorem generalized_permanent_pos_indep [Fintype J] (A : Matrix (Fin r) J k) (h : LinearIndependent k A) (hω : ∀ j, 0 < ω j) :
    0 < top_determinant_sup v A ω := by
  obtain ⟨σ, hσ⟩ := exists_nonsingular_sigma A h
  exact (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => hω (σ j))).trans_le (weight_kernel_upper_bound v ω A σ)

end generalized_permanent_and_linear_independence

open generalized_permanent_and_linear_independence in
theorem index_to_s_subset : statement_a_alias := fun _ _ _ _ _ A =>
  ⟨⟨exists_nonsingular_sigma A, fun ⟨σ, h⟩ => nonsingular_submatrix_implies_linear_independent A σ h⟩,
    fun v ω _ => ⟨fun g => generalized_permanent_mul_det v ω g A, weight_kernel_upper_bound v ω A, generalized_permanent_one_le v ω A, generalized_permanent_either_attained_or_zero v ω A,
      generalized_permanent_pos_indep v ω A⟩⟩

end bounded_height_framework.scheme_height_bounds.binary_tree
