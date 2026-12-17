import Proofs.reduced_basis_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open scoped NNReal

namespace reduced_norm_valuation_bound

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem valuation_det_bound_reduced_norm_valuation_bound (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) :
    b M.det ≤ ∏ i, Finset.univ.sup fun k => b (M i k) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Valuation.map_sum_le b fun σ _ => ?_
  have hs : b (Equiv.Perm.sign σ • ∏ i, M.transpose (σ i) i) = b (∏ i, M.transpose (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, map_prod]
  refine Finset.prod_le_prod fun i _ => ?_
  exact Finset.le_sup (f := fun k => b (M i k)) (Finset.mem_univ (σ i))

theorem matrix_mul_smul_assoc (h g : Matrix (Fin r) (Fin r) Ω) (e : Fin r → V) (i : Fin r) :
    ∑ j, h i j • ∑ k, g j k • e k = ∑ k, (h * g) i k • e k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem degree_as_infimum (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V)
    (g : Matrix (Fin r) (Fin r) Ω) (he : orthogonal_basis b ν e) :
    atom_2 Ω ν (fun i => ∑ j, g i j • e j) =
      ⨅ h : Matrix.SpecialLinearGroup (Fin r) Ω,
        ∏ i, Finset.univ.sup fun k => b ((h.1 * g) i k) := by
  unfold atom_2
  congr 1
  funext h
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [matrix_mul_smul_assoc, he]

theorem sl_reduction_determinant_bound (b : Valuation Ω ℝ≥0) (g : Matrix (Fin r) (Fin r) Ω) :
    ∃ h : Matrix.SpecialLinearGroup (Fin r) Ω,
      ∏ i, Finset.univ.sup (fun k => b ((h.1 * g) i k)) ≤ b g.det := by
  classical
  by_cases hg : g.det = 0
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hg
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw0
    set u : Matrix (Fin r) (Fin r) Ω := Matrix.updateRow 1 k ((w k)⁻¹ • w) with hu
    have det_bound_divisibility : u.det = 1 := by
      rw [hu, ← Matrix.transpose_one, Matrix.updateRow_transpose, Matrix.det_transpose,
        ← Matrix.cramer_apply, Matrix.cramer_one]
      simpa using inv_mul_cancel₀ hk
    refine ⟨⟨u, det_bound_divisibility⟩, ?_⟩
    have height_bound_bilinear : ∀ j, (u * g) k j = 0 := by
      intro j
      have := congr_fun hw j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      simp [hu, Matrix.mul_apply, Matrix.updateRow_self, mul_assoc, ← Finset.mul_sum, this]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [height_bound_bilinear])]
    exact zero_le
  · rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨k⟩⟩
    · exact ⟨1, by simp [Matrix.det_isEmpty]⟩
    have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
    set d : Fin r → Ω := Pi.mulSingle k g.det with hd
    have H_product_rule : ∏ i, d i = g.det := by simp [hd]
    have det_bound_divisibility : (Matrix.diagonal d * g⁻¹).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_diagonal, H_product_rule, Matrix.det_nonsing_inv]
      simpa using mul_inv_cancel₀ hg
    refine ⟨⟨_, det_bound_divisibility⟩, le_of_eq ?_⟩
    have hmul : (Matrix.diagonal d * g⁻¹) * g = Matrix.diagonal d := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    simp only [hmul]
    have hsup : ∀ i, (Finset.univ.sup fun j => b (Matrix.diagonal d i j)) = b (d i) := by
      intro i
      refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
      · by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij]
      · simpa using Finset.le_sup (f := fun j => b (Matrix.diagonal d i j)) (Finset.mem_univ i)
    simp only [hsup, ← map_prod, H_product_rule]

end reduced_norm_valuation_bound

open reduced_norm_valuation_bound in
theorem reduced_basis_determinant_valuation : reduced_basis_det_valuation_prop := by
  intro Ω V _ _ _ b ν r e g he
  rw [degree_as_infimum b ν e g he]
  obtain ⟨h₀, hh₀⟩ := sl_reduction_determinant_bound b g
  refine le_antisymm ((ciInf_le (OrderBot.bddBelow _) h₀).trans hh₀) (le_ciInf fun h => ?_)
  calc b g.det = b (h.1 * g).det := by rw [Matrix.det_mul, h.2, one_mul]
    _ ≤ _ := valuation_det_bound_reduced_norm_valuation_bound b _

end bounded_height_framework.reduced_basis_valuation
