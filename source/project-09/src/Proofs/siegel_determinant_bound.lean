module
public import Proofs.homogeneous_system_bounds
public import Proofs.vandermonde_determinant

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open Function Matrix effective_nullstellensatz_projective effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition.cramer_rule_determinant

namespace siegel_lemma_style_bound

variable {K : Type} [Field K] {κ : Type} {q : ℕ}

theorem determinant_nonvanishing_wronskian_determinant_properties [Fintype κ] (z : κ → K) (y : Fin q → κ → K)
    (hli : LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K)) : ∃ I, wronskian_determinant_effective_nullstellensatz_projective z y I ≠ 0 := by
  classical
  set M : Matrix (Fin (q + 1)) κ K := Matrix.of (Fin.cons z y : Fin (q + 1) → κ → K)
  have hrank : M.rank = q + 1 := by
    have hrows : LinearIndependent K M.row := hli
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrows, Fintype.card_fin]
  have htop : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨ι, a, -, h_deformation, hind⟩ := exists_linearIndependent' K M.col
  rw [htop] at h_deformation
  have : Finite ι := hind.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = q + 1 := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hind h_deformation.ge)
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin (q + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (eval_matrix_vandermonde_determinant_identities z y (a ∘ e)).col := hind.comp e e.injective
  rw [← eval_matrix_det_equals_wronskian, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_cols_iff_isUnit.mp hcols

theorem determinant_scaling_by_pointwise_division (z : κ → K) (y : Fin q → κ → K) (μ : κ → K) (I : Fin (q + 1) → κ) :
    wronskian_determinant_effective_nullstellensatz_projective (fun l => z l / μ l) (fun k l => y k l / μ l) I = wronskian_determinant_effective_nullstellensatz_projective z y I / ∏ t, μ (I t) := by
  have hM : (Matrix.of fun j i =>
      (Fin.cons (fun l => z l / μ l) (fun k l => y k l / μ l) : Fin (q + 1) → κ → K) j (I i)) =
      (Matrix.of fun j i => (Fin.cons z y : Fin (q + 1) → κ → K) j (I i)) *
        Matrix.diagonal fun i => (μ (I i))⁻¹ := by
    ext j i
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases <;> simp [div_eq_mul_inv]
  rw [wronskian_determinant_effective_nullstellensatz_projective, hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem absolute_value_determinant_bound_wronskian_determinant_properties [Fintype κ] (v : AbsoluteValue K ℝ) (z : κ → K) (y : Fin q → κ → K) (b : κ)
    (hp : wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0) (hb : z b ≠ 0) :
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (wronskian_determinant_effective_nullstellensatz_projective z y I) := by
  classical
  obtain ⟨I₁, h_vandermonde_ext, hI₁⟩ := vandermonde_nonvanishing_extension z y b hp hb
  have : Nonempty {J : Fin (q + 1) → κ // J 0 = b} := ⟨⟨I₁, h_vandermonde_ext⟩⟩
  obtain ⟨⟨I, pairing_le_b⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (q + 1) → κ // J 0 = b} => v (wronskian_determinant_effective_nullstellensatz_projective z y J)
  have hpos : 0 < v (wronskian_determinant_effective_nullstellensatz_projective z y I) := (v.pos hI₁).trans_le (hmax ⟨I₁, h_vandermonde_ext⟩)
  have hI : wronskian_determinant_effective_nullstellensatz_projective z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (eval_matrix_vandermonde_determinant_identities z y I)⁻¹ j.succ k.succ, fun j => (eval_matrix_vandermonde_determinant_identities z y I)⁻¹ j.succ 0,
    fun j l => ?_, ?_⟩
  · have height_bound_bilinear : ∑ k, (Matrix.of fun j k : Fin q => (eval_matrix_vandermonde_determinant_identities z y I)⁻¹ j.succ k.succ) j k * y k l +
        (eval_matrix_vandermonde_determinant_identities z y I)⁻¹ j.succ 0 * z l =
        ((eval_matrix_vandermonde_determinant_identities z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (q + 1) → κ → K) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [height_bound_bilinear, vandermonde_column_update_ratio z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, pairing_le_b]⟩
  · have det_bound_divisibility := inverse_minor_det_product (eval_matrix_vandermonde_determinant_identities z y I) (by rwa [eval_matrix_det_equals_wronskian])
    have h_eq_identity : eval_matrix_vandermonde_determinant_identities z y I 0 0 = z b := by simp [eval_matrix_vandermonde_determinant_identities, pairing_le_b]
    rw [eval_matrix_det_equals_wronskian, h_eq_identity] at det_bound_divisibility
    rw [← det_bound_divisibility, map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun J => v (wronskian_determinant_effective_nullstellensatz_projective z y J)).bddAbove I) (v.nonneg _)

end siegel_lemma_style_bound

open siegel_lemma_style_bound

theorem siegel_lemma_style_bound_corollary : siegel_lemma_style_bound := by
  intro K _ v κ _ q z y μ b hli hμ hb
  have hp : wronskian_determinant_effective_nullstellensatz_projective (fun l => z l / μ l) (fun k l => y k l / μ l) ≠ 0 := by
    obtain ⟨I, hI⟩ := determinant_nonvanishing_wronskian_determinant_properties z y hli
    refine Function.ne_iff.mpr ⟨I, ?_⟩
    rw [Pi.zero_apply, determinant_scaling_by_pointwise_division]
    exact div_ne_zero hI (Finset.prod_ne_zero_iff.mpr fun t _ => hμ (I t))
  have hzb : z b / μ b = 1 := by rw [← hb, div_self (hμ b)]
  obtain ⟨G, c, hle, det_bound_divisibility⟩ := absolute_value_determinant_bound_wronskian_determinant_properties v _ _ b hp (by rw [hzb]; exact one_ne_zero)
  refine ⟨G, c, fun j l => ?_, ?_⟩
  · have heq : ∑ k, G j k * y k l + c j * z l = μ l * (∑ k, G j k * (y k l / μ l) + c j * (z l / μ l)) := by
      rw [mul_add, Finset.mul_sum]
      field_simp [hμ l]
    rw [heq, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hle j l)
  · rw [hzb, map_one] at det_bound_divisibility
    simpa only [determinant_scaling_by_pointwise_division, map_div₀, map_prod] using det_bound_divisibility

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
