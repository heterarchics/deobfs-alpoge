module
public import Proofs.sum_log_norm_places

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.main_hypotheses_bundle_main_approximation_theorem
open NumberField Module bounded_height_framework.distance_completeness

variable {F : Type} [Field F] [NumberField F]

private lemma norm_positive (w : valuation_subring_data_reduced_basis_valuation F) (N : ℕ+) : 0 < w.norm ((N : ℕ) : F) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  rcases w with v | v
  · exact pow_pos (v.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx

private lemma log_bound_equals_abs_log_norm (w : valuation_subring_data_reduced_basis_valuation F) (N : ℕ+) :
    Real.log (w.bound N) = |Real.log (w.norm ((N : ℕ) : F))| := by
  have ha := norm_positive w N
  rw [valuation_subring_data_reduced_basis_valuation.bound, abs_eq_max_neg, ← Real.log_inv]
  rcases le_total (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (inv_pos.2 ha) h)]

private lemma log_norm_infinite_place_nat (v : InfinitePlace F) (N : ℕ+) :
    Real.log (valuation_subring_data_reduced_basis_valuation.norm (Sum.inl v : valuation_subring_data_reduced_basis_valuation F) ((N : ℕ) : F)) = v.mult * Real.log (N : ℕ) := by
  simp only [valuation_subring_data_reduced_basis_valuation.norm, InfinitePlace.map_natCast, Real.log_pow]

private lemma norm_finite_place_nat_le_one (v : FinitePlace F) (N : ℕ+) : valuation_subring_data_reduced_basis_valuation.norm (Sum.inr v : valuation_subring_data_reduced_basis_valuation F) ((N : ℕ) : F) ≤ 1 := by
  simp only [valuation_subring_data_reduced_basis_valuation.norm]
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  apply HeightOneSpectrum.adicAbv_natCast_le_one

private lemma sum_log_norm_infinite_places (N : ℕ+) :
    ∑ v : InfinitePlace F, Real.log (valuation_subring_data_reduced_basis_valuation.norm (Sum.inl v : valuation_subring_data_reduced_basis_valuation F) ((N : ℕ) : F)) =
      finrank ℚ F * Real.log (N : ℕ) := by
  simp only [log_norm_infinite_place_nat]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem sum_log_bound_all_places (N : ℕ+) :
    ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hfin : {v : FinitePlace F | valuation_subring_data_reduced_basis_valuation.norm (Sum.inr v : valuation_subring_data_reduced_basis_valuation F) ((N : ℕ) : F) ≠ 1}.Finite :=
    (norm_ne_one_finite hx).preimage Sum.inr_injective.injOn
  have hsupp : (fun v : FinitePlace F => Real.log (valuation_subring_data_reduced_basis_valuation.norm (Sum.inr v : valuation_subring_data_reduced_basis_valuation F) ((N : ℕ) : F))).support.Finite :=
    hfin.subset fun v frame_derivative_formula h => frame_derivative_formula (by beta_reduce; rw [h, Real.log_one])
  have h_log_bound_support : (fun v : FinitePlace F => Real.log (valuation_subring_data_reduced_basis_valuation.bound (Sum.inr v : valuation_subring_data_reduced_basis_valuation F) N)).support.Finite :=
    hfin.subset fun v frame_derivative_formula h => frame_derivative_formula (by beta_reduce; rw [log_bound_equals_abs_log_norm, h, Real.log_one, abs_zero])
  have H_product_rule := sum_log_norm_zero hx
  rw [sum_splits_places _ hsupp, sum_log_norm_infinite_places] at H_product_rule
  have hinl : ∀ v : InfinitePlace F, Real.log (valuation_subring_data_reduced_basis_valuation.bound (Sum.inl v : valuation_subring_data_reduced_basis_valuation F) N) =
      Real.log (valuation_subring_data_reduced_basis_valuation.norm (Sum.inl v : valuation_subring_data_reduced_basis_valuation F) ((N : ℕ) : F)) := fun v => by
    rw [log_bound_equals_abs_log_norm, abs_of_nonneg]
    rw [log_norm_infinite_place_nat]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 N.pos))
  have hinr : ∀ v : FinitePlace F, Real.log (valuation_subring_data_reduced_basis_valuation.bound (Sum.inr v : valuation_subring_data_reduced_basis_valuation F) N) =
      -Real.log (valuation_subring_data_reduced_basis_valuation.norm (Sum.inr v : valuation_subring_data_reduced_basis_valuation F) ((N : ℕ) : F)) := fun v => by
    rw [log_bound_equals_abs_log_norm, abs_of_nonpos (Real.log_nonpos (norm_positive _ N).le (norm_finite_place_nat_le_one v N))]
  rw [sum_splits_places _ h_log_bound_support]
  simp only [hinl, hinr, sum_log_norm_infinite_places, finsum_neg_distrib]
  linarith
end bounded_height_framework.distance_completeness.main_hypotheses_bundle_main_approximation_theorem
