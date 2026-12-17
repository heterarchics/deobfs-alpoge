import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.Pair.house_bound_transfer

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [alg_closed_char_zero_with_transcendental_ext k F]
  [alg_closed_char_zero_with_transcendental_ext k F']

theorem valuation_zero_at_zero_valuation_residue_field_approximation (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) : P.val (0 : F) = 0 := by
  have h := P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (0 : k)
  rwa [map_zero] at h

theorem valuation_one_implies_root (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (h : P.upper_tail_sup 1 a) :
    P.val a = 0 :=
  P.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (by simpa using h)

theorem valuation_nonzero_root_implies_nonzero_val (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0)
    (h : P.to_fin_conversion a = 0) : P.val a ≠ 0 := by
  intro frame_derivative_formula
  have h1 := P.val_residue_exists hL.val_residue_approx (Or.inr h.ge : P.upper_tail_sup 0 a)
  rw [frame_derivative_formula, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha h1
  · omega

theorem valuation_zero_root_implies_value_one (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : P.upper_tail_sup 0 a)
    (h : P.val a = 0) : P.upper_tail_sup 1 a := by
  simpa [h] using P.val_residue_exists hL.val_residue_approx ha

theorem smul_fst_commutes (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : P.upper_tail_sup 0 a) (c : k) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.valuation_val_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx
    (P.zero_algebraMap hL.trivial_on_base c) ha, P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx]

theorem valuation_submodule_power_induction (hL : conjecture_bundle_reduced_basis_valuation) (U : Submodule k (F × F')) (x : valuation_subring_data_reduced_basis_valuation k F) (y : valuation_subring_data_reduced_basis_valuation k F')
    (w : F') (a b : k) (hU : ∀ u ∈ U, x.upper_tail_sup 0 u.1 ∧ y.upper_tail_sup 0 (u.2 * w))
    (hab : ∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) (n : ℕ) :
    ∀ q ∈ U ^ n, x.upper_tail_sup 0 q.1 ∧ y.upper_tail_sup 0 (q.2 * w ^ n) ∧
      a ^ n * y.val (q.2 * w ^ n) = b ^ n * x.val q.1 := by
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hL.multiplicative_to_additive_valuation
  have hC := hL.trivial_on_base
  have hV := hL.val_residue_approx
  induction n with
  | zero =>
    intro q hq
    rw [pow_zero] at hq
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hq
    simp only [Prod.algebraMap_apply, pow_zero, mul_one, one_mul]
    refine ⟨x.zero_algebraMap hC c, y.zero_algebraMap hC c, ?_⟩
    rw [x.val_algebraMap_eq_id hM hA hC hV, y.val_algebraMap_eq_id hM hA hC hV]
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun q hq u hu => ?_) (fun q r hq hr => ?_)
    · obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := ih q hq
      obtain ⟨hu1, hu2⟩ := hU u hu
      have e2 : (q * u).2 * w ^ (n + 1) = q.2 * w ^ n * (u.2 * w) := by
        rw [Prod.snd_mul, pow_succ]; ring
      rw [e2, Prod.fst_mul]
      refine ⟨by simpa using x.field_valuation_mul hM integral_valued_implies_bounded_denominator hu1, by simpa using y.field_valuation_mul hM norm_inv_two_rat_le_one hu2, ?_⟩
      rw [y.valuation_val_mul hM hA hC hV norm_inv_two_rat_le_one hu2, x.valuation_val_mul hM hA hC hV integral_valued_implies_bounded_denominator hu1]
      calc a ^ (n + 1) * (y.val (q.2 * w ^ n) * y.val (u.2 * w))
          = (a ^ n * y.val (q.2 * w ^ n)) * (a * y.val (u.2 * w)) := by ring
        _ = (b ^ n * x.val q.1) * (b * x.val u.1) := by rw [hq3, hab u hu]
        _ = b ^ (n + 1) * (x.val q.1 * x.val u.1) := by ring
    · obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, hq3⟩ := hq
      obtain ⟨hr1, norm_inv_two_real_le_one, h_cubic_identity⟩ := hr
      have e2 : (q + r).2 * w ^ (n + 1) = q.2 * w ^ (n + 1) + r.2 * w ^ (n + 1) := by
        rw [Prod.snd_add, add_mul]
      rw [e2, Prod.fst_add]
      refine ⟨hA k F x 0 _ _ integral_valued_implies_bounded_denominator hr1, hA k F' y 0 _ _ norm_inv_two_rat_le_one norm_inv_two_real_le_one, ?_⟩
      rw [y.val_add_height_bound_valuation_framework hM hA hC hV norm_inv_two_rat_le_one norm_inv_two_real_le_one, x.val_add_height_bound_valuation_framework hM hA hC hV integral_valued_implies_bounded_denominator hr1, mul_add, mul_add, hq3, h_cubic_identity]

end bounded_height_framework.reduced_basis_valuation.Pair.house_bound_transfer
