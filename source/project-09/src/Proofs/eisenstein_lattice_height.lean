module

public import Proofs.block_diagonal_rank_height
import Proofs.subobject_product_swap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {A : adelic_structure} {y z : A.M.F} {R₀ R₁ e : ℕ}

def encoding_to (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def loc_scale (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem binomial_matrix_norm_bound_at_one {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : matrix_bounded_by_entropy_decomposition_determinant (encoding_to x R₀ e j) 1 := fun k i => by
  rw [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_le, encoding_to, of_apply]
  split_ifs
  · have h₁ : (i.1.choose j : ℚ) ≤ 2 ^ e := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le)
    have hx₀ : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ h₁ (by positivity))).trans
      (pow_le_one₀ hx₀ (inv_le_one_of_one_le₀ hx))
  · simp

theorem lattice_image_bound (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R₀) (x : ℚ) (j : ℕ) : (step_submodule_eisenstein_lattice_construction y R₀ e).map (encoding_to x R₀ e j) ≤ step_submodule_from_function y R₀ := by
  refine constant_submodule_map_le fun k i h => ?_
  have hk : k.1 = 2 * R₀ - i.1 := by_contra fun hk => h (ite_eq_right hk)
  rcases le_total i.1 (2 * R₀) with hi | hi
  · refine y.anti (le_of_eq ?_)
    rw [hk, Nat.cast_sub hi]
    push_cast
    ring
  · rw [hk, Nat.sub_eq_zero_of_le hi, Nat.cast_zero, zero_sub, hy.2.1]
    exact le_top

theorem matrix_factorization_identity_eisenstein_lattice_construction {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    truncated_binomial_matrix a c q e j i = loc_scale c (c / a) R₀ e j * (power_matrix_unit_fin (c / a) R₀ * encoding_to (c / a) R₀ e j) () i := by
  have hx : c / a ≠ 0 := div_ne_zero hc ha
  rw [truncated_binomial_entry_formula h, mul_apply, Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩
    (fun k _ hk => by rw [encoding_to, of_apply, ite_eq_right fun e => hk (Fin.ext e), mul_zero]) (by simp),
    encoding_to, of_apply, ite_eq_left rfl, power_matrix_unit_fin, loc_scale]
  rcases lt_or_ge i.1 j.1 with hij | hij
  · simp [Nat.choose_eq_zero_of_lt hij]
  have e₁ : a ^ (i.1 - j.1) = c ^ ((i : ℤ) - j) * (c / a) ^ ((j : ℤ) - i) := by
    rw [← neg_sub (i : ℤ), _root_.zpow_neg, ← _root_.inv_zpow, ← mul_zpow, inv_div, mul_div_cancel₀ _ hc,
      ← Nat.cast_sub hij, zpow_natCast]
  have e₂ : c ^ ((e : ℤ) - 1 - j) = c ^ ((i : ℤ) - j) * c ^ (e - 1 - i.1) := by
    rw [← zpow_natCast, ← zpow_add₀ hc]
    congr 1
    omega
  have e₃ : (c / a) ^ ((j : ℤ) - i) = (c / a) ^ ((j : ℤ) - R₀) * (c / a) ^ (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀) *
      (c / a)⁻¹ ^ (i.1 - 2 * R₀) := by
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hx, ← zpow_add₀ hx]
    congr 1
    omega
  rw [e₁, e₂, e₃]
  field_simp

theorem log_scaling_factor_eisenstein_lattice_construction {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (loc_scale c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [loc_scale]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_zpow, Real.log_zpow]
  push_cast
  rfl

variable (d : entropy_structure A) {Γ : A.M.Sub (Fin e)}

theorem main_height_estimate_eisenstein_lattice_construction {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.sub_module_closure_inductive Γ) (successor_x : A.finite_step_range_condition y)
    (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R₀) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (le : Γ ≤ step_submodule_eisenstein_lattice_construction y R₀ e)
    (top : Γ.map (truncated_binomial_matrix (a : ℚ) c (2 * R₁) e) ⊔ matrix_step_filtration_foundations.reverse_window_sequence z R₁ = ⊤) {m : ℝ}
    (h_entropy_bound_4 : d.entropy_adjusted_by_matrix (step_submodule_from_function y R₀) (power_matrix_unit_fin (c / a) R₀) ≤ y.step_mean * Real.log (c / a) + m) : ∃ q : ℚ, 0 < q ∧
    d.entropy_adjusted_by_matrix (sub_equiv_congr Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) (fromCols (truncated_binomial_matrix (a : ℚ) c (2 * R₁) e) (q • 1)) -
        finite_strict_complete_distance.log_cubed_bound (matrix_step_filtration_foundations.reverse_window_sequence z R₁) * Real.log q ≤
      ∑ j, sub_mod_rank z R₁ j * (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.step_mean) * Real.log (c / a)) -
        d.cross_entropy_sum z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * entropy_bound_m (4 * R₀ + 3)) +
        3 * entropy_bound_m ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have pos : ∀ j : Fin (2 * R₁), 0 < loc_scale c (c / a) R₀ e j := fun j => by rw [loc_scale]; positivity
  have surjective_cover := map_is_top hy (x := c / a) (by positivity)
  obtain ⟨q, hq, hn⟩ := unique_threshold_index (power_matrix_unit_fin (c / a) R₀) pos
  refine ⟨q, hq, ?_⟩
  have mon := multi_column_height_bound d hΓ (truncation_is_valid successor_x R₀) surjective_cover (U := fun j : Fin (2 * R₁) => z.step (R₁ - j))
    (fun j => cubic_polynomial_log_height_main_inequality.2 _) (q := q) (fun j => (pos j).ne') (fun j => binomial_matrix_norm_bound_at_one hx j)
    (fun j => (sub_map_mono _ le).trans (lattice_image_bound hy _ j))
    (matrix_factorization_identity_eisenstein_lattice_construction (by positivity) (by positivity) he)
    (by rw [sub_map_fromCols, submodule_map_smul_matrix_eq hq.ne'.isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]; exact top)
  have prodLift_x := Finset.sum_le_sum fun (j : Fin (2 * R₁)) (_ : j ∈ Finset.univ) =>
    single_column_height_bound d (truncation_is_valid successor_x R₀) surjective_cover (cubic_polynomial_log_height_main_inequality.2 (R₁ - j)) (pos j) hq (hn j)
  have b : d.cross_entropy_sum z y R₁ R₀ (c / a) = ∑ j : Fin (2 * R₁), (d.entropy_with_trivial_index (step_submodule_from_function y R₀) (power_matrix_unit_fin (c / a) R₀)
      (z.step (R₁ - j)) - (1 - sub_mod_rank z R₁ j) * (y.step_mean * Real.log (c / a))) := by
    rw [entropy_structure.cross_entropy_sum, sum_Ioc_eq_sum_fin R₁ fun i => d.entropy_with_trivial_index (step_submodule_from_function y R₀) (power_matrix_unit_fin (c / a) R₀) (z.step i) -
      finite_strict_complete_distance.log_cubed_bound (z.step i) * (y.step_mean * Real.log |((c / a : ℚ) : ℝ)|), abs_of_pos (by positivity)]
    simp only [sub_mod_rank, sub_sub_cancel, Rat.cast_div, Rat.cast_natCast]
  simp only [Fintype.card_fin] at mon prodLift_x
  rw [show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring] at prodLift_x
  have count : 2 * R₁ * (m + 3 * entropy_bound_m (4 * R₀ + 3)) = ∑ _j : Fin (2 * R₁), (m + 3 * entropy_bound_m (4 * R₀ + 3)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
  rw [matrix_step_filtration_foundations.reverse_window_sequence, matrix_step_filtration_foundations.rank_iSup_family, Finset.sum_mul, b, count, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    sub_le_iff_le_add, add_right_comm, ← Finset.sum_add_distrib]
  refine mon.trans (add_le_add (prodLift_x.trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
  rw [log_scaling_factor_eisenstein_lattice_construction ha hc, sub_mod_rank]
  linarith

end eisenstein_lattice_construction
end entropy_decomposition_determinant
