import Mathlib
import Proofs.weierstrass_curve_parametrization_2
import Proofs.rational_function_eval_2
import Proofs.period_pair_lattice_structure

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.weierstrass_period_bounds.U

noncomputable section

example (l : ℂ) (P : (augmented_label l).toAffine.Point) : ((augmented_label l).toAffine⁄ℂ).Point := P

theorem affine_point_invariance_under_operation (l : ℂ) (T : (augmented_label l).toAffine.Point) : elliptic_torsion_conjecture.V.quarter_min l ℂ T = T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

section pairing_with_nu_definition

variable (l : ℂ) (L : PeriodPair)

theorem equal_weierstrass_implies_lattice_difference (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b) (a b : ℂ) :
    weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a - b) = weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a - weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b := by
  have := bound_add_diophantine_approximation_bounds_7 (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; abel

theorem addition_formula_some_case (existence_of_differentiable_determinant_function : ∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) :
    ∃ h : (augmented_label l).toAffine.Nonsingular (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z) (half_deriv_weierstrass_p_weierstrass_curve_parametrization L z),
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = .some _ _ h := by
  have kernel_nonzero : weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z ≠ 0 := fun h0 => hz ((existence_of_differentiable_determinant_function z).mp h0)
  unfold weierstrass_parametrization_point at kernel_nonzero ⊢
  split_ifs at kernel_nonzero ⊢ with hc
  · exact ⟨hc.2, rfl⟩
  · exact absurd rfl kernel_nonzero

theorem wp_x_and_y_coordinates (existence_of_differentiable_determinant_function : ∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) (z : ℂ)
    (hz : z ∉ L.lattice) : witt_index_inr_inr_inr_inl (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) = shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) z ∧
      elliptic_torsion_conjecture.V.point_y_coordinate (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z) = half_deriv_weierstrass_p_weierstrass_curve_parametrization L z := by
  obtain ⟨h, e⟩ := addition_formula_some_case l L existence_of_differentiable_determinant_function z hz
  rw [e]; exact ⟨rfl, rfl⟩

theorem deriv_wp_vanishes_at_half_lattice (w : ℂ) (hw : w ∈ L.lattice) : PeriodPair.derivWeierstrassP L (w / 2) = 0 := by
  have h1 := PeriodPair.derivWeierstrassP_sub_coe L (w / 2) ⟨w, hw⟩
  have h2 := PeriodPair.derivWeierstrassP_neg L (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination -h1 / 2

theorem nonsingular_point_cubic_conditions (x : ℂ) (h : (augmented_label l).toAffine.Nonsingular x 0) :
    x * (x - 1) * (x - l) = 0 ∧ 3 * x ^ 2 - 2 * (1 + l) * x + l ≠ 0 := by
  rw [nonsingular_iff'] at h
  obtain ⟨he, hn⟩ := h
  rw [equation_iff] at he
  simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one] at he hn
  refine ⟨by linear_combination -he, ?_⟩
  rcases hn with hn | hn
  · intro h0; apply hn; linear_combination -h0
  · simp at hn

theorem l_ne_zero_one (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b)
    (existence_of_differentiable_determinant_function : ∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) : l ≠ 0 ∧ l ≠ 1 := by
  have unit_factor_two : ∀ a b : ℚ, (a.den = 1 → False) ∨ (b.den = 1 → False) →
      ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) ∉ L.lattice := by
    intro a b hab hm
    rw [PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hm
    rcases hab with h | h
    · exact h hm.1
    · exact h hm.2
  have hden : ((1 : ℚ) / 2).den = 1 → False := by norm_num
  have den_le_n : ((-1 : ℚ) / 2).den = 1 → False := by norm_num
  have h_denom_witness : ((0 : ℚ)).den = 1 := rfl
  set u1 : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂
  set double_submodule_via_product : ℂ := ((0 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  set triple_product_of_t_minus_one_is_zero : ℂ := ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂
  have n1 : u1 ∉ L.lattice := unit_factor_two _ _ (Or.inl hden)
  have shift_two : double_submodule_via_product ∉ L.lattice := unit_factor_two _ _ (Or.inr hden)
  have degree_triple : triple_product_of_t_minus_one_is_zero ∉ L.lattice := unit_factor_two _ _ (Or.inl hden)
  have measurable_pair_projections : u1 - double_submodule_via_product ∉ L.lattice := by
    have := unit_factor_two (1 / 2) (-1 / 2) (Or.inl hden); intro hm; apply this; convert hm using 1
    simp only [u1, double_submodule_via_product]; push_cast; ring
  have h_measurable_proj : u1 - triple_product_of_t_minus_one_is_zero ∉ L.lattice := by
    have := unit_factor_two 0 (-1 / 2) (Or.inr den_le_n); intro hm; apply this; convert hm using 1
    simp only [u1, triple_product_of_t_minus_one_is_zero]; push_cast; ring
  have not_in_lattice : double_submodule_via_product - triple_product_of_t_minus_one_is_zero ∉ L.lattice := by
    have := unit_factor_two (-1 / 2) 0 (Or.inl den_le_n); intro hm; apply this; convert hm using 1
    simp only [double_submodule_via_product, triple_product_of_t_minus_one_is_zero]; push_cast; ring
  have y0_in_domain_X : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) → half_deriv_weierstrass_p_weierstrass_curve_parametrization L u = 0 := by
    rintro u - ⟨w, hw, rfl⟩
    simp [half_deriv_weierstrass_p_weierstrass_curve_parametrization, deriv_wp_vanishes_at_half_lattice L w hw]
  have exists_weight_one : ∃ w ∈ L.lattice, u1 = w / 2 := ⟨L.ω₁, L.ω₁_mem_lattice, by simp [u1]; ring⟩
  have nat_mul_exp_sub_one_le : ∃ w ∈ L.lattice, double_submodule_via_product = w / 2 := ⟨L.ω₂, L.ω₂_mem_lattice, by simp [double_submodule_via_product]; ring⟩
  have ex_neg_mul_ex_eq_one : ∃ w ∈ L.lattice, triple_product_of_t_minus_one_is_zero = w / 2 :=
    ⟨L.ω₁ + L.ω₂, add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice, by simp [triple_product_of_t_minus_one_is_zero]; ring⟩
  have pt : ∀ u : ℂ, u ∉ L.lattice → (∃ w ∈ L.lattice, u = w / 2) →
      shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) u * (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) u - 1) * (shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) u - l) = 0 ∧
      3 * shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) u ^ 2 - 2 * (1 + l) * shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) u + l ≠ 0 := by
    intro u hu hw
    obtain ⟨h, -⟩ := addition_formula_some_case l L existence_of_differentiable_determinant_function u hu
    rw [y0_in_domain_X u hu hw] at h
    exact nonsingular_point_cubic_conditions l _ h
  have dist : ∀ u v : ℂ, u ∉ L.lattice → v ∉ L.lattice → u - v ∉ L.lattice →
      (∃ w ∈ L.lattice, u = w / 2) → (∃ w ∈ L.lattice, v = w / 2) →
      shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) u ≠ shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) v := by
    intro u v hu boolean_component_weight huv hwu hwv he
    apply huv
    rw [← existence_of_differentiable_determinant_function, equal_weierstrass_implies_lattice_difference l L bound_add_diophantine_approximation_bounds_7]
    obtain ⟨h1, e1⟩ := addition_formula_some_case l L existence_of_differentiable_determinant_function u hu
    obtain ⟨h2, e2⟩ := addition_formula_some_case l L existence_of_differentiable_determinant_function v boolean_component_weight
    rw [e1, e2, sub_eq_zero]
    simp only [y0_in_domain_X u hu hwu, y0_in_domain_X v boolean_component_weight hwv] at h1 h2 ⊢
    congr 1
  obtain ⟨p1, q_bracket_bound⟩ := pt u1 n1 exists_weight_one
  obtain ⟨p2, pm_identity⟩ := pt double_submodule_via_product shift_two nat_mul_exp_sub_one_le
  obtain ⟨two_pow_le_ack_three, ev_negation_identity⟩ := pt triple_product_of_t_minus_one_is_zero degree_triple ex_neg_mul_ex_eq_one
  have bounded_order_property_holds := dist u1 double_submodule_via_product n1 shift_two measurable_pair_projections exists_weight_one nat_mul_exp_sub_one_le
  have dist_u1_n1 := dist u1 triple_product_of_t_minus_one_is_zero n1 degree_triple h_measurable_proj exists_weight_one ex_neg_mul_ex_eq_one
  have dist_witt_vector := dist double_submodule_via_product triple_product_of_t_minus_one_is_zero shift_two degree_triple not_in_lattice nat_mul_exp_sub_one_le ex_neg_mul_ex_eq_one
  generalize shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) u1 = x1 at *
  generalize shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) double_submodule_via_product = c0_prime_bound at *
  generalize shifted_weierstrass_p_weierstrass_curve_parametrization L (a_le_t_minus_invR_times_J_t_eq_one l) triple_product_of_t_minus_one_is_zero = n0_times_c0_cubed_bound at *
  constructor
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 0) = 0 → 3 * x ^ 2 - 2 * (1 + 0) * x + 0 ≠ 0 → x = 1 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact absurd (by rw [hx]; ring) hx'
        · linear_combination hx
      · exact absurd (by rw [sub_zero] at hx; rw [hx]; ring) hx'
    exact bounded_order_property_holds ((c x1 p1 q_bracket_bound).trans (c c0_prime_bound p2 pm_identity).symm)
  · rintro rfl
    have c : ∀ x : ℂ, x * (x - 1) * (x - 1) = 0 → 3 * x ^ 2 - 2 * (1 + 1) * x + 1 ≠ 0 → x = 0 := by
      intro x hx hx'
      rcases mul_eq_zero.mp hx with hx | hx
      · rcases mul_eq_zero.mp hx with hx | hx
        · exact hx
        · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
      · exact absurd (by rw [sub_eq_zero.mp hx]; ring) hx'
    exact bounded_order_property_holds ((c x1 p1 q_bracket_bound).trans (c c0_prime_bound p2 pm_identity).symm)

def wp_add_monoid_hom (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b) : ℂ →+ (augmented_label l).toAffine.Point :=
  AddMonoidHom.mk' (weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) bound_add_diophantine_approximation_bounds_7

variable (L' : PeriodPair)

theorem image_eq_lattice_map (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b) :
    point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) = L'.lattice.toAddSubgroup.map (wp_add_monoid_hom l L bound_add_diophantine_approximation_bounds_7) := by
  unfold point_subgroup_from_lattice
  have : weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) '' (L'.lattice : Set ℂ) =
      ((L'.lattice.toAddSubgroup.map (wp_add_monoid_hom l L bound_add_diophantine_approximation_bounds_7) : AddSubgroup _) : Set _) := by
    rw [AddSubgroup.coe_map]; rfl
  rw [this, AddSubgroup.closure_eq]

theorem mem_image_iff_lattice_preimage (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b) (T : (augmented_label l).toAffine.Point) :
    T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) ↔ ∃ w ∈ L'.lattice, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) w = T := by
  rw [image_eq_lattice_map l L L' bound_add_diophantine_approximation_bounds_7, AddSubgroup.mem_map]
  rfl

theorem exists_denominator_in_adjoin_algebraic_adjoin_weighted (h_reg_cond : L.lattice ≤ L'.lattice) :
    ∃ d : ℕ, 0 < d ∧ ∀ w ∈ L'.lattice, (d : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h_reg_cond L.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (h_reg_cond L.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ := by simp [M, hab]
  have h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ := by simp [M, hce]
  have hd := det_nonzero_one_point L L' M h0 h1
  have hm := scaled_lattice_membership_period_pair_lattice_structure_2 L L' M h0 h1 1 one_ne_zero M (fun i j => by simp)
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hd, fun w hw => ?_⟩
  have := hm w hw
  rw [one_mul] at this
  rcases Int.natAbs_eq M.det with h | h
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = ((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast]; congr 1; omega
    rw [e1]; exact this
  · have e1 : ((M.det.natAbs : ℕ) : ℂ) = -((M.det : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
    rw [e1, neg_mul]; exact L.lattice.neg_mem this

theorem wp_eq_iff_diff_in_lattice (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b)
    (existence_of_differentiable_determinant_function : ∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) (a b : ℂ) :
    weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a = weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b ↔ a - b ∈ L.lattice := by
  rw [← existence_of_differentiable_determinant_function, equal_weierstrass_implies_lattice_difference l L bound_add_diophantine_approximation_bounds_7, sub_eq_zero]

theorem quotient_finite_when_sublattice (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b)
    (existence_of_differentiable_determinant_function : ∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) (h_reg_cond : L.lattice ≤ L'.lattice) :
    Finite (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) := by
  obtain ⟨d, hd, hdm⟩ := exists_denominator_in_adjoin_algebraic_adjoin_weighted L L' h_reg_cond
  have hsub : (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) : Set _) ⊆
      (fun p : ℕ × ℕ => weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) ((p.1 : ℂ) * L'.ω₁ + (p.2 : ℂ) * L'.ω₂)) ''
        ((Finset.range d ×ˢ Finset.range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro T hT
    obtain ⟨w, hw, rfl⟩ := (mem_image_iff_lattice_preimage l L L' bound_add_diophantine_approximation_bounds_7 T).mp hT
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    refine ⟨((m % d).toNat, (n % d).toNat), ?_, ?_⟩
    · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      have a1 := Int.emod_lt_of_pos m hd'
      have a2 := Int.emod_lt_of_pos n hd'
      have bound_iterated := Int.emod_nonneg m (show (d : ℤ) ≠ 0 by omega)
      have k_leq_R_bound := Int.emod_nonneg n (show (d : ℤ) ≠ 0 by omega)
      constructor <;> omega
    · simp only
      rw [wp_eq_iff_diff_in_lattice l L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function]
      have em : (((m % d).toNat : ℕ) : ℂ) = ((m % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have en : (((n % d).toNat : ℕ) : ℂ) = ((n % d : ℤ) : ℂ) := by
        rw [← Int.cast_natCast]; congr 1; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      rw [em, en]
      have := hdm ((-(m / d) : ℤ) * L'.ω₁ + (-(n / d) : ℤ) * L'.ω₂)
        (PeriodPair.mem_lattice.mpr ⟨_, _, rfl⟩)
      convert this using 1
      have hm' : ((m % d : ℤ) : ℂ) = (m : ℂ) - (d : ℂ) * ((m / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      have hn' : ((n % d : ℤ) : ℂ) = (n : ℂ) - (d : ℂ) * ((n / d : ℤ) : ℂ) := by
        rw [Int.emod_def]; push_cast; ring
      rw [hm', hn']; push_cast; ring
  exact Set.finite_coe_iff.mpr (((Finset.range d ×ˢ Finset.range d).finite_toSet.image _).subset hsub)

open Classical in
def rep (T : (augmented_label l).toAffine.Point) : ℂ :=
  if h : ∃ w ∈ L'.lattice, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) w = T then h.choose else 0

theorem rep_spec_period_pair_lattice_structure (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b) (T : (augmented_label l).toAffine.Point)
    (hT : T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l)) :
    rep l L L' T ∈ L'.lattice ∧ weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (rep l L L' T) = T := by
  have h := (mem_image_iff_lattice_preimage l L L' bound_add_diophantine_approximation_bounds_7 T).mp hT
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem sum_decomposition_over_cosets (bound_add_diophantine_approximation_bounds_7 : ∀ a b : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) (a + b) =
      weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) a + weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) b)
    (existence_of_differentiable_determinant_function : ∀ z : ℂ, weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) z = 0 ↔ z ∈ L.lattice) (h_reg_cond : L.lattice ≤ L'.lattice)
    (hfin : (point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) : Set (augmented_label l).toAffine.Point).Finite)
    (F : ℂ → ℂ) (a : ℂ) (hF : HasSum (fun w : L'.lattice => F w) a) :
    a = ∑ T ∈ hfin.toFinset, ∑' u : L.lattice, F (rep l L L' T + u) := by
  classical
  have h1 := hF.tsum_fiberwise (fun w : L'.lattice => weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) w)
  have hG : ∀ T, (∑' b : (fun w : L'.lattice => weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) w) ⁻¹' {T}, F b) =
      if T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0 := by
    intro T
    split_ifs with hT
    · obtain ⟨hw, hψ⟩ := rep_spec_period_pair_lattice_structure l L L' bound_add_diophantine_approximation_bounds_7 T hT
      let e : L.lattice ≃ ((fun w : L'.lattice => weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) w) ⁻¹' {T}) :=
        { toFun := fun u => ⟨⟨rep l L L' T + u, L'.lattice.add_mem hw (h_reg_cond u.2)⟩, by
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              rw [bound_add_diophantine_approximation_bounds_7, hψ, (existence_of_differentiable_determinant_function _).mpr u.2, add_zero]⟩
          invFun := fun b => ⟨(b : ℂ) - rep l L L' T, by
              rw [← wp_eq_iff_diff_in_lattice l L bound_add_diophantine_approximation_bounds_7 existence_of_differentiable_determinant_function, hψ]
              exact b.2⟩
          left_inv := fun u => by ext; simp
          right_inv := fun b => by ext; simp }
      rw [← e.tsum_eq]
      rfl
    · have : IsEmpty ((fun w : L'.lattice => weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) w) ⁻¹' {T}) :=
        ⟨fun b => hT ((mem_image_iff_lattice_preimage l L L' bound_add_diophantine_approximation_bounds_7 T).mpr ⟨b.1.1, b.1.2, b.2⟩)⟩
      exact tsum_empty
  have h2 : HasSum (fun T => if T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) then
      ∑' u : L.lattice, F (rep l L L' T + u) else 0) a := by
    have h_sum_elim_eq : (fun T => if T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) =
        fun c => ∑' b : (fun w : L'.lattice => weierstrass_parametrization_point L (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) w) ⁻¹' {c}, F b :=
      funext fun T => (hG T).symm
    rw [h_sum_elim_eq]; exact h1
  have h3 : HasSum (fun T =>
      if T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) then ∑' u : L.lattice, F (rep l L L' T + u) else 0)
      (∑ T ∈ hfin.toFinset, if T ∈ point_subgroup_from_lattice L L' (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) then
        ∑' u : L.lattice, F (rep l L L' T + u) else 0) :=
    hasSum_sum_of_ne_finset_zero (fun T hT => by rw [if_neg]; simpa using hT)
  rw [h2.unique h3]
  apply Finset.sum_congr rfl
  intro T hT
  rw [if_pos (by simpa using hT)]

omit L' in
theorem wp_difference_series_identity (z w : ℂ) :
    ∑' u : L.lattice, (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2) =
      PeriodPair.weierstrassP L (z - w) - PeriodPair.weierstrassP L w := by
  have h1 := L.hasSum_weierstrassP (z - w)
  have h2 := L.hasSum_weierstrassP (-w)
  have h3 := h1.sub h2
  rw [PeriodPair.weierstrassP_neg] at h3
  have h_sum_elim_eq : (fun u : L.lattice => (1 / (z - (w + u)) ^ 2 - 1 / (w + u) ^ 2)) =
      fun b : L.lattice => 1 / (z - w - b) ^ 2 - 1 / (b : ℂ) ^ 2 - (1 / (-w - b) ^ 2 - 1 / (b : ℂ) ^ 2) := by
    funext u
    have e1 : z - (w + u) = z - w - u := by ring
    have e2 : (w + (u : ℂ)) ^ 2 = (-w - u) ^ 2 := by ring
    rw [e1, e2]
    ring
  rw [h_sum_elim_eq]
  exact h3.tsum_eq

omit L' in
theorem deriv_wp_series_identity (z w : ℂ) :
    ∑' u : L.lattice, (-2 / (z - (w + u)) ^ 3) = PeriodPair.derivWeierstrassP L (z - w) := by
  have h1 := L.hasSum_derivWeierstrassP (z - w)
  have h_sum_elim_eq : (fun u : L.lattice => (-2 / (z - (w + u)) ^ 3)) =
      fun b : L.lattice => -2 / (z - w - b) ^ 3 := by
    funext u; rw [sub_sub]
  rw [h_sum_elim_eq]
  exact h1.tsum_eq

end pairing_with_nu_definition

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.period_pair_lattice_structure
