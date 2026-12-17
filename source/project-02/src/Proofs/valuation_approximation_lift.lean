module
public import Proofs.close_integral_pairs
public import Proofs.valuation_approximation_ratios

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace local_ring_condition
variable {S : number_field_setup} {O : ValuationSubring S.E}

theorem projective_point_unique_with_one {p : S.G.pointed_stalk_hom S.E} {x y : Fin (S.r + 1) → S.E} {o : Fin (S.r + 1)} (hx : p.compatibility_condition_extension_data_boundedness x)
    (hy : p.compatibility_condition_extension_data_boundedness y) (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

theorem approximation_membership_in_O {e z : Fin (S.r + 1) → S.E} {γ : O.ValueGroup} (he : ∀ l, e l ∈ O) (hγ : γ < 1)
    (hz : ∀ l, O.valuation (z l - e l) ≤ γ) (l : Fin (S.r + 1)) : z l ∈ O := by
  rw [← O.valuation_le_one_iff, show z l = (z l - e l) + e l by ring]
  exact Valuation.map_add_le _ ((hz l).trans hγ.le) ((O.valuation_le_one_iff _).2 (he l))

def ratio_eval_def (j : Fin S.G.n) (o : Fin (S.r + 1)) (a w : Fin (S.r + 1) → S.E) : Fin (S.r + 1) → S.E :=
  fun l => aeval (Sum.elim a w) (S.G.law j l) / aeval (Sum.elim a w) (S.G.law j o)

theorem ratio_eval_difference_and_unit {p q : S.G.pointed_stalk_hom S.E} {a w : Fin (S.r + 1) → S.E} (hp : p.compatibility_condition_extension_data_boundedness a) (hq : q.compatibility_condition_extension_data_boundedness w)
    {j : Fin S.G.n} {o : Fin (S.r + 1)} (h : aeval (Sum.elim a w) (S.G.law j o) ≠ 0) :
    (p - q).compatibility_condition_extension_data_boundedness (ratio_eval_def j o a w) ∧ ratio_eval_def j o a w o = 1 := by
  refine ⟨?_, by simp [ratio_eval_def, h]⟩
  have hs := (S.G.sound _ p q a w hp hq j o h).smul (inv_ne_zero h)
  have he : ratio_eval_def j o a w = (aeval (Sum.elim a w) (S.G.law j o))⁻¹ • fun l => aeval (Sum.elim a w) (S.G.law j l) := by
    funext l
    simp [ratio_eval_def, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

theorem ratio_eval_stability_under_approximation (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) {j : Fin S.G.n} {o : Fin (S.r + 1)} {γ γ' : O.ValueGroup} (hγ : γ < 1)
    (hγ' : γ' < 1) {x x₀ y y₀ : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) (hx₀ : ∀ l, x₀ l ∈ O)
    (hy : ∀ l, y l ∈ O) (hy₀ : ∀ l, y₀ l ∈ O) (hxx : ∀ l, O.valuation (x l - x₀ l) ≤ γ)
    (h_eval_pair : ∀ l, O.valuation (y l - y₀ l) ≤ γ')
    (hc : O.valuation (aeval (Sum.elim x₀ y₀) (S.G.law j o)) = 1) :
    (∀ l, (ratio_eval_def j o x y l, ratio_eval_def j o x y₀ l, ratio_eval_def j o x₀ y l, ratio_eval_def j o x₀ y₀ l) ∈
      congruence_subring O γ γ') ∧ O.valuation (aeval (Sum.elim x y) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x y₀) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x₀ y) (S.G.law j o)) = 1 := by
  have hB := mvpolynomial_eval_preserves_relation (S.G.law j o) (hO.1 j o) hx hx₀ hy hy₀ hxx h_eval_pair
  refine ⟨fun l => ?_, unit_entry_implies_all_units hγ hγ' hB hc⟩
  have hA := mvpolynomial_eval_preserves_relation (S.G.law j l) (hO.1 j l) hx hx₀ hy hy₀ hxx h_eval_pair
  convert Subring.mul_mem _ hA (inverse_preserves_relation_valuation_approximation_ratios hγ hγ' hB hc) using 1
  simp [ratio_eval_def, div_eq_mul_inv]

theorem existence_close_sum_with_unit (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : S.ω.base_point_condition o e)
    (h0 : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e) (h_derivation_6 : ∀ l, e l ∈ O) {p q : S.G.pointed_stalk_hom S.E} {x y : Fin (S.r + 1) → S.E}
    {γ γ' : O.ValueGroup} (hp : p.compatibility_condition_extension_data_boundedness x) (hq : q.compatibility_condition_extension_data_boundedness y) (hxo : x o = 1) (hyo : y o = 1) (hγ : γ < 1)
    (hγ' : γ' < 1) (hxe : ∀ l, O.valuation (x l - e l) ≤ γ) (h_y_decomp : ∀ l, O.valuation (y l - e l) ≤ γ') :
    ∃ z, (p + q).compatibility_condition_extension_data_boundedness z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ' := by
  have hprim : S.integral_unital_tuple O e := ⟨h_derivation_6, o, he.1, by rw [he.2.1, map_one]⟩
  obtain ⟨j, hj⟩ := hO.2.2 0 0 e e h0 h0 hprim hprim
  have hc : O.valuation (aeval (Sum.elim e e) (S.G.law j o)) = 1 := by
    have h_val_bound_17 := close_integral_pairs.difference_vanishes_on_law h0 h0 hj
    rw [sub_zero] at h_val_bound_17
    obtain ⟨u, -, h_u_fourth_bound⟩ := h0.kernel_eq_image_pi_smul h_val_bound_17
    have co_intertwining : aeval (Sum.elim e e) (S.G.law j o) = u := by
      simpa [he.2.1] using congrFun h_u_fourth_bound o
    obtain ⟨integral_closure_radical, o₁, -, ho₁⟩ := hj
    have h_valuation_eq_one_3 : O.valuation (aeval (Sum.elim e e) (S.G.law j o₁)) = 1 := ho₁
    have h1 : aeval (Sum.elim e e) (S.G.law j o₁) = u * e o₁ := by
      simpa using congrFun h_u_fourth_bound o₁
    refine le_antisymm ((O.valuation_le_one_iff _).2 (integral_closure_radical o)) ?_
    rw [co_intertwining]
    calc (1 : O.ValueGroup) = O.valuation u * O.valuation (e o₁) := by rw [← map_mul, ← h1, h_valuation_eq_one_3]
      _ ≤ O.valuation u := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (h_derivation_6 o₁))
  have h_x_ne_zero := approximation_membership_in_O h_derivation_6 hγ hxe
  have h_key_input := approximation_membership_in_O h_derivation_6 hγ' h_y_decomp
  have hee : ∀ l, O.valuation (e l - e l) ≤ γ := fun l => by simp
  have h_ratio_eval : ratio_eval_def j o e e = e := by
    obtain ⟨h, h1⟩ := ratio_eval_difference_and_unit h0 h0 (o := o) (j := j) (fun h => by simp [h] at hc)
    rw [sub_zero] at h
    exact projective_point_unique_with_one h h0 h1 he.2.1
  obtain ⟨hQ₁, -, -, hd₁⟩ := ratio_eval_stability_under_approximation hO hγ hγ' h_derivation_6 h_derivation_6 h_key_input h_derivation_6 hee h_y_decomp hc
  obtain ⟨hn, hno⟩ := ratio_eval_difference_and_unit (j := j) (o := o) h0 hq (fun h => by simp [h] at hd₁)
  set y' := ratio_eval_def j o e y
  have h_valuation_le_gamma : ∀ l, O.valuation (y' l - e l) ≤ γ' := fun l => by
    have h := (hQ₁ l).2.2.2.2.2.2.1
    rwa [h_ratio_eval] at h
  have hy_right := approximation_membership_in_O h_derivation_6 hγ' h_valuation_le_gamma
  obtain ⟨hQ, hd, hd', h_d_prime_le_six_d⟩ := ratio_eval_stability_under_approximation hO hγ hγ' h_x_ne_zero h_derivation_6 hy_right h_derivation_6 hxe h_valuation_le_gamma hc
  obtain ⟨hz, h_cross_block⟩ := ratio_eval_difference_and_unit (j := j) (o := o) hp hn (fun h => by simp [h] at hd)
  obtain ⟨hx', h_exists_x_2⟩ := ratio_eval_difference_and_unit (j := j) (o := o) hp h0 (fun h => by simp [h] at hd')
  obtain ⟨h_destructured_2, h_ratio_eval_diff⟩ := ratio_eval_difference_and_unit (j := j) (o := o) h0 hn (fun h => by simp [h] at h_d_prime_le_six_d)
  rw [sub_zero] at hx'
  rw [zero_sub, sub_neg_eq_add] at hz
  rw [zero_sub, zero_sub, neg_neg] at h_destructured_2
  have ratio_eval_eq_x : ratio_eval_def j o x e = x := projective_point_unique_with_one hx' hp h_exists_x_2 hxo
  have h_ratio_eval_eq : ratio_eval_def j o e y' = y := projective_point_unique_with_one h_destructured_2 hq h_ratio_eval_diff hyo
  refine ⟨_, hz, h_cross_block, fun l => ?_⟩
  have h := (hQ l).2.2.2.2.2.2.2.2
  rwa [ratio_eval_eq_x, h_ratio_eval_eq, h_ratio_eval] at h

theorem torsion_free_under_valuation (hO : S.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds O) {u : S.G.pointed_stalk_hom S.E} {m : ℕ} (hu : S.congruent_mod_lattice_matrix_quadratic_forms_3 O u 0)
    (hm : O.valuation (m : S.E) = 1) (h_mu_bound_2 : m • u = 0) : u = 0 := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := hu
  obtain ⟨h_key_input, o, ho, hyo⟩ := close_integral_pairs.integral_transfer_under_close hxp hxy
  have hxo : O.valuation (x o) = 1 := by
    rw [show x o = y o + (x o - y o) by ring, Valuation.map_add_eq_of_lt_left _ (by rw [hyo]; exact hxy o), hyo]
  have x_ne_zero_2 : x o ≠ 0 := fun h => by simp [h] at hxo
  have y_ne_zero : y o ≠ 0 := fun h => by simp [h] at hyo
  set e : Fin (S.r + 1) → S.E := (y o)⁻¹ • y with e_def
  set x' : Fin (S.r + 1) → S.E := (x o)⁻¹ • x with x_prime_def
  have h0 : (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e := hy.smul (inv_ne_zero y_ne_zero)
  have hu : u.compatibility_condition_extension_data_boundedness x' := hx.smul (inv_ne_zero x_ne_zero_2)
  have h_place_height : e o = 1 := by simp [e_def, y_ne_zero]
  have h_exists_x_2 : x' o = 1 := by simp [x_prime_def, x_ne_zero_2]
  have he : S.ω.base_point_condition o e := ⟨ho, h_place_height, gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing S.homogeneous h0⟩
  have h_derivation_6 : ∀ l, e l ∈ O := fun l => by
    have hinv : (y o)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hyo, inv_one]
    simp only [e_def, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hinv (h_key_input l)
  have h_approx_bound_7 : ∀ l, O.valuation (x' l - e l) < 1 := fun l => by
    have key : x' l - e l = ((x l - y l) * y o + y l * (y o - x o)) * ((x o)⁻¹ * (y o)⁻¹) := by
      simp only [x_prime_def, e_def, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [key, map_mul, map_mul, map_inv₀, map_inv₀, hxo, hyo, inv_one, mul_one, mul_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hyo, mul_one]
      exact hxy l
    · rw [map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h_key_input l))).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hxy o
  set γ := Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (x' l - e l) with gamma_eq
  have hγ : γ < 1 := (Finset.sup'_lt_iff _).2 fun l _ => h_approx_bound_7 l
  have hle : ∀ l, O.valuation (x' l - e l) ≤ γ := fun l =>
    Finset.le_sup' (fun l => O.valuation (x' l - e l)) (Finset.mem_univ l)
  have h_bound_11 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ.le
  have step : ∀ k : ℕ, ∃ z, (k • u).compatibility_condition_extension_data_boundedness z ∧ z o = 1 ∧ (∀ l, O.valuation (z l - e l) ≤ γ) ∧
      ∀ l, O.valuation (z l - e l - k * (x' l - e l)) ≤ γ * γ := by
    intro k
    induction k with
    | zero => exact ⟨e, by rw [zero_smul]; exact h0, h_place_height, fun l => by simp, fun l => by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, h_cross_block, h_pos_im, null_space_span_bound_bounded_integral_element⟩ := ih
      obtain ⟨z', hz', h_z_prime_eq_one, h_ball_membership⟩ := existence_close_sum_with_unit hO he h0 h_derivation_6 hz hu h_cross_block h_exists_x_2 hγ hγ h_pos_im hle
      have hk : ∀ l, O.valuation (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) ≤ γ * γ := fun l => by
        rw [show z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l) =
          (z' l - z l - x' l + e l) + (z l - e l - k * (x' l - e l)) by push_cast; ring]
        exact Valuation.map_add_le _ (h_ball_membership l) (null_space_span_bound_bounded_integral_element l)
      refine ⟨z', by rw [succ_nsmul]; exact hz', h_z_prime_eq_one, fun l => ?_, hk⟩
      rw [show z' l - e l = (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) +
        ((k + 1 : ℕ) : S.E) * (x' l - e l) by ring]
      refine Valuation.map_add_le _ ((hk l).trans h_bound_11) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (hle l)
  obtain ⟨z, hz, h_cross_block, -, obtain_decomp⟩ := step m
  rw [h_mu_bound_2] at hz
  have h_pos_im : z = e := projective_point_unique_with_one hz h0 h_cross_block h_place_height
  have h_j_bound_5 : ∀ l, O.valuation (x' l - e l) ≤ γ * γ := fun l => by
    have h := obtain_decomp l
    rwa [h_pos_im, sub_self, zero_sub, Valuation.map_neg, map_mul, hm, one_mul] at h
  have h_diag_bound : γ = 0 := by
    by_contra kernel_nonzero
    have h1 : γ ≤ γ * γ := Finset.sup'_le _ _ fun l _ => h_j_bound_5 l
    have h2 := mul_le_mul_left h1 γ⁻¹
    rw [mul_inv_cancel₀ kernel_nonzero, mul_assoc, mul_inv_cancel₀ kernel_nonzero, mul_one] at h2
    exact absurd hγ (not_lt.2 h2)
  have h_eq_ext : x' = e := funext fun l => by
    have h := hle l
    rw [h_diag_bound] at h
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h zero_le'))
  rw [h_eq_ext] at hu
  exact hu.ext h0

end local_ring_condition

open local_ring_condition in
theorem valuation_approximation_property_derivation_height_main_3 : local_ring_condition := fun _ _ hO =>
  ⟨fun _ _ he h0 h_derivation_6 _ _ _ _ _ _ hp hq hxo hyo hγ hγ' hxe h_y_decomp => existence_close_sum_with_unit hO he h0 h_derivation_6 hp hq hxo hyo hγ hγ' hxe h_y_decomp,
    fun _ _ hu hm h_mu_bound_2 => torsion_free_under_valuation hO hu hm h_mu_bound_2⟩

end valuation_height_bounds_3.derivation_height_main
