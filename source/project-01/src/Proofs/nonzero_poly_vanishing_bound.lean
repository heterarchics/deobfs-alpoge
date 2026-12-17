import Proofs.poly_coefficient_norms
import Proofs.vanishing_poly_height_bound
import Proofs.poly_height_bound_transfer

set_option autoImplicit false

noncomputable section
namespace diophantine_height_inequalities
open height_comparison_framework height_comparison_framework.extended_scheme_height_properties NumberField Height MvPolynomial Module bounded_height_framework_2.V bounded_height_framework_2.additive_point_functor
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions has_small_degree_annihilator cauchy_determinant bounded_poly_closure_properties_holds)

theorem card_bound_multivariate_set (m e : ℕ) : (finite_set_satisfying (Fin m) e).toFinset.card ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m := by
  classical
  let mon : (Fin m → Fin (e + 1)) → Fin m →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_nat_degree_bound_3 : ∀ H : MvPolynomial (Fin m) ℤ, bounded_height_number_field_conditions e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩, Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, bounded_height_number_field_conditions e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin m → Fin (e + 1) =>
    Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H v => H.coeff (mon v)) (fun H hH => ?_) (fun H hH H' h_apply_14 h => ?_)).trans ?_
  · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 ?_)
    have := hcoeff H (by simpa using hH) (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound_3 H (by simpa using hH) a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound_3 H' (by simpa using h_apply_14) a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']
  · rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    have : (0 : ℤ) < 2 ^ e := by positivity
    push_cast
    rw [pow_add]
    linarith

theorem next_ideal_sheaf_data (m e : ℕ) : ∃ H : MvPolynomial (Fin m) ℤ, H ≠ 0 ∧
    H.totalDegree ≤ (2 ^ (e + 2)) ^ (e + 1) ^ m * e ∧
    ∀ (F : Type) [Field F] (x : Fin m → F), has_small_degree_annihilator e x → aeval x H = 0 := by
  classical
  refine ⟨∏ H ∈ (finite_set_satisfying (Fin m) e).toFinset.erase 0, H,
    Finset.prod_ne_zero_iff.2 fun H hH => Finset.ne_of_mem_erase hH, ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun H hH =>
      ((Set.Finite.mem_toFinset _).1 (Finset.mem_of_mem_erase hH)).1).trans ?_)
    exact Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (card_bound_multivariate_set m e))
  · rintro F _ x ⟨H, h0, hb, hx⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h0, (Set.Finite.mem_toFinset _).2 hb⟩) hx

theorem holds_for_diophantine_height_inequalities (m : ℕ) (j : Fin (m + 3)) : bounded_height_number_field_conditions 1 (evaluation_2 m j) := by
  obtain ⟨-, h0, hX, hC, -⟩ := bounded_poly_closure_properties_holds (Fin m ⊕ Empty) Empty 1 1 0 0
  induction j using fin_succ_three_induction with
  | h0 => exact h0
  | h1 => exact h0
  | h2 => exact hC 1 (by norm_num)
  | h k => exact hX _

theorem with_growth_function {E : ℕ → ℕ} (hQ : polynomial_height_and_nat_abs_sum E) {m g : ℕ} (hm : 1 ≤ m) (hg₀ : g = m * (m + 4)) :
    auxiliary_polynomial_height_bound_diophantine_height_inequalities m ((2 ^ (E g + 2)) ^ (E g + 1) ^ m * E g) (E g) := by
  have hcard : Fintype.card (Fin m ⊕ Empty) + Fintype.card (Fin m × Fin (m + 3)) ≤ g := by
    rw [hg₀, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_empty]
    exact le_of_eq (by ring)
  have hg : 2 * m ≤ g := by nlinarith
  have hb : ∀ q : Fin m × Fin (m + 3), bounded_height_number_field_conditions g (evaluation_2 m (image_of_e_as_finset q.1) - evaluation_2 m q.2) := fun q => by
    rw [sub_eq_add_neg]
    exact (bounded_poly_closure_properties_holds _ Empty 2 g _ 0).1 (by omega) ((bounded_poly_closure_properties_holds _ Empty 1 1 _ _).2.2.2.2.2.1 (holds_for_diophantine_height_inequalities m _)
      ((bounded_poly_closure_properties_holds _ Empty 1 1 _ 0).2.2.2.2.1 (holds_for_diophantine_height_inequalities m _)))
  have hb1 : bounded_height_number_field_conditions g (1 : MvPolynomial (Fin m ⊕ Empty) ℤ) :=
    (bounded_poly_closure_properties_holds _ Empty 1 g _ 0).1 (by omega) (holds_for_diophantine_height_inequalities m 2)
  obtain ⟨H, h_alg_indep_apply, hd, hH⟩ := next_ideal_sheaf_data m (E g)
  refine ⟨H, h_alg_indep_apply, hd, fun F _ _ z z0 term_one_x total_scale hz a b ha hb' => ?_⟩
  have existence_special_eigenvector : ∀ j, aeval (Sum.elim (fun k => z (image_of_e_as_finset k)) fun e : Empty => e.elim) (evaluation_2 m j) = z j := fun j => by
    induction j using fin_succ_three_induction with
    | h0 => rw [z0, xi_zero_at_zero, map_zero]
    | h1 => rw [term_one_x, at_one_height_bound_auxiliary, map_zero]
    | h2 => rw [total_scale, at_two_height_bound_auxiliary, map_one]
    | h k => rw [at_succ_embedding, aeval_X, Sum.elim_inl]
  have hQ' := hQ g (Fin m) Empty (Fin m × Fin (m + 3)) (fun e => e.elim)
    (fun q => evaluation_2 m (image_of_e_as_finset q.1) - evaluation_2 m q.2) (fun _ => 1) hcard (fun e => e.elim) (fun q => ⟨hb q, hb1⟩)
    F (Sum.elim (fun k => z (image_of_e_as_finset k)) fun e => e.elim)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim) (fun q => z (image_of_e_as_finset q.1) - z q.2) (height_comparison_framework.extended_scheme_height_properties.ratio_mod_p F)
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun q => by simp [existence_special_eigenvector])
    (fun s q => by simp [height_comparison_framework.extended_scheme_height_properties.ratio_mod_p, Fintype.sum_sum_type, pderiv_formula, apply_ite (aeval _)])
  have a_sq_le_j := fun v => det_product_inverse (fun q => z (image_of_e_as_finset q.1) - z q.2) (a v) fun k => (ha v k).1
  have h_det_product_inverse := fun w => det_product_inverse (fun q => z (image_of_e_as_finset q.1) - z q.2) (b w) fun k => (hb' w k).1
  have h := hQ'.resolve_left (fun h => hz (hH F _ h)) (fun v k => (k, a v k)) (fun w k => (k, b w k))
    (fun v => by rw [a_sq_le_j]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (ha v k).2))
    (fun w => by rw [h_det_product_inverse]; exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hb' w k).2))
  simp only [height_sum_diophantine_approximation_framework_2_2, a_sq_le_j, h_det_product_inverse, Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 / (2 * m + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hg)
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _)) le_rfl))
  rw [height_correction_term_height_bound_auxiliary]
  congr!

end diophantine_height_inequalities
