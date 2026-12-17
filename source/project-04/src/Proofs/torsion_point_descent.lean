import Mathlib
import Proofs.division_algebra_height_chain
import Proofs.weierstrass_p_sigma_lattice
import Proofs.weierstrass_p_analytic
import Proofs.torsion_absval_bounds
import Proofs.adic_valuation_bounds
import Proofs.adic_approximation_error_bounds
import Proofs.place_height_bounds
import Proofs.height_field_extension_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma lattice_inclusion {l : ℂ} (Λ : lattice_relation_data l) : Λ.L1.lattice ≤ Λ.L2.lattice := by
  unfold PeriodPair.lattice
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [Λ.omega1_relation]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))
  · rw [Set.mem_singleton_iff.mp hz, Λ.hM1]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))

lemma l_ne_zero_one {l : ℂ} (Λ : lattice_relation_data l) : l ≠ 0 ∧ l ≠ 1 := by
  have key : ¬ (l = 0 ∨ l = 1) := by
    intro hl
    obtain ⟨z, hz, hwp⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_sigma_theorem_4 Λ.L1 (l + a_le_t_minus_invR_times_J_t_eq_one l / 3)
    have hns := elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_analytic_properties.addition_formula_nonsingular Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l) hz
    rw [elliptic_torsion_conjecture.weierstrass_period_bounds.U.period_pair_determines_lattice Λ.L1 l Λ.def_legendre_transform] at hns
    have hx : elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization Λ.L1 (a_le_t_minus_invR_times_J_t_eq_one l) z = l := by
      simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.U.shifted_weierstrass_p_weierstrass_curve_parametrization, hwp]; ring
    rw [hx] at hns
    rw [nonsingular_iff', equation_iff'] at hns
    obtain ⟨he, hd⟩ := hns
    simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one] at he hd
    have hy : elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization Λ.L1 z = 0 := by
      rcases hl with rfl | rfl
      · have : elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
      · have : elliptic_torsion_conjecture.weierstrass_period_bounds.U.half_deriv_weierstrass_p_weierstrass_curve_parametrization Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
    rw [hy] at hd
    rcases hl with rfl | rfl <;> norm_num at hd
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma torsion_transfer_across_curves (W₁ W₂ : WeierstrassCurve ℂ) (hW : W₁ = W₂) (x y : ℂ)
    (h1 : W₁.toAffine.Nonsingular x y) (h2 : W₂.toAffine.Nonsingular x y) (n : ℕ)
    (hn : n • (Point.some x y h2 : W₂.toAffine.Point) = 0) :
    n • (Point.some x y h1 : W₁.toAffine.Point) = 0 := by
  subst hW
  exact hn

lemma map_lattice_compat (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l) :
    (augmented_label lF).map (algebraMap F ℂ) = augmented_label l := by
  simp only [WeierstrassCurve.map, augmented_label, a_le_t_minus_invR_times_J_t_eq_one, map_zero, map_neg, map_add, map_one,
    IntermediateField.algebraMap_apply, hl]

lemma torsion_point_descent (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l)
    (T : (augmented_label l).toAffine.Point) (hT : T ≠ 0) (hx : X_sub_C_ne_zero_2 T ∈ F) (hy : elliptic_torsion_conjecture.V.point_y_coordinate T ∈ F) (n : ℕ)
    (hn : n • T = 0) :
    ∃ main_theorem_hypotheses_bounded_degree_family_properties : (augmented_label lF).toAffine.Point, ((X_sub_C_ne_zero_2 main_theorem_hypotheses_bounded_degree_family_properties : F) : ℂ) = X_sub_C_ne_zero_2 T ∧ n • main_theorem_hypotheses_bounded_degree_family_properties = 0 ∧ main_theorem_hypotheses_bounded_degree_family_properties ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x ∈ F := hx
    have hy' : y ∈ F := hy
    have hW := map_lattice_compat F lF hl
    have hF : (augmented_label lF).toAffine.Nonsingular (⟨x, hx'⟩ : F) ⟨y, hy'⟩ := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := (augmented_label lF).toAffine)
        (f := algebraMap F ℂ) (algebraMap F ℂ).injective]
      show ((augmented_label lF).map (algebraMap F ℂ)).toAffine.Nonsingular x y
      rw [hW]
      exact h
    refine ⟨.some _ _ hF, rfl, ?_, Point.some_ne_zero _⟩
    have hinj : Function.Injective (elliptic_torsion_conjecture.V.span_2 lF ℂ) := Point.map_injective _
    apply hinj
    rw [map_nsmul, map_zero]
    exact torsion_transfer_across_curves ((augmented_label lF).baseChange ℂ) (augmented_label l) hW x y _ h n hn

lemma finite_dim_intermediate_field_exists (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (term_qhovrv : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin term_qhovrv
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

section Bounds

variable {F : Type} [Field F]

lemma root_bound_nonarchimedean_torsion_descent_height_bounds (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {r a b c : F}
    {B : ℝ} (hB : 1 ≤ B) (ha : w a ≤ B) (hb : w b ≤ B) (hc : w c ≤ B)
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ B := by
  by_contra hr
  rw [not_le] at hr
  have h1 : 1 < w r := lt_of_le_of_lt hB hr
  have h_cubic_identity : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ B * w r ^ 2 := by
    rw [h_cubic_identity, AbsoluteValue.map_neg]
    have p1 : w (a * r ^ 2) ≤ B * w r ^ 2 := by
      rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity)
    have p2 : w (b * r) ≤ B * w r ^ 2 := by
      rw [map_mul]
      have : w r ≤ w r ^ 2 := by nlinarith
      calc w b * w r ≤ B * w r := mul_le_mul_of_nonneg_right hb (w.nonneg _)
        _ ≤ B * w r ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have two_pow_le_ack_three : w c ≤ B * w r ^ 2 := by
      have : 1 ≤ w r ^ 2 := by nlinarith
      nlinarith
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le p1 p2)) two_pow_le_ack_three)
  rw [map_pow] at e
  have hpos : 0 < w r ^ 2 := by positivity
  have : w r * w r ^ 2 ≤ B * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

lemma root_bound_archimedean_torsion_descent_height_bounds (w : AbsoluteValue F ℝ) {r a b c : F}
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ 1 + w a + w b + w c := by
  by_cases hr : w r ≤ 1
  · have := w.nonneg a; have := w.nonneg b; have := w.nonneg c; linarith
  rw [not_le] at hr
  have h_cubic_identity : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ w a * w r ^ 2 + w b * w r + w c := by
    rw [h_cubic_identity, AbsoluteValue.map_neg]
    calc w (a * r ^ 2 + b * r + c) ≤ w (a * r ^ 2 + b * r) + w c := w.add_le _ _
      _ ≤ w (a * r ^ 2) + w (b * r) + w c := by linarith [w.add_le (a * r ^ 2) (b * r)]
      _ = _ := by rw [map_mul, map_mul, map_pow]
  rw [map_pow] at e
  have ha := w.nonneg a; have hb := w.nonneg b; have hc := w.nonneg c
  have h2 : w r ≤ w r ^ 2 := by nlinarith
  have h3 : 1 ≤ w r ^ 2 := by nlinarith
  have e2 : w r * w r ^ 2 ≤ (w a + w b + w c) * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right e2 (by positivity)
  linarith

end Bounds

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.V.torsion_absolute_value_bounds

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def bounded_degree_and_height_condition {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x i + l)

def kth_power_subalgebra_galois_action {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x i + l))

lemma sum_nonarchimedean_bound (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {α : Type*} (s : Set α) (hs : s.Finite) (x : α → F) (l : F)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (bounded_degree_and_height_condition s x l) ≤ X ^ 2 ∧ w (kth_power_subalgebra_galois_action s x l) ≤ X ^ 3 := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have period_matrix_col0 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have main_implication_one_holds_number_theoretic_transfer : w (a_le_t_minus_invR_times_J_t_eq_one l) ≤ X := by
    unfold a_le_t_minus_invR_times_J_t_eq_one
    rw [AbsoluteValue.map_neg]
    exact absval_nonarchimedean_add w hna period_matrix_col0 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x i + l) ≤ X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    refine absval_nonarchimedean_add w hna (absval_nonarchimedean_add w hna ?_ ?_) (hl.trans hX2)
    · exact absval_nat_mul_le_of_nat_bounded w hint 3 (absval_pow_bound w hxi 2)
    · exact (absval_mul_bound w (absval_nat_mul_le_of_nat_bounded w hint 2 main_implication_one_holds_number_theoretic_transfer) hxi h_log_height_nonneg_3).trans_eq (by ring)
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    exact (absval_mul_bound w (absval_mul_bound w hxi (absval_nonarchimedean_sub w hna hxi period_matrix_col0) h_log_height_nonneg_3) (absval_nonarchimedean_sub w hna hxi hl)
      (by positivity)).trans_eq (by ring)
  refine ⟨absval_nonarchimedean_sum_bound w hna hs _ _ (by positivity) hf', ?_⟩
  refine absval_nonarchimedean_sum_bound w hna hs _ _ (by positivity) fun i hi => ?_
  refine absval_nonarchimedean_add w hna (absval_nat_mul_le_of_nat_bounded w hint 2 (hf i hi)) ?_
  exact (absval_mul_bound w (hx i hi) (hf' i hi) h_log_height_nonneg_3).trans_eq (by ring)

lemma sum_archimedean_bound (w : AbsoluteValue F ℝ) (logHeight_nat_bound : ∀ k : ℕ, w (k : F) = k) {α : Type*} (s : Set α)
    (hs : s.Finite) (x : α → F) (l : F) (N X : ℝ) (hN : (s.ncard : ℝ) ≤ N) (hX : 1 ≤ X)
    (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (bounded_degree_and_height_condition s x l) ≤ N * (8 * X ^ 2) ∧ w (kth_power_subalgebra_galois_action s x l) ≤ N * (16 * X ^ 3) := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hsum : ∀ (g : α → F) (B : ℝ), 0 ≤ B → (∀ i ∈ s, w (g i) ≤ B) →
      w (∑ᶠ i ∈ s, g i) ≤ N * B := fun g B hB h =>
    (absval_finite_sum_bound w hs g B h).trans (mul_le_mul_of_nonneg_right hN hB)
  have main_implication_one_holds_number_theoretic_transfer : w (a_le_t_minus_invR_times_J_t_eq_one l) ≤ 2 * X := by
    unfold a_le_t_minus_invR_times_J_t_eq_one
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x i + l) ≤ 8 * X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    have e1 := w.add_le (3 * x i ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x i) l
    have e2 := w.add_le (3 * x i ^ 2) (2 * a_le_t_minus_invR_times_J_t_eq_one l * x i)
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 3, map_mul, absval_nat_mul_eq_mul w logHeight_nat_bound 2, map_pow] at e2
    have p1 : w (x i) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxi 2
    have p2 : w (a_le_t_minus_invR_times_J_t_eq_one l) * w (x i) ≤ (2 * X) * X := mul_le_mul main_implication_one_holds_number_theoretic_transfer hxi (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ 4 * X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    have q_bracket_bound : w (x i - 1) ≤ 2 * X := by
      have := absval_sub_triangle_ineq w (x i) 1
      rw [map_one] at this
      linarith
    have pm_identity : w (x i - l) ≤ 2 * X := by
      have := absval_sub_triangle_ineq w (x i) l
      linarith
    exact (absval_mul_bound w (absval_mul_bound w hxi q_bracket_bound h_log_height_nonneg_3) pm_identity (by positivity)).trans_eq (by ring)
  refine ⟨hsum _ _ (by positivity) hf', hsum _ _ (by positivity) fun i hi => ?_⟩
  have e := w.add_le (2 * (x i * (x i - 1) * (x i - l))) (x i * (3 * x i ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x i + l))
  rw [absval_nat_mul_eq_mul w logHeight_nat_bound 2] at e
  have em := map_mul w (x i) (3 * x i ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x i + l)
  have p := mul_le_mul (hx i hi) (hf' i hi) (w.nonneg _) h_log_height_nonneg_3
  have := hf i hi
  have e2 : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  nlinarith

structure root_coefficient_relations (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * a_le_t_minus_invR_times_J_t_eq_one l * t1 - 7 * t2

lemma root_of_cubic_from_symmetric (r : Fin 3 → F) (i : Fin 3) :
    r i ^ 3 + (-(r 0 + r 1 + r 2)) * r i ^ 2 + (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * r i +
      (-(r 0 * r 1 * r 2)) = 0 := by
  fin_cases i <;> simp <;> ring

lemma nonarchimedean_root_bound_from_relations (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {l t1 t2 : F} {r : Fin 3 → F} (hR : root_coefficient_relations l t1 t2 r)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (h1 : w t1 ≤ X ^ 2) (h2 : w t2 ≤ X ^ 3) :
    ∀ i : Fin 8, w (coefficient_vector_from_roots l r i.succ) ≤ X ^ 3 := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_x_cubed_le : X ^ 2 ≤ X ^ 3 := by nlinarith
  have period_matrix_col0 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have main_implication_one_holds_number_theoretic_transfer : w (a_le_t_minus_invR_times_J_t_eq_one l) ≤ X := by
    unfold a_le_t_minus_invR_times_J_t_eq_one
    rw [AbsoluteValue.map_neg]
    exact absval_nonarchimedean_add w hna period_matrix_col0 hl
  have eval_rename_sum_inr_eq_aeval_map : w (-(r 0 + r 1 + r 2)) ≤ X ^ 3 := by
    rw [hR.c2]; exact main_implication_one_holds_number_theoretic_transfer.trans (hX2.trans h_x_cubed_le)
  have bounded_rational_projection_with_lifting_main_implication_chains : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X ^ 3 := by
    rw [hR.c1]; exact (absval_nonarchimedean_sub w hna (hl.trans hX2) (absval_nat_mul_le_of_nat_bounded w hint 5 h1)).trans h_x_cubed_le
  have main_implication_chain_main_implication_chains_2 : w (-(r 0 * r 1 * r 2)) ≤ X ^ 3 := by
    rw [hR.c0]
    refine absval_nonarchimedean_sub w hna ?_ (absval_nat_mul_le_of_nat_bounded w hint 7 h2)
    have : w (-4 * a_le_t_minus_invR_times_J_t_eq_one l * t1) = w (4 * (a_le_t_minus_invR_times_J_t_eq_one l * t1)) := by
      rw [show (-4 : F) * a_le_t_minus_invR_times_J_t_eq_one l * t1 = -(4 * (a_le_t_minus_invR_times_J_t_eq_one l * t1)) by ring, AbsoluteValue.map_neg]
    rw [this]
    exact absval_nat_mul_le_of_nat_bounded w hint 4 ((absval_mul_bound w main_implication_one_holds_number_theoretic_transfer h1 h_log_height_nonneg_3).trans_eq (by ring))
  have hr : ∀ j : Fin 3, w (r j) ≤ X ^ 3 := fun j =>
    root_bound_nonarchimedean_torsion_descent_height_bounds w hna (one_le_pow₀ hX) eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_with_lifting_main_implication_chains main_implication_chain_main_implication_chains_2 (root_of_cubic_from_symmetric r j)
  intro i
  fin_cases i
  · exact hl.trans (hX2.trans h_x_cubed_le)
  · show w (-(1 + l)) ≤ _
    exact (show w (a_le_t_minus_invR_times_J_t_eq_one l) ≤ X by exact main_implication_one_holds_number_theoretic_transfer).trans (hX2.trans h_x_cubed_le)
  · exact eval_rename_sum_inr_eq_aeval_map
  · exact bounded_rational_projection_with_lifting_main_implication_chains
  · exact main_implication_chain_main_implication_chains_2
  · exact hr 0
  · exact hr 1
  · exact hr 2

lemma archimedean_root_bound_from_relations (w : AbsoluteValue F ℝ) (logHeight_nat_bound : ∀ k : ℕ, w (k : F) = k) {l t1 t2 : F}
    {r : Fin 3 → F} (hR : root_coefficient_relations l t1 t2 r) (N X : ℝ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : w l ≤ X)
    (h1 : w t1 ≤ N * (8 * X ^ 2)) (h2 : w t2 ≤ N * (16 * X ^ 3)) :
    ∀ i : Fin 8, w (coefficient_vector_from_roots l r i.succ) ≤ 220 * N * X ^ 3 := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_x_cubed_le : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN
  have main_implication_one_holds_number_theoretic_transfer : w (a_le_t_minus_invR_times_J_t_eq_one l) ≤ 2 * X := by
    unfold a_le_t_minus_invR_times_J_t_eq_one
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have eval_rename_sum_inr_eq_aeval_map : w (-(r 0 + r 1 + r 2)) ≤ 2 * X := by rw [hR.c2]; exact main_implication_one_holds_number_theoretic_transfer
  have bounded_rational_projection_with_lifting_main_implication_chains : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X + 40 * N * X ^ 2 := by
    rw [hR.c1]
    have := absval_sub_triangle_ineq w l (5 * t1)
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 5] at this
    linarith
  have main_implication_chain_main_implication_chains_2 : w (-(r 0 * r 1 * r 2)) ≤ 176 * N * X ^ 3 := by
    rw [hR.c0]
    have := absval_sub_triangle_ineq w (-4 * a_le_t_minus_invR_times_J_t_eq_one l * t1) (7 * t2)
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 7] at this
    have h4 : w (-4 * a_le_t_minus_invR_times_J_t_eq_one l * t1) = 4 * (w (a_le_t_minus_invR_times_J_t_eq_one l) * w t1) := by
      rw [show (-4 : F) * a_le_t_minus_invR_times_J_t_eq_one l * t1 = -(4 * (a_le_t_minus_invR_times_J_t_eq_one l * t1)) by ring, AbsoluteValue.map_neg,
        absval_nat_mul_eq_mul w logHeight_nat_bound 4, map_mul]
    have p : w (a_le_t_minus_invR_times_J_t_eq_one l) * w t1 ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul main_implication_one_holds_number_theoretic_transfer h1 (w.nonneg _) (by positivity)
    nlinarith
  have hr : ∀ j : Fin 3, w (r j) ≤ 220 * N * X ^ 3 := by
    intro j
    have := root_bound_archimedean_torsion_descent_height_bounds w (root_of_cubic_from_symmetric r j)
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  have h_det_norm_lower_bound : X ≤ N * X ^ 3 := hX2.trans (h_x_cubed_le.trans hNX)
  intro i
  fin_cases i
  · show w l ≤ _; nlinarith
  · show w (-(1 + l)) ≤ _
    have : w (a_le_t_minus_invR_times_J_t_eq_one l) ≤ 2 * X := main_implication_one_holds_number_theoretic_transfer
    unfold a_le_t_minus_invR_times_J_t_eq_one at this
    nlinarith
  · show w (-(r 0 + r 1 + r 2)) ≤ _; nlinarith
  · show w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ _
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  · show w (-(r 0 * r 1 * r 2)) ≤ _; nlinarith
  · exact hr 0
  · exact hr 1
  · exact hr 2

end Entries

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.V.torsion_absolute_value_bounds NumberField

noncomputable section

lemma cubic_poly_coeff_injective {R : Type} [CommRing R] (a b c a' b' c' : R)
    (h : X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 3 + Polynomial.C a' * X ^ 2 + Polynomial.C b' * X + Polynomial.C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

lemma cubic_expansion_from_roots {R : Type} [CommRing R] (ρ : Fin 3 → R) :
    ∏ i : Fin 3, (X - Polynomial.C (ρ i)) =
      X ^ 3 + Polynomial.C (-(ρ 0 + ρ 1 + ρ 2)) * X ^ 2 +
        Polynomial.C (ρ 0 * ρ 1 + ρ 0 * ρ 2 + ρ 1 * ρ 2) * X + Polynomial.C (-(ρ 0 * ρ 1 * ρ 2)) := by
  rw [Fin.prod_univ_three]
  simp only [map_neg, map_add, map_mul]
  ring

lemma log_million_bound : Real.log ((10 : ℝ) ^ 6) ≤ 143 / 10 := by
  have one_minus_s_sq : (10 : ℝ) ^ 6 < Real.exp 14 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ^ 6 < 2.7182818283 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h.le 14
  have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr one_minus_s_sq
  exact le_of_lt (this.trans (by norm_num))

theorem nested_height_bound_division_points (h_torsion_coords : elliptic_torsion_conjecture.weierstrass_period_bounds.U.algebraic_torsion_coordinates) : elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_main_chain.height_bound_division_points := by
  intro l Λ K1 _ _ ι l1 r l_ne_one hg
  obtain ⟨h_last_bound_2, l_ne_zero_one_proof⟩ := l_ne_zero_one Λ
  have h_reg_cond := lattice_inclusion Λ
  set analytic_group_data := elliptic_torsion_conjecture.weierstrass_period_bounds.U.point_subgroup_from_lattice Λ.L1 Λ.L2 (a_le_t_minus_invR_times_J_t_eq_one l) (augmented_label l) with h_c_def_3
  haveI : Finite analytic_group_data := (elliptic_torsion_conjecture.weierstrass_period_bounds.utility_lemma_3 l Λ.L1 Λ.L2 Λ.def_legendre_transform h_reg_cond).1
  have add_order_eq_n : to_fin_conversion l analytic_group_data = Λ.N := elliptic_torsion_conjecture.weierstrass_period_bounds.universe_satisfies_determinant_period_ratio l Λ.L1 Λ.L2 Λ.M Λ.def_legendre_transform Λ.omega1_relation Λ.hM1
  have g_plus_two_le_error : Λ.lattice_relation_polynomial_family 2 = g l analytic_group_data := by
    have hb : Λ.component_eval_map 2 = Λ.L2 := by simp [lattice_relation_data.component_eval_map]
    rw [lattice_relation_data.lattice_relation_polynomial_family, hb]
    exact elliptic_torsion_conjecture.weierstrass_period_bounds.utility_lemma_2 l Λ.L1 Λ.L2 Λ.def_legendre_transform h_reg_cond
  have hn : 0 < to_fin_conversion l analytic_group_data := positive_torsion_absolute_value_bounds l analytic_group_data
  rw [g_plus_two_le_error, cubic_expansion_from_roots] at hg
  obtain ⟨norm_inv_two_complex_le_one, hc1, hc0⟩ := cubic_poly_coeff_injective _ _ _ _ _ _ hg
  have h_is_algebraic_7 : IsAlgebraic ℚ l := by
    rw [← l_ne_one]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l1).algHom ι.toRatAlgHom
  have hypothesis_name : ∀ T ∈ nonzero_points_set l analytic_group_data, IsIntegral ℚ (X_sub_C_ne_zero_2 T) ∧ IsIntegral ℚ (elliptic_torsion_conjecture.V.point_y_coordinate T) := by
    intro T hT
    cases T with
    | zero => exact absurd rfl hT.2
    | some x y h =>
      have norm_eq_self := scalar_annihilates_point l analytic_group_data hT.1
      have hfo : addOrderOf (Point.some x y h : (augmented_label l).toAffine.Point) ≠ 0 :=
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, norm_eq_self⟩).addOrderOf_pos.ne'
      obtain ⟨ha, hb⟩ := h_torsion_coords l h_is_algebraic_7 x y h hfo
      exact ⟨ha.isIntegral, hb.isIntegral⟩
  set S : Set ℂ := X_sub_C_ne_zero_2 '' nonzero_points_set l analytic_group_data ∪ elliptic_torsion_conjecture.V.point_y_coordinate '' nonzero_points_set l analytic_group_data with hS
  have h_finite_7 : S.Finite := ((nonzero_points_finite l analytic_group_data).image _).union ((nonzero_points_finite l analytic_group_data).image _)
  have h_weight_bound : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (hypothesis_name T hT).1
    · exact (hypothesis_name T hT).2
  obtain ⟨F, hfd, h_finite_dim_8, h_finite_dim_field⟩ := finite_dim_intermediate_field_exists K1 ι S h_finite_7 h_weight_bound
  have : NumberField F := {}
  let φ : K1 →+* F := ι.codRestrict F h_finite_dim_8
  have hφ : ∀ a, ((φ a : F) : ℂ) = ι a := fun a => rfl
  set lF : F := φ l1 with h_lf_def
  have h_log_f : (lF : ℂ) = l := l_ne_one
  have lf_ne_zero : lF ≠ 0 := by
    intro h; apply h_last_bound_2; rw [← h_log_f, h]; rfl
  have h_invariant_field : lF ≠ 1 := by
    intro h; apply l_ne_zero_one_proof; rw [← h_log_f, h]; rfl
  let j_invariant_formula_sigma_embedding_derivations : (augmented_label l).toAffine.Point → F := fun T =>
    @dite _ (X_sub_C_ne_zero_2 T ∈ F) (Classical.propDecidable _) (fun h => ⟨X_sub_C_ne_zero_2 T, h⟩) (fun _ => 0)
  have hxF : ∀ T ∈ nonzero_points_set l analytic_group_data, ((j_invariant_formula_sigma_embedding_derivations T : F) : ℂ) = X_sub_C_ne_zero_2 T := by
    intro T hT
    simp only [j_invariant_formula_sigma_embedding_derivations]
    split
    · rfl
    · next h => exact absurd (h_finite_dim_field (Or.inl ⟨T, hT, rfl⟩)) h
  have h_cone_admissibility : ∀ T ∈ nonzero_points_set l analytic_group_data, ∃ main_theorem_hypotheses_bounded_degree_family_properties : (augmented_label lF).toAffine.Point,
      X_sub_C_ne_zero_2 main_theorem_hypotheses_bounded_degree_family_properties = j_invariant_formula_sigma_embedding_derivations T ∧ to_fin_conversion l analytic_group_data • main_theorem_hypotheses_bounded_degree_family_properties = 0 ∧ main_theorem_hypotheses_bounded_degree_family_properties ≠ 0 := by
    intro T hT
    obtain ⟨main_theorem_hypotheses_bounded_degree_family_properties, h1, h2, h3⟩ := torsion_point_descent F lF h_log_f T hT.2 (h_finite_dim_field (Or.inl ⟨T, hT, rfl⟩))
      (h_finite_dim_field (Or.inr ⟨T, hT, rfl⟩)) _ (scalar_annihilates_point l analytic_group_data hT.1)
    exact ⟨main_theorem_hypotheses_bounded_degree_family_properties, Subtype.ext (h1.trans (hxF T hT).symm), h2, h3⟩
  set valuation_matrix_def : F := bounded_degree_and_height_condition (nonzero_points_set l analytic_group_data) j_invariant_formula_sigma_embedding_derivations lF with h_val_matrix
  set triangulation_ring_hom : F := kth_power_subalgebra_galois_action (nonzero_points_set l analytic_group_data) j_invariant_formula_sigma_embedding_derivations lF with ring_hom_def
  have h_nonzero_finite := nonzero_points_finite l analytic_group_data
  have hA : ∀ z : F, algebraMap F ℂ z = (z : ℂ) := fun _ => rfl
  have deriv_sum_eq : (valuation_matrix_def : ℂ) = sum_deriv_f_eval l analytic_group_data := by
    rw [h_val_matrix, bounded_degree_and_height_condition, sum_deriv_f_eval, finsum_mem_eq_finite_toFinset_sum _ h_nonzero_finite,
      finsum_mem_eq_finite_toFinset_sum _ h_nonzero_finite, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [poly_f_derivative_eval]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, a_le_t_minus_invR_times_J_t_eq_one]
    simp only [hA, hxF T hT, h_log_f]
  have complex_eq_sum_deriv : (triangulation_ring_hom : ℂ) = sum_2f_plus_x_deriv l analytic_group_data := by
    rw [ring_hom_def, kth_power_subalgebra_galois_action, sum_2f_plus_x_deriv, finsum_mem_eq_finite_toFinset_sum _ h_nonzero_finite,
      finsum_mem_eq_finite_toFinset_sum _ h_nonzero_finite, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [poly_f_derivative_eval, poly_f_eval]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, a_le_t_minus_invR_times_J_t_eq_one]
    simp only [hA, hxF T hT, h_log_f]
  set linear_combination_ofR : Fin 3 → F := fun i => φ (r i) with h_linear_comb_def
  have hR : root_coefficient_relations lF valuation_matrix_def triangulation_ring_hom linear_combination_ofR := by
    refine ⟨?_, ?_, ?_⟩
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, a_le_t_minus_invR_times_J_t_eq_one]
      simp only [hA, h_linear_comb_def, hφ, h_log_f]
      have h := norm_inv_two_complex_le_one
      simp only [a_le_t_minus_invR_times_J_t_eq_one] at h
      linear_combination -h
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, a_le_t_minus_invR_times_J_t_eq_one]
      simp only [hA, h_linear_comb_def, hφ, h_log_f, deriv_sum_eq]
      linear_combination -hc1
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, a_le_t_minus_invR_times_J_t_eq_one]
      simp only [hA, h_linear_comb_def, hφ, h_log_f, deriv_sum_eq, complex_eq_sum_deriv]
      have h := hc0
      simp only [a_le_t_minus_invR_times_J_t_eq_one] at h
      linear_combination -h
  have kernel_nonzero : coefficient_vector_from_roots l1 r ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have p_adic_instances := elliptic_torsion_conjecture.G.log_height_normalized_invariant_under_embedding K1 F φ (Fin 9) (coefficient_vector_from_roots l1 r) kernel_nonzero
  have height_invariance_under_field_embedding : (fun i => φ (coefficient_vector_from_roots l1 r i)) = coefficient_vector_from_roots lF linear_combination_ofR := by
    funext i
    fin_cases i <;> simp [coefficient_vector_from_roots, h_linear_comb_def, h_lf_def]
  rw [height_invariance_under_field_embedding] at p_adic_instances
  rw [← p_adic_instances, ← (elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations K1 F φ l1), ← add_order_eq_n]
  set N : ℕ := to_fin_conversion l analytic_group_data with card_def_2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 8 → F := fun i => coefficient_vector_from_roots lF linear_combination_ofR i.succ with hy
  have he : coefficient_vector_from_roots lF linear_combination_ofR = elliptic_torsion_conjecture.G.extend_with_one y ∘ finSuccEquiv 8 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [elliptic_torsion_conjecture.G.extend_with_one, coefficient_vector_from_roots]
    | succ j => simp [elliptic_torsion_conjecture.G.extend_with_one, hy]
  rw [he, Height.logHeight_comp_equiv]
  set c : ℝ := 10 ^ 6 * (N : ℝ) ^ 7 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have valuation_bound_submodule_2 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : ∀ (v : FinitePlace F) (i : Fin 8),
      v (y i) ≤ max 1 (v lF) ^ 3 * ((v (N : F))⁻¹) ^ 6 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    have hnpos : 0 < v (N : F) := FinitePlace.pos_iff.mpr valuation_bound_submodule_2
    set ι' := (v (N : F))⁻¹ with hι'
    have h_analyticity_param : 1 ≤ ι' := (one_le_inv₀ hnpos).mpr (finite_place_nat_le_one_torsion_absolute_value_bounds v N)
    have hx : ∀ T ∈ nonzero_points_set l analytic_group_data, v (j_invariant_formula_sigma_embedding_derivations T) ≤ m * ι' ^ 2 := by
      intro T hT
      obtain ⟨main_theorem_hypotheses_bounded_degree_family_properties, h1, h2, h3⟩ := h_cone_admissibility T hT
      have h := finite_place_torsion_bound elliptic_torsion_conjecture.C.main_result_16 v lf_ne_zero h_invariant_field hn h2 h3
      rw [h1] at h
      rw [hι', inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hX : 1 ≤ m * ι' ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_analyticity_param)
    have h_le_bound : v lF ≤ m * ι' ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_analyticity_param))
    obtain ⟨h1, h2⟩ := sum_nonarchimedean_bound v.val (fun x y => v.add_le x y) (finite_place_nat_le_one_torsion_absolute_value_bounds v) (nonzero_points_set l analytic_group_data) h_nonzero_finite j_invariant_formula_sigma_embedding_derivations lF
      (m * ι' ^ 2) hX h_le_bound hx
    have := nonarchimedean_root_bound_from_relations v.val (fun x y => v.add_le x y) (finite_place_nat_le_one_torsion_absolute_value_bounds v) hR (m * ι' ^ 2) hX h_le_bound h1 h2 i
    exact this.trans_eq (by ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 8), v (y i) ≤ c * max 1 (v lF) ^ 3 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    set X : ℝ := 15 * (N : ℝ) ^ 2 * m with h_deriv_continuous_2
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_deriv_continuous_2]; nlinarith
    have h_le_bound : v lF ≤ X := hlm.trans (by rw [h_deriv_continuous_2]; nlinarith)
    have hx : ∀ T ∈ nonzero_points_set l analytic_group_data, v (j_invariant_formula_sigma_embedding_derivations T) ≤ X := by
      intro T hT
      obtain ⟨main_theorem_hypotheses_bounded_degree_family_properties, h1, h2, h3⟩ := h_cone_admissibility T hT
      have h := infinite_place_torsion_bound elliptic_torsion_conjecture.C.trivial_implication_torsion_valuation_bounds v lf_ne_zero h_invariant_field hn h2 h3
      rw [h1] at h
      exact h
    have hcard : ((nonzero_points_set l analytic_group_data).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast ncard_le_bound l analytic_group_data
    obtain ⟨h1, h2⟩ := sum_archimedean_bound v.val (fun k => InfinitePlace.map_natCast v k) (nonzero_points_set l analytic_group_data) h_nonzero_finite
      j_invariant_formula_sigma_embedding_derivations lF N X hcard hX h_le_bound hx
    have := archimedean_root_bound_from_relations v.val (fun k => InfinitePlace.map_natCast v k) hR N X hN1 hX h_le_bound h1 h2 i
    refine this.trans ?_
    rw [h_deriv_continuous_2, hc]
    have m_ge_three : 0 ≤ m ^ 3 := by positivity
    have field_extension_transfer : 0 ≤ (N : ℝ) ^ 7 := by positivity
    nlinarith
  have hG := elliptic_torsion_conjecture.G.height_bound_from_place_estimates_height_bounds_and_derivations_2 F (Fin 8) y lF 3 6 N c hn hc1 hfin hinf
  have hb1 := elliptic_torsion_conjecture.G.log_height_one_eq_degree_times F lF
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have moller_character_formula : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have log_smooth : Real.log c = Real.log ((10 : ℝ) ^ 6) + 7 * Real.log (N : ℝ) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL := log_million_bound
  have log_bound_3 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [hb1] at hG
  push_cast at hG
  rw [div_le_iff₀ moller_character_formula]
  have hm : d * Real.log c ≤ d * (7 * Real.log (N : ℝ) + 143 / 10) :=
    mul_le_mul_of_nonneg_left (by rw [log_smooth]; linarith) moller_character_formula.le
  nlinarith [hG, hm]

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

theorem nested_height_bound_division_points (h_torsion_coords : elliptic_torsion_conjecture.weierstrass_period_bounds.U.algebraic_torsion_coordinates) : elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_main_chain.height_bound_division_points :=
  elliptic_torsion_conjecture.weierstrass_period_bounds.torsion_descent_height_bounds.nested_height_bound_division_points h_torsion_coords

end elliptic_torsion_conjecture.weierstrass_period_bounds
