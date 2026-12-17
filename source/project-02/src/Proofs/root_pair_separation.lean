import Proofs.radical_mahler_measure
import Proofs.pairwise_root_product_bound
import Proofs.shifted_polynomial_homogenization
import Proofs.galois_roots_discriminant_height
import Proofs.vandermonde_divisibility
import Proofs.root_separation_bound
import Proofs.nonarchimedean_absval_divisibility
import Proofs.main_result_2
import Proofs.polynomial_root_approximation
import Proofs.roots_degree_combined
import Proofs.discriminant_height_conj
import Proofs.homogenization_discriminant
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.split_poly_discriminant
import Proofs.finite_place_valuation_lemma
import Proofs.place_multiplicity_product_formula
import Proofs.different_ideal_norm_bound
import Proofs.valuation_integral_element_2
import Proofs.unramified_valuation_criterion
import Proofs.dixon_vojta_bound
import Proofs.bivariate_poly_bounds
import Proofs.discriminant_ramified_bound
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding
open adelic_structure

namespace product_norm_pairwise_bounds

open Finset

lemma all_bounds_with_ackermann_constants_proof (d : ℕ) (hd : 2 ≤ d) (α : Fin d → ℂ) (x y : ℂ)
    (hl : ∀ i, x - α i * y ≠ 0) :
    ∃ a b, max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤
      (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
        (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖ := by
  classical
  have h_last_bound : ∀ i, 0 < ‖x - α i * y‖ := fun i => norm_pos_iff.2 (hl i)
  have hM1 : ∀ i, 1 ≤ max 1 ‖α i‖ := fun i => le_max_left _ _
  have omega1_relation : ∀ i, 0 < max 1 ‖α i‖ := fun i => lt_of_lt_of_le one_pos (hM1 i)
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ
    (fun i => ‖x - α i * y‖ / max 1 ‖α i‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) a
  have hH : 0 < max ‖x‖ ‖y‖ := by
    by_contra h
    push Not at h
    have hx : x = 0 := norm_le_zero_iff.1 ((le_max_left _ _).trans h)
    have hy : y = 0 := norm_le_zero_iff.1 ((le_max_right _ _).trans h)
    exact hl a (by simp [hx, hy])
  set H := max ‖x‖ ‖y‖ with h_height_def
  set M : Fin d → ℝ := fun i => max 1 ‖α i‖ with matrix_def_proof
  set l : Fin d → ℝ := fun i => ‖x - α i * y‖ with h_l_eq
  have of_target : ∀ j, ‖α a - α j‖ ≤ 2 * (M a / H * l j) := by
    intro j
    have hp := bounded_height_framework.height_bound_conjectures_2.adelic_structure.norm_product_inequalities.prod_mk_2 x y (α a) (α j)
    have hm : l a * M j ≤ l j * M a := by
      have := ha j (Finset.mem_univ _)
      rwa [div_le_div_iff₀ (omega1_relation a) (omega1_relation j)] at this
    rw [show 2 * (M a / H * l j) = 2 * M a * l j / H by ring, le_div_iff₀ hH]
    simp only [matrix_def_proof, h_l_eq, h_height_def] at hm ⊢
    nlinarith
  let ψ : Fin d → Fin d → ℝ := fun i j =>
    if i = a then (if j = b then ‖α a - α b‖ else M a / H)
    else if j = a then (if i = b then 1 else l i) else M i
  have hF : ∀ i j, i ≠ j → ‖α i - α j‖ ≤ 2 * (ψ i j * ψ j i) := by
    intro i j hij
    by_cases hi : i = a
    · subst hi
      have hj : j ≠ i := Ne.symm hij
      by_cases h_j_eq_comp : j = b
      · subst h_j_eq_comp
        simp only [ψ, ↓reduceIte, if_neg hj, mul_one]
        linarith [norm_nonneg (α i - α j)]
      · simp only [ψ, ↓reduceIte, if_neg h_j_eq_comp, if_neg hj]
        exact of_target j
    · by_cases hj : j = a
      · subst hj
        by_cases hib : i = b
        · subst hib
          simp only [ψ, ↓reduceIte, if_neg hi, one_mul]
          rw [norm_sub_rev]
          linarith [norm_nonneg (α j - α i)]
        · simp only [ψ, ↓reduceIte, if_neg hi, if_neg hib]
          rw [norm_sub_rev, mul_comm (l i)]
          exact of_target i
      · simp only [ψ, if_neg hi, if_neg hj]
        have h1 := norm_sub_le (α i) (α j)
        have h2 : ‖α i‖ ≤ M i := le_max_right _ _
        have h3 : ‖α j‖ ≤ M j := le_max_right _ _
        have h4 : 1 ≤ M i := hM1 i
        have h5 : 1 ≤ M j := hM1 j
        nlinarith
  have hP := bounded_height_framework.height_bound_conjectures_2.adelic_structure.norm_product_inequalities.product_bound_by_psi (fun i j => ‖α i - α j‖) ψ
    (fun _ _ => norm_nonneg _) hF
  set C := ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) with h_c_def_3
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by norm_num
  have product_psi_eq : ∏ j ∈ {a}ᶜ, ψ a j = ‖α a - α b‖ * (M a / H) ^ (d - 2) := by
    rw [bounded_height_framework.height_bound_conjectures_2.adelic_structure.norm_product_inequalities.product_of_constant_function (ψ a) a b hb (M a / H)
      fun j _ h_j_eq_comp => by simp [ψ, h_j_eq_comp]]
    simp [ψ]
  have distinct_from_a : ∀ i, i ≠ a →
      ∏ j ∈ {i}ᶜ, ψ i j = (if i = b then 1 else l i) * M i ^ (d - 2) := by
    intro i hi
    rw [bounded_height_framework.height_bound_conjectures_2.adelic_structure.norm_product_inequalities.product_of_constant_function (ψ i) i a (Ne.symm hi) (M i)
      fun j hji h_val_lt_one_3 => by simp [ψ, hi, h_val_lt_one_3]]
    simp [ψ, hi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∏ j ∈ {i}ᶜ, ψ i j) (Finset.mem_univ a),
    product_psi_eq, Finset.prod_congr rfl (fun i hi => distinct_from_a i (Finset.ne_of_mem_erase hi)),
    Finset.prod_mul_distrib] at hP
  have main_result_assembled_ultrametric_germ_davenport : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩
  have hQ' : ∏ i ∈ (Finset.univ.erase a).erase b, (if i = b then (1 : ℝ) else l i) =
      ∏ i ∈ (Finset.univ.erase a).erase b, l i :=
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
  rw [← Finset.mul_prod_erase _ (fun i => if i = b then (1 : ℝ) else l i) main_result_assembled_ultrametric_germ_davenport, if_pos rfl,
    one_mul, hQ'] at hP
  refine ⟨a, b, ?_⟩
  set Q := ∏ i ∈ (Finset.univ.erase a).erase b, l i with hQ
  set R := ∏ i ∈ Finset.univ.erase a, M i ^ (d - 2) with hR
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : Finset.univ.prod M ^ (d - 2) = M a ^ (d - 2) * R := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have eL : Finset.univ.prod l = l a * (l b * Q) := by
    rw [← Finset.mul_prod_erase Finset.univ l (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ l main_result_assembled_ultrametric_germ_davenport]
  rw [norm_div, norm_mul, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, eL, show ‖x - α a * y‖ = l a from rfl,
    show ‖x - α b * y‖ = l b from rfl]
  have hla : 0 < l a := h_last_bound a
  have hlb : 0 < l b := h_last_bound b
  have key : H ^ (d - 2) * (C * (‖α a - α b‖ * (M a / H) ^ (d - 2) * (Q * R))) =
      C * (M a ^ (d - 2) * R) * (l a * (l b * Q)) * (‖α a - α b‖ / (l a * l b)) := by
    have term_sckmqo : H ^ (d - 2) ≠ 0 := pow_ne_zero _ hH.ne'
    rw [div_pow]
    field_simp
  calc H ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖
      ≤ H ^ (d - 2) * (C * (‖α a - α b‖ * (M a / H) ^ (d - 2) * (Q * R))) :=
        mul_le_mul_of_nonneg_left hP (pow_nonneg hH.le _)
    _ = _ := key

lemma sum_log_terms_bounded (d : ℕ) : (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ≤ box_set d := by
  have h1 : ∀ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) ≤ 2 ^ d := by
    intro i
    rw [Finset.prod_const]
    refine pow_le_pow_right₀ (by norm_num) ?_
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  calc (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ))
      ≤ ∏ _i : Fin d, (2 : ℝ) ^ d :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by norm_num)
          fun i _ => h1 i
    _ = 2 ^ (d * d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ 2 ^ ((d + 2) ^ 3) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        nlinarith [Nat.zero_le d]
    _ = box_set d := rfl

end product_norm_pairwise_bounds

theorem product_norm_pairwise_bounds : root_pair_separation_inequality := by
  intro d hd α x y hl
  obtain ⟨a, b, h⟩ := product_norm_pairwise_bounds.all_bounds_with_ackermann_constants_proof d hd α x y hl
  refine ⟨a, b, h.trans ?_⟩
  have hP : 0 ≤ (∏ i, max 1 ‖α i‖) ^ (d - 2) :=
    pow_nonneg (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)) _
  have hL : 0 ≤ ∏ i, ‖x - α i * y‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hN := norm_nonneg ((α a - α b) / ((x - α a * y) * (x - α b * y)))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (product_norm_pairwise_bounds.sum_log_terms_bounded d) hP) hL) hN

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
