import Proofs.valuation_deriv_axioms

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

namespace frame_coefficient_approximation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

def linear_map_from_frame_division (hC : has_valuation_axioms) (X : Frame k F) (m : ℤ) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1) (i : ℤ) :
    F →ₗ[k] k where
  toFun := dual_coefficient_map X m z P i
  map_add' f g := by
    obtain ⟨h1, -⟩ := hC k F X P z hz
    simp only [dual_coefficient_map, add_div]
    exact h1 i _ _
  map_smul' c f := by
    obtain ⟨-, h2, -⟩ := hC k F X P z hz
    simp only [dual_coefficient_map, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact h2 i c _

theorem linear_map_evaluation_formula (hC : has_valuation_axioms) (X : Frame k F) (m : ℤ) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1)
    (i : ℤ) (q : F) : linear_map_from_frame_division hC X m hz i q = dual_coefficient_map X m z P i q := rfl

theorem frame_discriminant_nonzero (hC : has_valuation_axioms) (X : Frame k F) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1) : X.D z ≠ 0 := by
  intro h
  obtain ⟨h1, -, h_approx_cond_2, hcst, -, hd, -⟩ := hC k F X P z hz
  have e0 : P.basis_enum z 0 (0 : F) = 0 := by
    have := h1 0 0 0
    rw [add_zero] at this
    linear_combination -this
  have e2 : P.basis_enum z 1 z = 1 := by
    have h3 := h_approx_cond_2 1 1 1
    have h4 := hcst 0 1
    simp only [zpow_one, mul_one, sub_self, map_one] at h3 h4
    rw [h3, h4]
    simp
  have e1 := hd 0 z
  rw [h, div_zero, e0] at e1
  norm_num [e2] at e1

theorem coefficient_orthogonality (hC : has_valuation_axioms) (X : Frame k F) (m : ℤ) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1)
    (i j : ℤ) : dual_coefficient_map X m z P i (z ^ j * X.D z ^ m) = if i = j then 1 else 0 := by
  obtain ⟨-, -, h_approx_cond_2, hcst, -⟩ := hC k F X P z hz
  rw [dual_coefficient_map, mul_div_assoc, div_self (zpow_ne_zero m (frame_discriminant_nonzero hC X hz)), ← map_one (algebraMap k F), h_approx_cond_2, hcst]
  simp only [sub_eq_zero]

theorem coefficient_vanishing_below_degree (hC : has_valuation_axioms) (X : Frame k F) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1) (g : F)
    {l : ℤ} (hl : l < P.to_fin_conversion g) : P.basis_enum z l g = 0 :=
  ((hC k F X P z hz).2.2.2.2.1 _ g).1 (Or.inr le_rfl) l hl

theorem coefficient_vanishing_iff_truncation (hC : has_valuation_axioms) (X : Frame k F) (m : ℤ) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1) (i : ℤ)
    (q : F) : (∀ l < i, dual_coefficient_map X m z P l q = 0) ↔ P.upper_tail_sup (i - m * X.K P) q := by
  obtain ⟨-, -, -, -, independent_on_Z, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hK m i q]
  exact (independent_on_Z i _).symm

theorem bad_place_set_finite (hL : conjecture_bundle_reduced_basis_valuation) (hC : has_valuation_axioms) (X : Frame k F) (z : valuation_subring_data_reduced_basis_valuation k F → F)
    (hz : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (z P) = 1) (m : ℤ) (q : F) :
    {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 (q / X.D (z P) ^ m)}.Finite := by
  by_cases hq : q = 0
  · convert Set.finite_empty
    ext P
    simp [hq, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  refine ((hL.valuation_finite_support_3 k F q hq).union X.K.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  rw [← (hC k F X P (z P) (hz P)).2.2.2.2.2.2.2.2.1 m 0 q] at hP
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
    not_not] at hc
  exact hP (Or.inr (by rw [hc.1, hc.2]; simp))

theorem finite_support_of_approximation_function (hL : conjecture_bundle_reduced_basis_valuation) (hC : has_valuation_axioms) (X : Frame k F) (z : valuation_subring_data_reduced_basis_valuation k F → F)
    (hz : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (z P) = 1) (m : ℤ) (q : F) :
    (Function.support fun x : valuation_subring_data_reduced_basis_valuation k F × ℕ => dual_coefficient_map X m (z x.1) x.1 (neg_index_shift x.2) q).Finite := by
  have hB := bad_place_set_finite hL hC X z hz m q
  refine (hB.prod (Set.finite_Iio
    (∑ P ∈ hB.toFinset, (-(P.to_fin_conversion (q / X.D (z P) ^ m))).toNat))).subset fun x hx => ?_
  obtain ⟨P, j⟩ := x
  simp only [Function.mem_support, dual_coefficient_map] at hx
  have ht_result : ¬ P.upper_tail_sup 0 (q / X.D (z P) ^ m) := fun h =>
    hx ((((hC k F X P (z P) (hz P)).2.2.2.2.1 0 _).1 h) _ (by simp only [neg_index_shift]; omega))
  refine Set.mem_prod.2 ⟨ht_result, ?_⟩
  have h1 : (-(P.to_fin_conversion (q / X.D (z P) ^ m))).toNat ≤
      ∑ P ∈ hB.toFinset, (-(P.to_fin_conversion (q / X.D (z P) ^ m))).toNat :=
    Finset.single_le_sum (f := fun P => (-(P.to_fin_conversion (q / X.D (z P) ^ m))).toNat) (fun _ _ => Nat.zero_le _)
      (hB.mem_toFinset.2 ht_result)
  have h2 := Int.self_le_toNat (-(P.to_fin_conversion (q / X.D (z P) ^ m)))
  rw [Set.mem_Iio]
  by_contra hj
  exact hx (coefficient_vanishing_below_degree hC X (hz P) _ (by simp only [neg_index_shift]; omega))

theorem evaluation_of_approximation_on_linear_combination (hC : has_valuation_axioms) (X : Frame k F) (m : ℤ) {P : valuation_subring_data_reduced_basis_valuation k F} {z : F} (hz : P.to_fin_conversion z = 1)
    (J : Finset ℕ) (w : ℕ → k) (j : ℕ) (hw : j ∉ J → w j = 0) :
    dual_coefficient_map X m z P (neg_index_shift j) (∑ j' ∈ J, w j' • (z ^ neg_index_shift j' * X.D z ^ m)) = w j := by
  rw [← linear_map_evaluation_formula hC X m hz, map_sum]
  simp only [map_smul, linear_map_evaluation_formula, coefficient_orthogonality hC X m hz, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinj : ∀ j' : ℕ, neg_index_shift j = neg_index_shift j' ↔ j' = j := by
    intro j'
    simp only [neg_index_shift]
    constructor <;> intro h <;> omega
  simp only [hinj, Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · exact (hw hj).symm

theorem approx (hL : conjecture_bundle_reduced_basis_valuation) (hC : has_valuation_axioms) (X : Frame k F) (n : ℤ) (z : valuation_subring_data_reduced_basis_valuation k F → F)
    (hz : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion (z P) = 1) (Q : valuation_subring_data_reduced_basis_valuation k F) (v : valuation_subring_data_reduced_basis_valuation k F × ℕ →₀ k) :
    ∃ q, ∀ y : valuation_subring_data_reduced_basis_valuation k F × ℕ, y.1 ≠ Q → dual_coefficient_map X n (z y.1) y.1 (neg_index_shift y.2) q = v y := by
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := hL.approx_one_extra_reg k F ((v.support.image Prod.fst ∪ X.K.support).erase Q) Q
    (fun P => ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ neg_index_shift j * X.D (z P) ^ n))
    (fun P => -(n * X.K P)) (Finset.notMem_erase Q _)
  refine ⟨q, fun y hPQ => ?_⟩
  obtain ⟨P, j⟩ := y
  have hw : ∀ j', j' ∉ v.support.image Prod.snd → v (P, j') = 0 := fun j' hj => by
    by_contra frame_derivative_formula
    exact hj (Finset.mem_image.2 ⟨(P, j'), Finsupp.mem_support_iff.2 frame_derivative_formula, rfl⟩)
  by_cases hS : P ∈ (v.support.image Prod.fst ∪ X.K.support).erase Q
  · have h1 := (coefficient_vanishing_iff_truncation hC X n (hz P) 0
      (q - ∑ j ∈ v.support.image Prod.snd, v (P, j) • (z P ^ neg_index_shift j * X.D (z P) ^ n))).2
      (by simpa using integral_valued_implies_bounded_denominator P hS) (neg_index_shift j) (by simp only [neg_index_shift]; omega)
    rw [← linear_map_evaluation_formula hC X n (hz P), map_sub] at h1
    simp only [linear_map_evaluation_formula] at h1
    rw [evaluation_of_approximation_on_linear_combination hC X n (hz P) _ _ j (hw j), sub_eq_zero] at h1
    exact h1
  · have hS' := by simpa only [Finset.mem_erase, Finset.mem_union, not_and, not_or] using hS
    obtain ⟨hA, hKs⟩ := hS' hPQ
    have hK : X.K P = 0 := by simpa using hKs
    have frame_derivative_formula : v (P, j) = 0 := by
      by_contra frame_derivative_formula
      exact hA (Finset.mem_image.2 ⟨(P, j), Finsupp.mem_support_iff.2 frame_derivative_formula, rfl⟩)
    have h2 := (coefficient_vanishing_iff_truncation hC X n (hz P) 0 q).2 (by rw [hK]; simpa using norm_inv_two_rat_le_one P hS hPQ) (neg_index_shift j)
      (by simp only [neg_index_shift]; omega)
    rw [h2, frame_derivative_formula]
