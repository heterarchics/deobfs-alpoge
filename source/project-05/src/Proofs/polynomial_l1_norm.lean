module
public import Proofs.squarefree_counting_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

private def polynomial_l1_norm_local_density_root_counting (g : ℤ[X]) : ℤ := ∑ i ∈ g.support, |g.coeff i|

private lemma l1_norm_extend_support_local_density_root_counting (g : ℤ[X]) {s : Finset ℕ} (h : g.support ⊆ s) :
    polynomial_l1_norm_local_density_root_counting g = ∑ i ∈ s, |g.coeff i| := by
  unfold polynomial_l1_norm_local_density_root_counting
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

private lemma l1_norm_nonneg (g : ℤ[X]) : 0 ≤ polynomial_l1_norm_local_density_root_counting g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1_norm_monomial_local_density_root_counting (n : ℕ) (a : ℤ) : polynomial_l1_norm_local_density_root_counting (monomial n a) = |a| := by
  rw [l1_norm_extend_support_local_density_root_counting _ (support_monomial_subset n a), Finset.sum_singleton,
    coeff_monomial_same]

private lemma l1_norm_add_le (g h : ℤ[X]) :
    polynomial_l1_norm_local_density_root_counting (g + h) ≤ polynomial_l1_norm_local_density_root_counting g + polynomial_l1_norm_local_density_root_counting h := by
  classical
  rw [l1_norm_extend_support_local_density_root_counting _ (support_add (p := g) (q := h)),
    l1_norm_extend_support_local_density_root_counting g Finset.subset_union_left,
    l1_norm_extend_support_local_density_root_counting h Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

private lemma l1_norm_finset_sum_le {ι : Type*} (t : Finset ι) (F : ι → ℤ[X]) :
    polynomial_l1_norm_local_density_root_counting (∑ k ∈ t, F k) ≤ ∑ k ∈ t, polynomial_l1_norm_local_density_root_counting (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polynomial_l1_norm_local_density_root_counting]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_norm_add_le _ _).trans (by linarith)

private lemma l1_norm_mul_le (g h : ℤ[X]) :
    polynomial_l1_norm_local_density_root_counting (g * h) ≤ polynomial_l1_norm_local_density_root_counting g * polynomial_l1_norm_local_density_root_counting h := by
  rw [mul_eq_sum_sum]
  refine (l1_norm_finset_sum_le _ _).trans ?_
  rw [polynomial_l1_norm_local_density_root_counting, polynomial_l1_norm_local_density_root_counting, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.sum_def]
  refine (l1_norm_finset_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [l1_norm_monomial_local_density_root_counting, abs_mul]

private lemma l1_norm_pow_le (g : ℤ[X]) (n : ℕ) :
    polynomial_l1_norm_local_density_root_counting (g ^ n) ≤ polynomial_l1_norm_local_density_root_counting g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, ← monomial_zero_left, l1_norm_monomial_local_density_root_counting, abs_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (l1_norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (l1_norm_nonneg g))

private lemma l1_norm_finprod_le (J : ℕ) (F : ℕ → ℤ[X]) :
    polynomial_l1_norm_local_density_root_counting (∏ i ∈ range J, F i) ≤ ∏ i ∈ range J, polynomial_l1_norm_local_density_root_counting (F i) := by
  induction J with
  | zero => rw [prod_range_zero, prod_range_zero, ← C_1, ← monomial_zero_left,
      l1_norm_monomial_local_density_root_counting, abs_one]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (l1_norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (l1_norm_nonneg _))

private lemma l1_norm_comp_shift_bound (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {c : ℤ} (hc : 0 ≤ c) :
    polynomial_l1_norm_local_density_root_counting (f.comp (X + C c)) ≤ (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by
  have hXC : polynomial_l1_norm_local_density_root_counting (X + C c) ≤ 1 + c := by
    refine (l1_norm_add_le _ _).trans (le_of_eq ?_)
    rw [← monomial_one_one_eq_X, ← monomial_zero_left, l1_norm_monomial_local_density_root_counting,
      l1_norm_monomial_local_density_root_counting, abs_one, abs_of_nonneg hc]
  have h1 : (1 : ℤ) ≤ 1 + c := by linarith
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine (l1_norm_finset_sum_le _ _).trans ?_
  calc ∑ j ∈ f.support, polynomial_l1_norm_local_density_root_counting (C (f.coeff j) * (X + C c) ^ j)
      ≤ ∑ j ∈ f.support, (H : ℤ) * (1 + c) ^ f.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine (l1_norm_mul_le _ _).trans ?_
        rw [← monomial_zero_left, l1_norm_monomial_local_density_root_counting]
        refine mul_le_mul (hf j) ?_ (l1_norm_nonneg _) (Nat.cast_nonneg _)
        exact ((l1_norm_pow_le _ _).trans
          (pow_le_pow_left₀ (l1_norm_nonneg _) hXC j)).trans
          (pow_le_pow_right₀ h1 (le_natDegree_of_mem_supp j hj))
    _ = (f.support.card : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (f.natDegree + 1 : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        have := Finset.card_le_card (supp_subset_range_natDegree_succ (p := f))
        rw [card_range] at this
        exact_mod_cast this
    _ = (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by ring

private lemma comp_linear_preserves_degree (f : ℤ[X]) (hf : f ≠ 0) (c : ℤ) :
    f.comp (X + C c) ≠ 0 ∧ (f.comp (X + C c)).natDegree = f.natDegree := by
  refine ⟨fun h => ?_, by rw [natDegree_comp, natDegree_X_add_C, mul_one]⟩
  have hlc := leadingCoeff_comp (p := f) (q := X + C c) (by rw [natDegree_X_add_C]; omega)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hlc
  exact leadingCoeff_ne_zero.mpr hf hlc.symm

theorem auxiliary_polynomial_degree_coefficient_bound_main : auxiliary_polynomial_degree_and_coefficient_bound := by
  intro f H J l hf hH
  have total_coeff_degree : (shifted_composition_product f J l).natDegree = J * f.natDegree := by
    unfold shifted_composition_product
    rw [natDegree_prod _ _ fun i _ => (comp_linear_preserves_degree f hf _).1]
    simp_rw [(comp_linear_preserves_degree f hf _).2]
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨total_coeff_degree, ?_⟩
  have hsum : ∑ i ∈ range (J * f.natDegree + 1), |((shifted_composition_product f J l).coeff i : ℝ)| =
      ((polynomial_l1_norm_local_density_root_counting (shifted_composition_product f J l) : ℤ) : ℝ) := by
    rw [l1_norm_extend_support_local_density_root_counting _ (total_coeff_degree ▸ supp_subset_range_natDegree_succ), Int.cast_sum]
    simp_rw [Int.cast_abs]
  rw [hsum]
  have hbound :
      polynomial_l1_norm_local_density_root_counting (shifted_composition_product f J l) ≤ (bound_d_H_J_l f.natDegree H J l : ℤ) := by
    unfold shifted_composition_product bound_d_H_J_l
    refine (l1_norm_finprod_le _ _).trans ?_
    calc ∏ i ∈ range J, polynomial_l1_norm_local_density_root_counting (f.comp (X + C ((i * l : ℕ) : ℤ)))
        ≤ ∏ _i ∈ range J,
            ((f.natDegree + 1) * H * ((J * l : ℕ) + 1) ^ f.natDegree : ℤ) := by
          refine Finset.prod_le_prod₀ (fun i _ => l1_norm_nonneg _) fun i hi => ?_
          refine (l1_norm_comp_shift_bound f H hH (Nat.cast_nonneg _)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_comm (1 : ℤ)]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : i * l ≤ J * l := Nat.mul_le_mul_right _ (mem_range.mp hi).le
          have : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by exact_mod_cast this
          linarith
      _ = _ := by rw [prod_const, card_range]; push_cast; ring
  exact_mod_cast hbound

end valuation_height_bounds_4.residue_field_derivations
