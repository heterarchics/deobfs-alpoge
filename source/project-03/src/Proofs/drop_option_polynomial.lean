module
public import Proofs.poly_variable_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace option_variable_elimination

variable {κ : Type}

def adjoin_subalgebra (H : MvPolynomial (Option κ) ℤ) : MvPolynomial κ ℤ :=
  ∑ m ∈ H.support, monomial (Finsupp.some m) (H.coeff m)

theorem aeval_drop_option_variable {A : Type} [CommRing A] (z : κ → A) (H : MvPolynomial (Option κ) ℤ) :
    aeval (fun o => o.elim 1 z) H = aeval z (adjoin_subalgebra H) := by
  conv_lhs => rw [H.as_sum]
  simp only [adjoin_subalgebra, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Finsupp.prod_option_index]
  · simp
  · intro o; simp
  · intro o a b; exact pow_add _ _ _

theorem degree_splits_option [Fintype κ] (m : Option κ →₀ ℕ) :
    Finsupp.degree m = m none + Finsupp.degree (Finsupp.some m) := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp [Finsupp.some_apply]

theorem degree_determines_option_exponent [Fintype κ] (k : ℕ) {m₁ m₂ : Option κ →₀ ℕ} (h₁ : Finsupp.degree m₁ = k)
    (h₂ : Finsupp.degree m₂ = k) (h : Finsupp.some m₁ = Finsupp.some m₂) : m₁ = m₂ := by
  have e₁ := degree_splits_option m₁
  have e₂ := degree_splits_option m₂
  rw [h] at e₁
  have hn : m₁ none = m₂ none := by omega
  ext o
  cases o with
  | none => exact hn
  | some i => simpa [Finsupp.some_apply] using DFunLike.congr_fun h i

theorem homogeneous_support_degree_option_variable_elimination {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m : Option κ →₀ ℕ} (hm : m ∈ H.support) : Finsupp.degree m = k := by
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hm)

theorem coeff_preserved_under_drop [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {m₀ : Option κ →₀ ℕ} (hm₀ : m₀ ∈ H.support) : (adjoin_subalgebra H).coeff (Finsupp.some m₀) = H.coeff m₀ := by
  classical
  rw [adjoin_subalgebra, coeff_sum, Finset.sum_eq_single m₀]
  · simp [coeff_monomial]
  · intro m hm kernel_nonzero
    rw [coeff_monomial, if_neg]
    intro h
    exact kernel_nonzero (degree_determines_option_exponent k (homogeneous_support_degree_option_variable_elimination hH hm) (homogeneous_support_degree_option_variable_elimination hH hm₀) h)
  · intro h
    exact absurd hm₀ h

theorem drop_support_subset [DecidableEq κ] (H : MvPolynomial (Option κ) ℤ) :
    (adjoin_subalgebra H).support ⊆ H.support.image Finsupp.some := by
  intro m' hm'
  obtain ⟨m, hm, hm'⟩ := Finset.mem_biUnion.mp (support_sum hm')
  have h := support_monomial_subset hm'
  rw [Finset.mem_singleton] at h
  exact Finset.mem_image.mpr ⟨m, hm, h.symm⟩

theorem drop_total_degree_leq [Fintype κ] (H : MvPolynomial (Option κ) ℤ) :
    (adjoin_subalgebra H).totalDegree ≤ H.totalDegree := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (drop_support_subset H hm')
  calc ((Finsupp.some m).sum fun _ e => e) = Finsupp.degree (Finsupp.some m) := rfl
    _ ≤ Finsupp.degree m := by rw [degree_splits_option m]; omega
    _ ≤ H.totalDegree := le_totalDegree hm

theorem multivariate_polynomial_support_card_bound [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {n : ℕ} (hd : H.totalDegree ≤ n) :
    H.support.card ≤ (n + 1) ^ (Fintype.card κ + 1) := by
  classical
  have key : ∀ m ∈ H.support, ∀ o, m o < n + 1 := fun m hm o =>
    Nat.lt_succ_of_le ((Finsupp.le_degree o m).trans ((le_totalDegree hm).trans hd))
  calc H.support.card ≤ (Fintype.piFinset fun _ : Option κ => Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) ?_ ?_
        · intro m hm
          exact Fintype.mem_piFinset.mpr fun o => Finset.mem_range.mpr (key m hm o)
        · intro m₁ _ m₂ _ h
          exact DFunLike.coe_injective h
    _ = (n + 1) ^ (Fintype.card κ + 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
          Fintype.card_option]

theorem coeff_sum_bound_homogeneous [Fintype κ] {H : MvPolynomial (Option κ) ℤ} {k n : ℕ} (hH : H.IsHomogeneous k)
    (hc : ∀ m, (H.coeff m).natAbs ≤ n) :
    ∑ m ∈ (adjoin_subalgebra H).support, ((adjoin_subalgebra H).coeff m).natAbs ≤ H.support.card * n := by
  classical
  calc ∑ m ∈ (adjoin_subalgebra H).support, ((adjoin_subalgebra H).coeff m).natAbs
      ≤ ∑ m ∈ H.support.image Finsupp.some, ((adjoin_subalgebra H).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset (drop_support_subset H)
    _ = ∑ m ∈ H.support, ((adjoin_subalgebra H).coeff (Finsupp.some m)).natAbs :=
        Finset.sum_image fun m₁ h₁ m₂ h₂ h => degree_determines_option_exponent k (homogeneous_support_degree_option_variable_elimination hH h₁) (homogeneous_support_degree_option_variable_elimination hH h₂) h
    _ = ∑ m ∈ H.support, (H.coeff m).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [coeff_preserved_under_drop hH hm]
    _ ≤ ∑ _m ∈ H.support, n := Finset.sum_le_sum fun m _ => hc m
    _ = H.support.card * n := by rw [Finset.sum_const, smul_eq_mul]

end option_variable_elimination

open option_variable_elimination in
public theorem option_variable_elimination_result : option_variable_elimination := by
  unfold bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift.option_variable_elimination
  intro κ _ n k H h_alg_indep_apply hH hd hc
  classical
  have house_pow_le_pow_house : (n + 1) ^ (Fintype.card κ + 1) * (n + 1) = (n + 1) ^ (Fintype.card κ + 2) := by
    rw [← pow_succ]
  have hn : n ≤ (n + 1) ^ (Fintype.card κ + 2) :=
    calc n ≤ (n + 1) ^ 1 := by rw [pow_one]; omega
      _ ≤ (n + 1) ^ (Fintype.card κ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨adjoin_subalgebra H, ?_, ?_, fun A _ z => aeval_drop_option_variable z H⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h_alg_indep_apply
    intro h0
    have h := coeff_preserved_under_drop hH (mem_support_iff.mpr hm)
    exact hm (by simpa [h0] using h.symm)
  · refine And.intro ((drop_total_degree_leq H).trans (hd.trans hn)) ?_
    calc ∑ m ∈ (adjoin_subalgebra H).support, ((adjoin_subalgebra H).coeff m).natAbs ≤ H.support.card * n := coeff_sum_bound_homogeneous hH hc
      _ ≤ (n + 1) ^ (Fintype.card κ + 1) * (n + 1) := Nat.mul_le_mul (multivariate_polynomial_support_card_bound hd) (by omega)
      _ = (n + 1) ^ (Fintype.card κ + 2) := house_pow_le_pow_house
      _ ≤ 2 ^ (n + 1) ^ (Fintype.card κ + 2) := (Nat.lt_two_pow_self (n := _)).le

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift
