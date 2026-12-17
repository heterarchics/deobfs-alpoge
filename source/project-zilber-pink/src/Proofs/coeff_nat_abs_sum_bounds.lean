import Mathlib
import Proofs.derivation_extension_norms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.G

namespace elliptic_curve_lattice_period

open MvPolynomial

variable {σ τ : Type}

theorem nat_abs_sum_eq_finset_sum_coeff_nat_abs (f : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : f.support ⊆ S) : mv_polynomial_l1_norm_height_bounds_and_derivations f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold mv_polynomial_l1_norm_height_bounds_and_derivations
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  rfl

theorem valuation_add_le_polynomial_height_bounds_7 (f g : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_height_bounds_and_derivations (f + g) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f + mv_polynomial_l1_norm_height_bounds_and_derivations g := by
  classical
  rw [nat_abs_sum_eq_finset_sum_coeff_nat_abs (f + g) (f.support ∪ g.support) support_add,
    nat_abs_sum_eq_finset_sum_coeff_nat_abs f (f.support ∪ g.support) Finset.subset_union_left,
    nat_abs_sum_eq_finset_sum_coeff_nat_abs g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mv_polynomial_l1_norm_height_bounds_and_derivations (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mv_polynomial_l1_norm_height_bounds_and_derivations]
  | insert a s over_preserves_membership ih =>
    rw [Finset.sum_insert over_preserves_membership, Finset.sum_insert over_preserves_membership]
    exact (valuation_add_le_polynomial_height_bounds_7 _ _).trans (Nat.add_le_add_left ih _)

theorem nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum (m : σ →₀ ℕ) (c : ℤ) : mv_polynomial_l1_norm_height_bounds_and_derivations (monomial m c) = c.natAbs := by
  classical
  rw [nat_abs_sum_eq_finset_sum_coeff_nat_abs _ {m} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem valuation_mul_le_polynomial_height_bounds_7 (f g : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_height_bounds_and_derivations (f * g) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f * mv_polynomial_l1_norm_height_bounds_and_derivations g := by
  have e : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  refine (nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum _ _).trans ?_
  unfold mv_polynomial_l1_norm_height_bounds_and_derivations
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum, Int.natAbs_mul]

theorem nat_abs_sum_one_le : mv_polynomial_l1_norm_height_bounds_and_derivations (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [one_def, nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]
  rfl

theorem nat_abs_sum_C_polynomial_coefficient_nat_abs_sum (c : ℤ) : mv_polynomial_l1_norm_height_bounds_and_derivations (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]

theorem nat_abs_sum_pow_le_polynomial_coefficient_nat_abs_sum (f : MvPolynomial σ ℤ) (n : ℕ) : mv_polynomial_l1_norm_height_bounds_and_derivations (f ^ n) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f ^ n := by
  induction n with
  | zero => simpa using (nat_abs_sum_one_le (σ := σ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (valuation_mul_le_polynomial_height_bounds_7 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem nat_abs_sum_finset_prod_le_polynomial_coefficient_nat_abs_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mv_polynomial_l1_norm_height_bounds_and_derivations (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (nat_abs_sum_one_le (σ := σ))
  | insert a s over_preserves_membership ih =>
    rw [Finset.prod_insert over_preserves_membership, Finset.prod_insert over_preserves_membership]
    exact (valuation_mul_le_polynomial_height_bounds_7 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem fx_le_total_degree_of_finsupp (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem sub_total_degree_le_total_degree (m n : σ →₀ ℕ) :
    ((m - n : σ →₀ ℕ).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  show ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j ≤ ∑ j ∈ m.support, m j
  calc ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j
      ≤ ∑ j ∈ m.support, (m - n : σ →₀ ℕ) j :=
        Finset.sum_le_sum_of_subset Finsupp.support_tsub
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum fun j _ => by
          rw [Finsupp.tsub_apply]
          exact Nat.sub_le _ _

end elliptic_curve_lattice_period

open MvPolynomial elliptic_curve_lattice_period

theorem sum_bound_coeff_and_degree_height_bounds_and_derivations_3 : sum_bound_coeff_and_degree_height_bounds_and_derivations_2 := by
  intro σ ι s f
  exact ⟨nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum s f, totalDegree_finsetSum s f⟩

theorem product_bound_coeff_and_degree_height_bounds_and_derivations_3 : product_bound_coeff_and_degree_height_bounds_and_derivations_2 := by
  intro σ f g
  exact ⟨valuation_mul_le_polynomial_height_bounds_7 f g, totalDegree_mul f g⟩

theorem partial_derivative_bound_coeff_and_degree_height_bounds_and_derivations_3 : partial_derivative_bound_coeff_and_degree_height_bounds_and_derivations_2 := by
  intro σ i f
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine ⟨(nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum _ _).trans ?_, ?_⟩
  · rw [show mv_polynomial_l1_norm_height_bounds_and_derivations f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((fx_le_total_degree_of_finsupp m i).trans (le_totalDegree hm))
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans ((sub_total_degree_le_total_degree m (Finsupp.single i 1)).trans (le_totalDegree hm))

theorem bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 : bind1_bound_coeff_and_degree_height_bounds_and_derivations_2 := by
  intro σ τ f lam
  have e : bind₁ lam f = ∑ m ∈ f.support, C (f.coeff m) * ∏ i ∈ m.support, lam i ^ m i := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [bind₁_monomial]
  rw [e]
  refine ⟨fun M hM is_homogeneous_2 => (nat_abs_sum_finset_sum_le_polynomial_coefficient_nat_abs_sum _ _).trans ?_, fun total_coeff_degree => ?_⟩
  · rw [show mv_polynomial_l1_norm_height_bounds_and_derivations f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (valuation_mul_le_polynomial_height_bounds_7 _ _).trans ?_
    rw [nat_abs_sum_C_polynomial_coefficient_nat_abs_sum]
    refine Nat.mul_le_mul_left _ ?_
    calc mv_polynomial_l1_norm_height_bounds_and_derivations (∏ i ∈ m.support, lam i ^ m i)
        ≤ ∏ i ∈ m.support, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i ^ m i) := nat_abs_sum_finset_prod_le_polynomial_coefficient_nat_abs_sum _ _
      _ ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (nat_abs_sum_pow_le_polynomial_coefficient_nat_abs_sum _ _).trans (Nat.pow_le_pow_left (is_homogeneous_2 i) _))
      _ = M ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ f.totalDegree := Nat.pow_le_pow_right hM (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lam i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (total_coeff_degree i))
      _ ≤ f.totalDegree := le_totalDegree hm

end elliptic_torsion_conjecture.G
