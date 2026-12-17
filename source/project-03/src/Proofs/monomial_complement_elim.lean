module
public import Proofs.germ_properties
import Proofs.size_tower_growth_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_coefficient_sum_abs)

private def complement_none_exponent {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.update none (N - m none)

private def complement_monomial_map {σ : Type} (N : ℕ) (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial (complement_none_exponent N m) (P.coeff m)

private theorem complement_none_exponent_value {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    complement_none_exponent N m none = N - m none := by
  classical
  simp [complement_none_exponent, Finsupp.update_apply]

private theorem complement_none_injective {σ : Type} {N : ℕ} {m m' : Option σ →₀ ℕ}
    (hm : m none ≤ N) (hm' : m' none ≤ N) (h : complement_none_exponent N m = complement_none_exponent N m') :
    m = m' := by
  classical
  ext o
  cases o with
  | none =>
    have := congrArg (· none) h
    simp only [complement_none_exponent_value] at this
    omega
  | some i =>
    have := congrArg (· (some i)) h
    simpa [complement_none_exponent, Finsupp.update_apply] using this

private theorem complement_exponent_sum_bound {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    ((complement_none_exponent N m).sum fun _ e => e) ≤ N + m.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [complement_none_exponent_value]
  simp only [complement_none_exponent, Finsupp.some_update_none]
  omega

private theorem monomial_prod_elim_f_inverse {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0)
    (y : σ → K) (m : Option σ →₀ ℕ) (hm : m none ≤ N) :
    ((complement_none_exponent N m).prod fun o e => o.elim f⁻¹ y ^ e) * f ^ N =
      m.prod fun o e => o.elim f y ^ e := by
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [complement_none_exponent_value]
  simp only [complement_none_exponent, Finsupp.some_update_none, Option.elim]
  obtain ⟨k, rfl⟩ : ∃ k, N = m none + k := ⟨N - m none, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

private theorem aeval_elim_f_inverse_scaled {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0) (y : σ → K)
    (P : MvPolynomial (Option σ) ℤ) (hP : P.totalDegree ≤ N) :
    aeval (fun o : Option σ => o.elim f⁻¹ y) (complement_monomial_map N P) * f ^ N =
      aeval (fun o : Option σ => o.elim f y) P := by
  conv_rhs => rw [P.as_sum]
  rw [complement_monomial_map, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc,
    monomial_prod_elim_f_inverse f hf y m ((bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.support_exponent_le_total_degree_polynomial_l1_norm_height P hm none).trans hP)]

private theorem transformed_poly_coeff_preserved {σ : Type} {N : ℕ} (P : MvPolynomial (Option σ) ℤ)
    (hP : P.totalDegree ≤ N) {m : Option σ →₀ ℕ} (hm : m ∈ P.support) :
    (complement_monomial_map N P).coeff (complement_none_exponent N m) = P.coeff m := by
  classical
  have hN : ∀ m' ∈ P.support, m' none ≤ N := fun m' hm' =>
    (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.support_exponent_le_total_degree_polynomial_l1_norm_height P hm' none).trans hP
  rw [complement_monomial_map, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' hm' kernel_nonzero
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h fun h => kernel_nonzero (complement_none_injective (hN m' hm') (hN m hm) h)]
  · intro h; exact absurd hm h

private theorem transformed_poly_nonzero {σ : Type} {N : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : P.totalDegree ≤ N) (h0 : P ≠ 0) : complement_monomial_map N P ≠ 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  intro h
  have := transformed_poly_coeff_preserved P hP hm
  rw [h] at this
  exact mem_support_iff.mp hm (by simpa using this.symm)

private theorem two_size_le_size_succ (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h2 := floor_exp_lower_bound L
  have : size (L + 1) = size L * size L := by
    rw [size, size, pow_succ, pow_mul, sq]
  rw [this]
  exact Nat.mul_le_mul_right _ h2

private theorem height_bound_preserved_under_transform {σ : Type} {X L : ℕ} (hX : 1 ≤ X) {P : MvPolynomial (Option σ) ℤ}
    (hP : choice_admissibility X (size L) P) : choice_admissibility X (size (L + 1)) (complement_monomial_map (size L) P) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((complement_exponent_sum_bound _ m).trans ?_)
    have := (le_totalDegree hm).trans hP.1
    have := two_size_le_size_succ L
    omega
  · refine (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    simp only [bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]
    exact hP.2.trans (Nat.pow_le_pow_right hX (size_monotone_inductive_step_arithmetic (Nat.le_succ L)))

theorem germ_inverse_preserves_predicate : germ_inverse_closure := by
  intro F _ 𝒢 X L f hX hf complex_sign_to_zmod2
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  by_cases h0 : f = 0
  · subst h0
    rw [inv_zero]
    refine ⟨𝒢.z.A.zero_mem, MvPolynomial.X none, X_ne_zero _,
      property_monotone_in_b hX le_rfl (Nat.one_le_iff_ne_zero.mpr (size_positive_height_bound_roth_theorem _).ne') (bounded_poly_X hX none), ?_⟩
    simp
  · refine ⟨𝒢.isLocal f hA (complex_sign_to_zmod2 h0), complement_monomial_map (size L) P, transformed_poly_nonzero hPs.1 hP0,
      height_bound_preserved_under_transform hX hPs, ?_⟩
    have := aeval_elim_f_inverse_scaled f h0 𝒢.T P hPs.1
    rw [hPe] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h0)

end bounded_height_framework.V.height_bound_roth_theorem
