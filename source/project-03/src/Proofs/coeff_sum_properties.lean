module
public import Proofs.solution_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures.equal_sums_powers_main.decomposition_data_divisor_weight_renamings

open MvPolynomial bounded_height_framework.height_bound_conjectures bounded_height_framework.V.algebraic_independence_bounding

namespace card_bound_property

theorem sum_natAbs_coeff_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

theorem mv_poly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [sum_natAbs_coeff_support_subset (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    sum_natAbs_coeff_support_subset P (Finset.subset_union_left (s₂ := Q.support)),
    sum_natAbs_coeff_support_subset Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

theorem sum_natAbs_coeff_neg {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem sum_natAbs_coeff_X {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent s P) (hsg : s ≤ g) :
    main_estimates_and_descent g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩

theorem rename_preserves_bound_admissible_structure_main_existence {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

theorem injective_coefficient_sum_properties {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (embed_var_index n T) := by
  intro b c h
  unfold embed_var_index at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all

theorem total_degree_at_most_one {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (var_polynomial n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [var_polynomial]
  | succ j => simp [var_polynomial, totalDegree_X]

theorem sum_abs_coeffs_at_most_one {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (var_polynomial n T a).support, ((var_polynomial n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [var_polynomial]
  | succ j => simp only [var_polynomial, Fin.cases_succ]; rw [sum_natAbs_coeff_X]

theorem polynomial_irreducibility_mod_g {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    main_estimates_and_descent g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + var_polynomial n T p.2 : MvPolynomial (affine_cover_data_vanishing_ideal_cone_geometry k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (total_degree_at_most_one n T p.2).trans (by omega)
  · have house_pow_le_pow_house : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (mv_poly_coeff_sum_triangle _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (mv_poly_coeff_sum_triangle _ _) _) ?_
    rw [sum_natAbs_coeff_neg, sum_natAbs_coeff_X, sum_natAbs_coeff_X]
    have := sum_abs_coeffs_at_most_one n T p.2
    omega

theorem variable_count_bound_coefficient_sum_properties (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (affine_cover_data_vanishing_ideal_cone_geometry k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [affine_cover_data_vanishing_ideal_cone_geometry, variable_type_sum, extended_variable_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end card_bound_property

open card_bound_property in
theorem tuple_component_sum : card_bound_property := by
  intro k n s g T E hE hsg hg
  refine ⟨variable_count_bound_coefficient_sum_properties k n T, fun i => ?_⟩
  rcases i with b | p
  · exact rename_preserves_bound_admissible_structure_main_existence (injective_coefficient_sum_properties n T) (poly_degree_monotone_algebraic_independence_bounding (hE b.1) hsg)
  · exact polynomial_irreducibility_mod_g T p hg

end bounded_height_framework.height_bound_conjectures.equal_sums_powers_main.decomposition_data_divisor_weight_renamings
