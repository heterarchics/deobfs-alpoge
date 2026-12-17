import Proofs.empty_module_15
import Proofs.valuation_height_axioms
import Proofs.polynomial_coefficient_height
import Proofs.algebraic_height_properties
import Proofs.transcendence_basis_cardinality
import Proofs.polynomial_height_bounds_3
set_option autoImplicit false
noncomputable section
namespace bounded_ackermann_dependence_framework.polynomial_coefficient_height_bounds
open Polynomial NumberField Height Module IntermediateField
open algebraic_height_dependence (algebraic_closure_Q_ideal_saturation_main_theorems ht_power_le_one)
open hilbert_function_degree_bounds (T Le T_inequality_via_sum_indices T_lower_bound_via_x T_monotone_in_both_args)
variable {g : ℕ} {a : algebraic_closure_Q_ideal_saturation_main_theorems}
theorem algebraic_degree_iff_poly_bound : dimension_parameters g a ↔ ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ parameter_q_positive p ≤ 2 ^ g ∧ aeval a p = 0 :=
  ⟨fun ⟨H, u, b, c⟩ => by
    obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    exact ⟨p, fun z => u (by rw [z, map_zero]), mv_totalDegree_eq_natDegree.1 b.1, mv_support_abs_sum_eq_sum_abs_coeffs.symm.trans_le b.2, (mv_aeval_eq_aeval _).symm.trans c⟩,
  fun ⟨p, u, b, c, d⟩ => ⟨to_mv_poly_unit p, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 u, ⟨mv_totalDegree_eq_natDegree.2 b, mv_support_abs_sum_eq_sum_abs_coeffs.trans_le c⟩, (mv_aeval_eq_aeval _).trans d⟩⟩
theorem algebraic_degree_monotone_polynomial_coefficient_height_bounds (h : size_bound_class g a) : dimension_parameters (g + 2) a := let ⟨p, u, b, c, d⟩ := h; algebraic_degree_iff_poly_bound.2 ⟨p, u, by omega, sum_abs_coeffs_bound b c, d⟩
theorem encard_cover_bound (g : ℕ) : ∃ s : Finset algebraic_closure_Q_ideal_saturation_main_theorems, {a | dimension_parameters g a} = ↑s ∧ s.card ≤ T 10 g := by
  classical
  have c := hilbert_function_degree_bounds.B.eigenvalue_lattice_bounds.card_bound_trivial Unit g
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_unique] at c
  have t : T 8 (g + 1) ≤ T 9 g := (hilbert_function_degree_bounds.mono_right_2 8 ((Nat.add_right_comm _ _ _).trans_le (hilbert_function_degree_bounds.add_le_aux_function 1 _))).trans_eq (hilbert_function_degree_bounds.tower_pow_compose 8 1 _)
  refine ⟨(f.toFinset.biUnion fun H => ((MvPolynomial.uniqueAlgEquiv ℤ Unit H).aroots algebraic_closure_Q_ideal_saturation_main_theorems).toFinset).filter (dimension_parameters g),
    Set.ext fun a => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, h⟩), fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (T_inequality_via_sum_indices 1 9 ((Le.le_of_le_R (c.trans t)).mul (Le.le_of_le_R (T_lower_bound_via_x 9 le_rfl)))))⟩
  · obtain ⟨p, u, b, c, d⟩ := algebraic_degree_iff_poly_bound.1 h
    refine Finset.mem_biUnion.2 ⟨to_mv_poly_unit p, f.mem_toFinset.2 ⟨mv_totalDegree_eq_natDegree.2 b, mv_support_abs_sum_eq_sum_abs_coeffs.trans_le c⟩, ?_⟩
    rw [AlgEquiv.apply_symm_apply, Multiset.mem_toFinset, mem_aroots]
    exact ⟨u, d⟩
  · obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    rw [AlgEquiv.apply_symm_apply]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (mv_totalDegree_eq_natDegree.1 (f.mem_toFinset.1 m).1)))
theorem pair_shift {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _)))
theorem lift_2 {K : Type} [Field K] [NumberField K] {x : K} (r : finrank ℚ K ≤ T 12 g) (h : logHeight₁ x ≤ g * finrank ℚ K) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ T 19 g ∧ (∀ i, (p.coeff i).natAbs ≤ T 19 g) ∧ aeval x p = 0 := by
  have b : mulHeight₁ x ≤ (3 ^ (g * finrank ℚ K) : ℕ) := by
    rw [← Real.exp_log (mulHeight₁_pos x)]
    refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Nat.cast_mul, ← Real.exp_one_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have scaled_square_minus_linear_minus_one : Le 3 (T 12 g) (3 ^ (g * finrank ℚ K)) := Le.pow Le.le_of_le_default ((Le.le_of_le_R (T_lower_bound_via_x 12 le_rfl)).mul (Le.le_of_le_R r))
  have H1 : 1 ≤ 3 ^ (g * finrank ℚ K) := Nat.one_le_pow _ _ three_pos
  generalize 3 ^ (g * finrank ℚ K) = H at b scaled_square_minus_linear_minus_one H1
  obtain ⟨n, n0, l, i⟩ := exists_nat_le_mulHeight₁ x
  obtain ⟨d, c⟩ := fast_growing_bounds_algebraic.K.bounded_integral_element_bounds.minpoly_coeff_total_degree_bound i (Nat.mul_le_mul H1 H1) fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul (l.trans b) ((pair_shift x φ).trans b) (norm_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(minpoly ℤ ((n : K) * x)).comp (C (n : ℤ) * X), fun z => ?_, (natDegree_le_iff_coeff_eq_zero.2 fun j u => ?_).trans (d.trans (T_monotone_in_both_args r)),
    fun j => ?_, by simp [aeval_comp]⟩
  · have := comp_C_mul_X_coeff (p := minpoly ℤ ((n : K) * x)) (r := n) (n := (minpoly ℤ ((n : K) * x)).natDegree)
    rw [z, coeff_zero, (minpoly.monic i).coeff_natDegree, one_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 n0) this.symm
  · rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt u, zero_mul]
  rw [comp_C_mul_X_coeff]
  rcases lt_or_ge (minpoly ℤ ((n : K) * x)).natDegree j with u | u
  · simp [coeff_eq_zero_of_natDegree_lt u]
  have c' := c j
  rw [← Int.natCast_natAbs, Nat.cast_le] at c'
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul c' (Nat.pow_le_pow_left (Nat.cast_le.1 (l.trans b)) j)).trans ((mul_assoc _ _ _).trans_le (T_inequality_via_sum_indices 7 12 ?_))
  exact ((scaled_square_minus_linear_minus_one.mul scaled_square_minus_linear_minus_one).pow (Le.le_of_le_R r)).mul (((Le.le_of_le_R r).pow (Le.le_of_le_R r)).mul (scaled_square_minus_linear_minus_one.pow (Le.le_of_le_R ((u.trans d).trans r))))
end bounded_ackermann_dependence_framework.polynomial_coefficient_height_bounds
namespace bounded_ackermann_dependence_framework
open polynomial_coefficient_height_bounds Polynomial Module IntermediateField
open algebraic_height_dependence (algebraic_closure_Q_ideal_saturation_main_theorems ht_power_le_one)
open hilbert_function_degree_bounds (T Le T_inequality_via_sum_indices T_lower_bound_via_x T_monotone_in_both_args)
theorem le_of_le_default : ackermann_growth_bounds_3 := fun g => by
  obtain ⟨s, e, c⟩ := encard_cover_bound g
  choose! P p0 p1 p2 two_pow_le_ack_three using fun a (h : dimension_parameters g a) => algebraic_degree_iff_poly_bound.1 h
  have q : ∀ z ∈ s, ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval z q = 0 := fun z m => ⟨(P z).map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 (p0 z (e.ge m)), natDegree_map_le.trans (p1 z (e.ge m)),
    (aeval_map_algebraMap ℚ z _).trans (two_pow_le_ack_three z (e.ge m))⟩
  have fd : FiniteDimensional ℚ (galois_stability_and_eigenvalue_rigidity g) := by
    rw [galois_stability_and_eigenvalue_rigidity, e]
    exact finiteDimensional_adjoin fun z m => let ⟨q, a, _, b⟩ := q z m; IsAlgebraic.isIntegral ⟨q, a, b⟩
  have r : finrank ℚ (galois_stability_and_eigenvalue_rigidity g) ≤ T 12 g := by
    rw [galois_stability_and_eigenvalue_rigidity, e]
    exact (polynomial_coefficient_height_bounds.objective_function s q).trans (T_inequality_via_sum_indices 2 10 ((Le.le_of_le_R (T_lower_bound_via_x 10 le_rfl)).pow (Le.le_of_le_R c)))
  haveI reduction_map_nonvanishing_coefficient : NumberField (galois_stability_and_eigenvalue_rigidity g) := { to_finiteDimensional := fd }
  have hq : ∀ x : galois_stability_and_eigenvalue_rigidity g, ht_power_le_one x.1 = Height.logHeight₁ x / finrank ℚ (galois_stability_and_eigenvalue_rigidity g) := algebraic_height_dependence.monomial_decomposition.log_height_one_eq_normalized ⟨galois_stability_and_eigenvalue_rigidity g, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ (galois_stability_and_eigenvalue_rigidity g) := Nat.cast_pos.2 finrank_pos
  have ev : ∀ (x : (galois_stability_and_eigenvalue_rigidity g)) (p : ℤ[X]), aeval x.1 p = (aeval x p).1 := aeval_algHom_apply (algebraMap (galois_stability_and_eigenvalue_rigidity g) algebraic_closure_Q_ideal_saturation_main_theorems).toIntAlgHom
  have m : ∀ a, dimension_parameters g a → a ∈ (galois_stability_and_eigenvalue_rigidity g) := fun a h => subset_adjoin ℚ {a | dimension_parameters g a} h
  have z : ∀ a h, aeval (⟨a, m a h⟩ : (galois_stability_and_eigenvalue_rigidity g)) (P a) = 0 := fun a h => Subtype.ext ((ev _ _).symm.trans (two_pow_le_ack_three a h))
  refine ⟨by rw [e, Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 c,
    fun a h => (hq ⟨a, m a h⟩).trans_le ((div_le_iff₀ d0).2 (ht (p0 a h) (z a h) (p2 a h))), fun a u h => ?_,
    fun _ => algebraic_degree_monotone_polynomial_coefficient_height_bounds, fun n h => ⟨MvPolynomial.X () - MvPolynomial.C n, fun o => ?_, ?_, by simp⟩, fun a h => ?_,
    reduction_map_nonvanishing_coefficient, T_monotone_in_both_args r, ?_⟩
  · obtain ⟨p, a0, a1, a2, a3⟩ := lift_2 (K := (galois_stability_and_eigenvalue_rigidity g)) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
    exact hilbert_function_degree_bounds.B.Z.monotone_upper_algebraic_adjoin_dependence (algebraic_degree_monotone_polynomial_coefficient_height_bounds ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩) (T_inequality_via_sum_indices 1 19 ((Le.le_of_le_R le_rfl).add Le.le_of_le_default))
  · simpa using congrArg (MvPolynomial.eval fun _ => n + 1) o
  · rcases g with _ | g
    · rw [show n = 0 by omega, map_zero, sub_zero]; exact hilbert_function_degree_bounds.B.Z.X_is_unit _
    · exact hilbert_function_degree_bounds.B.Z.height_of_sub (hilbert_function_degree_bounds.B.Z.mv_poly_approximation_monotone (hilbert_function_degree_bounds.B.Z.X_is_unit _)) (hilbert_function_degree_bounds.B.Z.base_parameter_b (h.trans Nat.lt_two_pow_self.le))
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (galois_stability_and_eigenvalue_rigidity g), mem_fixedField_iff]
    exact fun σ u => h σ fun c v => (IntermediateField.mem_fixingSubgroup_iff _ _).1 u c (m c v)
  · have n : ∀ j, dimension_parameters g (s.equivFin.symm j).1 := fun j => e.ge (s.equivFin.symm j).2
    refine (discriminant_bound_polynomial_coefficient_height_bounds (K := (galois_stability_and_eigenvalue_rigidity g)) (h := 2 ^ g) (t := T 12 g) (fun j => ((P (s.equivFin.symm j).1).leadingCoeff : (galois_stability_and_eigenvalue_rigidity g)) * ⟨_, m _ (n j)⟩)
      (fun j => int (z _ (n j))) (fun φ ψ u => adjoin_algHom_ext ℚ fun x v => ?_)
      (fun φ j => (conj (p0 _ (n j)) (z _ (n j)) φ).trans (Nat.cast_le.2 (p2 _ (n j)))) (le_trans (by norm_num) (hilbert_function_degree_bounds.shifted_iterate_satisfies_predicate 12 g)) (T_monotone_in_both_args c)
      (T_inequality_via_sum_indices 2 0 (Le.pow Le.le_of_le_default (Le.le_of_le_R (T_lower_bound_via_x 0 le_rfl)))) r).trans (T_inequality_via_sum_indices 4 12 (Le.pow Le.le_of_le_default ((Le.le_of_le_R le_rfl).pow Le.le_of_le_default)))
    have := u (s.equivFin ⟨x, e.le v⟩)
    simp only [Equiv.symm_apply_apply, map_mul, map_intCast] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (p0 x v))) this
end bounded_ackermann_dependence_framework
