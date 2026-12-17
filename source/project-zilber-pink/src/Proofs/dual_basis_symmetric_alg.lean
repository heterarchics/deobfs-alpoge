import Proofs.monomial_eval_finsupp

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

def mul_vec_linear_map_symmetric_algebra_coefficients (r : ℕ) : neighborhood_structure r ℚ →ₗ[ℚ] optional_ordered_pair r → ℚ where
  toFun := int_to_rat_coe
  map_add' S S' := funext fun o => by simp [int_to_rat_coe, add_mulVec]
  map_smul' a S := funext fun o => by simp [int_to_rat_coe, smul_mulVec]
def theta_power_homogeneous_poly (β : coefficient_sum_type g r M →₀ ℕ) : neighborhood_structure r ℚ →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun o => (extract_witness_from_existential_bounded_field_degree_framework β o : ℚ)) ∘ₗ mul_vec_linear_map_symmetric_algebra_coefficients r
theorem eval_finite_combination_eq_weighted_sum (β : coefficient_sum_type g r M →₀ ℕ) (S : neighborhood_structure r ℚ) : theta_power_homogeneous_poly β S = wt (int_to_rat_coe S) β := by
  rw [theta_power_homogeneous_poly, LinearMap.comp_apply, Fintype.linearCombination_apply, wt_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem equivalence_same_degree_and_eval {β β' : coefficient_sum_type g r M →₀ ℕ} : equivalent_quadratic_forms 𝔲 β β' ↔ degree β = degree β' ∧ ∀ S ∈ 𝔲, theta_power_homogeneous_poly β S = theta_power_homogeneous_poly β' S :=
  and_congr_right' (forall₂_congr fun S _ => by rw [eval_finite_combination_eq_weighted_sum, eval_finite_combination_eq_weighted_sum, ← wt_eq_sum_mul, ← wt_eq_sum_mul]; rfl)
theorem dual_basis_existence_symmetric_algebra_coefficients (Z : poly_degree_bound_structure g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → neighborhood_structure r ℚ, (∀ j, S j ∈ 𝔲) ∧
    (∀ i j, theta_power_homogeneous_poly (Z.β i) (S j) - theta_power_homogeneous_poly (Z.β' i) (S j) = if i = j then 1 else 0) ∧
    ∀ A ∈ 𝔲, A = ∑ j, (theta_power_homogeneous_poly (Z.β j) A - theta_power_homogeneous_poly (Z.β' j) A) • S j := by
  let e := (LinearMap.pi fun i => (theta_power_homogeneous_poly (Z.β i) - theta_power_homogeneous_poly (Z.β' i)) ∘ₗ 𝔲.subtype).linearEquivOfInjective
    ((injective_iff_map_eq_zero _).2 fun A h => Subtype.ext (Z.ind A A.2 fun i => equivalence_same_degree_and_eval.2 ⟨Z.deg i, fun S m =>
      LinearMap.eqOn_span (by rintro _ rfl; exact sub_eq_zero.1 (congrFun h i)) m⟩)) (by simp)
  refine ⟨fun j => e.symm (Pi.single j 1), fun j => (e.symm _).2, fun i j =>
    (congrFun (e.apply_symm_apply (Pi.single j 1)) i).trans (Pi.single_apply _ _ _), fun A h => ?_⟩
  have := congrArg (fun x => 𝔲.subtype (e.symm x)) (pi_eq_sum_univ' (e ⟨A, h⟩))
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
  exact this
theorem complex_dual_basis_with_valuation_shift (Z : poly_degree_bound_structure g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → triplet_structure r, (∀ A, A ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲 ↔ ∃ a : _ → ℂ, ∑ j, a j • S j = A) ∧
    ∀ (a : _ → ℂ) i, linear_map_from_multiset (Z.β i) (∑ j, a j • S j) = a i + linear_map_from_multiset (Z.β' i) (∑ j, a j • S j) := by
  obtain ⟨S, h1, h2, h3⟩ := dual_basis_existence_symmetric_algebra_coefficients Z
  refine ⟨fun j => (2 : ℂ) • (S j).map Rat.cast, fun A => ⟨fun h => ?_, ?_⟩, fun a i => ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨B, hB, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => (theta_power_homogeneous_poly (Z.β j) B - theta_power_homogeneous_poly (Z.β' j) B : ℚ) / 2, ?_⟩
    conv_rhs => rw [h3 B hB]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1 j, rfl⟩))
  · simp only [map_sum, map_smul, linear_map_rational_cast_identity, ← eval_finite_combination_eq_weighted_sum, sub_eq_iff_eq_add.1 (h2 _ _), smul_eq_mul]
    simp [add_div, mul_add, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℂ), ite_div]
theorem ratio_in_subfield_symmetric_algebra_coefficients (D : cell_lifting_data g r M 𝔲) (K : Subfield ℂ) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) {β β' : coefficient_sum_type g r M →₀ ℕ}
    (k : equivalent_quadratic_forms 𝔲 β β') : monomial_to_poly (co M T) β / monomial_to_poly (co M T) β' ∈ pair_action_identity K (D.θ T) := by
  obtain ⟨γ, e, j, j', n0, k⟩ := pair_representation_set (D.gen T h) k
  rw [← mul_div_mul_right _ _ n0, (k _).1, (k _).2, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => ratio_in_field_generated_symmetric_algebra_coefficients K (D.θ T) _ _
theorem zero_locus_membership_via_ideal (D : cell_lifting_data g r M 𝔲) (Z : poly_degree_bound_structure g r M 𝔲) {K E : Subfield ℂ} {T : triplet_structure (g + r)} (h : T ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2)
    (le : pair_action_identity K (D.θ T) ≤ E) (m : ∀ i, monomial_to_poly (co M T) (Z.β i) / monomial_to_poly (co M T) (Z.β' i) ∈ E) (k₀ k : coefficient_sum_type g r M) :
    IsAlgebraic E (co M T k / co M T k₀) := by
  obtain ⟨S, -, -, h3⟩ := dual_basis_existence_symmetric_algebra_coefficients Z
  obtain ⟨N, triangular_action_conditions, a, ha⟩ := rational_matrix_denominator_bound fun j => int_to_rat_coe (S j) k.1 - int_to_rat_coe (S j) k₀.1
  have := le (ratio_in_subfield_symmetric_algebra_coefficients D K h.1
    (β := Finsupp.single k N + ∑ i, ((a i).toNat • Z.β' i + (-a i).toNat • Z.β i))
    (β' := Finsupp.single k₀ N + ∑ i, ((a i).toNat • Z.β i + (-a i).toNat • Z.β' i)) (equivalence_same_degree_and_eval.2 ⟨by
      simp only [map_add, map_sum, map_nsmul, Finsupp.degree_single, Z.deg], fun A hA => by
      have e : ∀ o, int_to_rat_coe A o = ∑ j, (theta_power_homogeneous_poly (Z.β j) A - theta_power_homogeneous_poly (Z.β' j) A) * int_to_rat_coe (S j) o := fun o => by
        have := congrFun (congrArg (mul_vec_linear_map_symmetric_algebra_coefficients r) (h3 A hA)) o
        simp only [map_sum, map_smul, Finset.sum_apply] at this
        exact this
      simp only [eval_finite_combination_eq_weighted_sum, map_add, map_sum, map_nsmul, wt_single, nsmul_eq_mul] at e ⊢
      rw [e k.1, e k₀.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((a j).toNat : ℚ) - (-a j).toNat = a j := by exact_mod_cast Int.toNat_sub_toNat_neg (a j)
      linear_combination (wt (int_to_rat_coe A) (Z.β' j) - wt (int_to_rat_coe A) (Z.β j)) * (this.trans (ha j))⟩))
  simp only [S_multiplicative, monomial_eval_finset_sum, monomial_eval_nsmul, monomial_eval_single] at this
  rw [mul_div_mul_comm, ← div_pow, ← Finset.prod_div_distrib] at this
  refine .of_pow triangular_action_conditions (mem_subfield_is_algebraic ?_)
  have n0 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => div_ne_zero
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).2) (pow_ne_zero (-a i).toNat (h.2 i).1))
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).1) (pow_ne_zero (-a i).toNat (h.2 i).2))
  rw [← mul_div_cancel_right₀ (_ ^ N) n0]
  refine div_mem this (prod_mem fun i _ => ?_)
  rw [mul_div_mul_comm, ← div_pow, ← div_pow, ← inv_div (monomial_two_var _ _ _) (monomial_two_var Z.β' _ _)]
  exact mul_mem (pow_mem (inv_mem (m i)) _) (pow_mem (m i) _)
theorem existence_of_intertwiner (witt_trunc_lift : ∀ S ∈ 𝔲, S.IsSymm) (c : optional_ordered_pair r → separating_model_data g M) : ∃ Z : poly_degree_bound_structure g r M 𝔲, ∀ T ∈ extended_siegel_domain g r,
    (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 := by
  obtain ⟨ψ, hψ⟩ := (mul_vec_linear_map_symmetric_algebra_coefficients r ∘ₗ 𝔲.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun A h => Subtype.ext (symmetric_rational_matrix_vanishes (witt_trunc_lift _ A.2) h))
  let e := (Module.finBasis ℚ 𝔲).equivFun
  obtain ⟨N, triangular_action_conditions, a, ha⟩ := rational_matrix_denominator_bound fun p : _ × optional_ordered_pair r => e (ψ (Pi.single p.2 1)) p.1
  refine ⟨⟨fun i => p_is_unit c (fun o => (a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (-a (i, o)).toNat),
    fun i => p_is_unit c (fun o => (-a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (a (i, o)).toNat),
    fun i => by simp only [pi_to_finsupp_apply, map_add, map_sum, Finsupp.degree_single, add_comm], fun S m h => ?_⟩, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine congrArg Subtype.val ((e.map_eq_zero_iff (x := ⟨S, m⟩)).1 (funext fun i => ?_))
    have := (equivalence_same_degree_and_eval.1 (h i)).2 S (Submodule.mem_span_singleton_self S)
    rw [eval_finite_combination_eq_weighted_sum, eval_finite_combination_eq_weighted_sum, map_add, map_add, wt_single, wt_single, show int_to_rat_coe S none = 0 by simp [int_to_rat_coe, fin_enum_to_poly_ring, dotProduct],
      mul_zero, mul_zero, add_zero, add_zero, wt_apply, wt_apply, finsupp_pi_inverse, finsupp_pi_inverse, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at this
    rw [← show ψ (int_to_rat_coe S) = ⟨S, m⟩ from LinearMap.congr_fun hψ ⟨S, m⟩, pi_eq_sum_univ' (int_to_rat_coe S), map_sum, map_sum,
      Finset.sum_apply]
    refine (mul_eq_zero.1 (Eq.trans ?_ this)).resolve_left (Nat.cast_ne_zero.2 triangular_action_conditions.ne')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ((a (i, o)).toNat : ℚ) - (-a (i, o)).toNat = a (i, o) := by exact_mod_cast Int.toNat_sub_toNat_neg _
    rw [← sub_mul, this, ha, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · constructor <;> exact (S_multiplicative _ _ _).trans_ne (mul_ne_zero
      (multiset_prod_eval_eq_prod_pow _ _ _ ▸ Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)) (monomial_eval_single _ _ _ ▸ pow_ne_zero _ (h _)))
theorem analytic_at_evaluation (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) (β : coefficient_sum_type g r M →₀ ℕ) :
    AnalyticAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => monomial_to_poly (co M (Matrix.of x)) β) T := by
  simpa only [eval_monomial_symmetric_algebra_coefficients, one_mul] using analyticAt_eval_mvPolynomial (f := fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x))
    (fun k => ((bound_iterated g r).1 T h).2.2.1 _) (monomial β 1)

theorem decomposition_via_projection_section (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) : def_covering_existence := by
  intro g r M c 𝒯 hg 𝔲 D
  refine ⟨?_, fun Z T hT => ?_⟩
  · choose Z one_point_weighted_sum_probabilistic_independence_bounds using existence_of_intertwiner (g := g) (M := M) D.symm
    refine ⟨_, Set.finite_range Z, fun T hT => ?_⟩
    choose c hc using ((graded_alg_hom_iterated g r M c 𝒯 hg).off T hT).2
    exact ⟨_, ⟨c, rfl⟩, one_point_weighted_sum_probabilistic_independence_bounds c T hT hc⟩
  obtain ⟨S, h1, h2⟩ := complex_dual_basis_with_valuation_shift Z
  have witt_trunc_lift := fun a => symm_from_span_membership D.symm ((h1 _).2 ⟨a, rfl⟩)
  have key : ∀ x ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2, ∀ a : _ → ℂ, x + corner_pair g (∑ j, a j • S j) ∈ Z.Z ↔
      ∀ i, ex (a i) = monomial_to_poly (co M x) (Z.β' i) / monomial_to_poly (co M x) (Z.β i) := fun x h a =>
    (and_iff_right (shift_by_symmetric_scales_coefficient l bound_iterated h.1 (witt_trunc_lift a)).1).trans (funext_iff.trans (forall_congr' fun i => by
      change monomial_to_poly _ _ = monomial_to_poly _ _ ↔ _
      rw [weight_function_shift_multiplicative l bound_iterated h.1 (witt_trunc_lift a), weight_function_shift_multiplicative l bound_iterated h.1 (witt_trunc_lift a), h2, add_comm, exp_addition_formula, mul_assoc,
        mul_right_inj' (complex_exp_ne_zero_torus_fourier_theta_series _)]
      exact (eq_div_iff (h.2 i).1).symm))
  rw [orbit_under_symmetric_subspace l D.symm hT.1]
  refine ⟨?_, ?_, fun z => zero_locus_membership_via_ideal D Z hT le_rfl fun i => ?_, ?_⟩
  · rintro _ ⟨A, m, rfl⟩
    have s := symm_from_span_membership D.symm m
    exact ⟨(shift_by_symmetric_scales_coefficient l bound_iterated hT.1 s).1, fun i => ⟨(weight_function_shift_multiplicative l bound_iterated hT.1 s _).trans_ne (mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _) (hT.2 i).1),
      (weight_function_shift_multiplicative l bound_iterated hT.1 s _).trans_ne (mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _) (hT.2 i).2)⟩⟩
  · refine (Set.countable_range fun n : _ → ℤ => T + corner_pair g (∑ j, (n j + log (monomial_to_poly (co M T) (Z.β' j) /
      monomial_to_poly (co M T) (Z.β j)) / (2 * Real.pi * I)) • S j)).mono ?_
    rintro _ ⟨⟨A, m, rfl⟩, z⟩
    obtain ⟨a, rfl⟩ := (h1 A).1 m
    choose n hn using fun i => ex_eq_ad_exp (((key T hT a).1 z i).trans (ex_log_div_2pi_i_eq_self (div_ne_zero (hT.2 i).2 (hT.2 i).1)).symm)
    exact ⟨n, by simp only [sub_eq_iff_eq_add.1 (hn _)]; rfl⟩
  · rw [show monomial_to_poly _ _ / monomial_to_poly _ _ = 1 from (div_eq_one_iff_eq (hT.2 i).2).2 (congrFun z.2 i)]
    exact one_mem _
  · let ρ := fun (x : Fin (g + r) → Fin (g + r) → ℂ) i =>
      monomial_to_poly (co M (Matrix.of x)) (Z.β' i) / monomial_to_poly (co M (Matrix.of x)) (Z.β i)
    have product_triple_homomorphism : ∀ x ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2, ∀ i, ρ x i ≠ 0 := fun x h i => div_ne_zero (h.2 i).2 (h.2 i).1
    refine ⟨fun x => ∑ j, (log (ρ x j / ρ T j) / (2 * Real.pi * I) + log (ρ T j) / (2 * Real.pi * I)) •
      Matrix.of.symm (S j), Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_smul (.add (.div_const (.clog
        (.div_const ((analytic_at_evaluation bound_iterated hT.1 _).div (analytic_at_evaluation bound_iterated hT.1 _) (hT.2 j).1))
        (show ρ T j / ρ T j ∈ _ by rw [div_self (product_triple_homomorphism T hT j)]; exact one_mem_slitPlane))) analyticAt_const) analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i =>
      ((analytic_at_evaluation bound_iterated hT.1 _).continuousAt.eventually_ne (hT.2 i).1).and
        ((analytic_at_evaluation bound_iterated hT.1 _).continuousAt.eventually_ne (hT.2 i).2))] with x h h'
    exact ⟨(h1 _).2 ⟨_, rfl⟩, (key x ⟨h, h'⟩ _).2 fun i => by
      rw [exp_addition_formula, ex_log_div_2pi_i_eq_self (div_ne_zero (product_triple_homomorphism x ⟨h, h'⟩ i) (product_triple_homomorphism T hT i)), ex_log_div_2pi_i_eq_self (product_triple_homomorphism T hT i), div_mul_cancel₀ _ (product_triple_homomorphism T hT i)]
      rfl⟩

end theta_series_lie_algebra.C
