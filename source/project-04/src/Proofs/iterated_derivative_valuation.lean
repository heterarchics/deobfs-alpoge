import Mathlib
import Proofs.weierstrass_localization
import Proofs.localization_lift_construction
import Proofs.transcendence_valuation_bounds
import Proofs.iterated_derivation_exponential

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.L.valuation_transcendence_bounds

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

theorem ring_hom_commutes_with_aeval_witt_vector_pair_constructions {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)
    {ι : Type} (g : ι → R) (G : MvPolynomial ι ℚ) :
    f (MvPolynomial.aeval g G) = MvPolynomial.aeval (f ∘ g) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S))) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

theorem hasse_derivative_map_commutes (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, MvPolynomial.pderiv_X]

theorem derivative_commutes_with_int_to_rat_map (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hasse_derivative_map_commutes n]

theorem iterated_derivative_commutes_with_map (j : ℕ) (p : MvPolynomial (Fin 5) ℤ) :
    (D ℚ)^[j] (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      MvPolynomial.map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_commutes_with_int_to_rat_map, ih]

theorem iterated_derivative_aeval_over_int_equals_rat {F : Type} [Field F] [CharZero F] (y : Fin 5 → F) (j : ℕ) (i : Fin 5) :
    MvPolynomial.aeval y ((D ℚ)^[j] (MvPolynomial.X i)) =
      MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) := by
  rw [show (MvPolynomial.X i : mv_poly_fin5 ℚ) = MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i) by simp,
    iterated_derivative_commutes_with_map, MvPolynomial.aeval_map_algebraMap]

theorem top_valuation_subring_valuation_is_one_valuation_transcendence_bounds {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    (⊤ : ValuationSubring F).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring F).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring F).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  have hm : (⊤ : ValuationSubring F).valuation x * (⊤ : ValuationSubring F).valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem iterated_derivative_of_x0_vanishes (j : ℕ) : (D ℚ)^[j + 1 + 1] (MvPolynomial.X 0 : mv_poly_fin5 ℚ) = 0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show D ℚ (MvPolynomial.X 0) = 1 from D_var0_eq_one ℚ,
    Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero (D ℚ)) j

open Classical in
theorem torsion_order_bound_valuation_transcendence_bounds {F : Type} [Field F] [NumberField F] (N M : ℕ) (le_E_j : F) (y : Fin 5 → F)
    (h_skew_product : Core.auxiliary_polynomial_vanishing_core_height_inequality y M) (hy0 : y 0 = le_E_j) (power_series_var power_series_var_2 power_series_y : PowerSeries F) (fin5_series : Fin 5 → PowerSeries F)
    (phi_map_eq : power_series_var = PowerSeries.C le_E_j + PowerSeries.X)
    (hT : (augmented_label (power_series_to_laurent power_series_var)).toAffine.Nonsingular (power_series_to_laurent power_series_var_2) (power_series_to_laurent power_series_y))
    (add_order_eq_n : addOrderOf (Point.some _ _ hT) = N) (prime_ideal_div_tools : 5 ≤ N)
    (h_laurent_eq : ∀ i, power_series_to_laurent (fin5_series i) = tuple_l_a_P_Q_R (power_series_to_laurent power_series_var) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (h_series_eq : ∀ i, fin5_series i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := power_series_to_laurent power_series_var
  let h_kronecker_mem : (augmented_label ℓ).toAffine.Point := Point.some _ _ hT
  have hℓ : Transcendental F ℓ := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    let g : F[X] →+* LaurentSeries F :=
      (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom
    have hginj : Function.Injective g :=
      HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)
    have g_plus_two_le_error : g.comp Polynomial.C = algebraMap F (LaurentSeries F) := by
      ext c
      simp only [g, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    have hgq : g (Polynomial.C le_E_j + Polynomial.X) = ℓ := by
      simp only [g, ℓ, phi_map_eq, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C le_E_j + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, g_plus_two_le_error, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, power_series_to_laurent power_series_var_2, power_series_to_laurent power_series_y}
  have kaehler_diff_eq_kappa : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : power_series_to_laurent power_series_var_2 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have h_y_witness_2 : power_series_to_laurent power_series_y ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, kaehler_diff_eq_kappa⟩
  let x_i_in_e : E := ⟨power_series_to_laurent power_series_var_2, hxE⟩
  let im_norm_product_bound : E := ⟨power_series_to_laurent power_series_y, h_y_witness_2⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (augmented_label lE).toAffine.Nonsingular x_i_in_e im_norm_product_bound := by
    have := map_nonsingular (augmented_label lE).toAffine (f := φ) Subtype.val_injective x_i_in_e im_norm_product_bound
    rw [show (augmented_label lE).toAffine.map φ = augmented_label ℓ by ext <;> simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, φ, lE]] at this
    exact this.1 hT
  let diophantine_approximation_property_diophantine_bounds_and_eigens : (augmented_label lE).toAffine.Point := Point.some x_i_in_e im_norm_product_bound hE
  obtain ⟨m, hinj, existence_special_eigenvector⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership E (LaurentSeries F) φ lE
  have h_applied_7 : m diophantine_approximation_property_diophantine_bounds_and_eigens = h_kronecker_mem := by
    obtain ⟨h', e⟩ := existence_special_eigenvector x_i_in_e im_norm_product_bound hE
    rw [e]; rfl
  have h_add_order_eq_n_2 : addOrderOf diophantine_approximation_property_diophantine_bounds_and_eigens = N := by
    rw [← addOrderOf_injective m hinj diophantine_approximation_property_diophantine_bounds_and_eigens, h_applied_7]; exact add_order_eq_n
  have mv_poly_ring_hom : (AddSubgroup.zmultiples diophantine_approximation_property_diophantine_bounds_and_eigens).map m = AddSubgroup.zmultiples h_kronecker_mem := by
    rw [AddMonoidHom.map_zmultiples, h_applied_7]; rfl
  haveI : Finite (AddSubgroup.zmultiples diophantine_approximation_property_diophantine_bounds_and_eigens) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, h_add_order_eq_n_2 ▸ addOrderOf_nsmul_eq_zero diophantine_approximation_property_diophantine_bounds_and_eigens⟩).finite_zmultiples
  have h_tuple_eq : ∀ i, φ (tuple_l_a_P_Q_R lE (AddSubgroup.zmultiples diophantine_approximation_property_diophantine_bounds_and_eigens) i) = tuple_l_a_P_Q_R ℓ (AddSubgroup.zmultiples h_kronecker_mem) i := by
    intro i
    rw [← indexed_family_commutes_phi φ lE m existence_special_eigenvector hinj, mv_poly_ring_hom]; rfl
  have h_log_bound_4 : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, X_sub_C_ne_zero_2 diophantine_approximation_property_diophantine_bounds_and_eigens, elliptic_torsion_conjecture.V.point_y_coordinate diophantine_approximation_property_diophantine_bounds_and_eigens} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine order_degree_bound h_log_bound_4 diophantine_approximation_property_diophantine_bounds_and_eigens N M h_add_order_eq_n_2 (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, h_min_spec, h_log_height_bound_10, h_eval_split⟩ := h_skew_product i hi
  refine ⟨G, h_min_spec, h_log_height_bound_10, ?_⟩
  apply φ.injective
  rw [map_zero, ring_hom_commutes_with_aeval_witt_vector_pair_constructions φ]
  have h_sum_elim_eq : φ ∘ ![lE, tuple_l_a_P_Q_R lE (AddSubgroup.zmultiples diophantine_approximation_property_diophantine_bounds_and_eigens) i] =
      (HahnSeries.ofPowerSeries ℤ F) ∘ ![power_series_var, fin5_series i] := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [h_tuple_eq i]; exact (h_laurent_eq i).symm
  rw [h_sum_elim_eq, ← ring_hom_commutes_with_aeval_witt_vector_pair_constructions]
  suffices hps : MvPolynomial.aeval ![power_series_var, fin5_series i] G = 0 by rw [hps, map_zero]
  let α : mv_poly_fin5 ℚ →+* F := (MvPolynomial.aeval y : mv_poly_fin5 ℚ →ₐ[ℚ] F).toRingHom
  obtain ⟨Ψ, hΨ⟩ := (elliptic_torsion_conjecture.G.taylor_series_is_ring_homomorphism (mv_poly_fin5 ℚ) F ((D ℚ).restrictScalars ℤ) α).1
  have has_fderiv_at : Ψ (MvPolynomial.X 0) = power_series_var := by
    rw [hΨ, phi_map_eq]
    ext j
    simp only [elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations, PowerSeries.coeff_mk]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X 0)) = _
    rcases j with _ | _ | j
    · simp [hy0]
    · simp [show D ℚ (MvPolynomial.X 0) = 1 from D_var0_eq_one ℚ]
    · rw [iterated_derivative_of_x0_vanishes, map_zero, smul_zero]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  have psi_x_eq_w : Ψ (MvPolynomial.X i) = fin5_series i := by
    rw [hΨ, h_series_eq i]
    unfold elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations
    congr 1
    funext j
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X i)) = _
    rw [iterated_derivative_aeval_over_int_equals_rat]
  have hz : Ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G) = 0 := by
    rw [hΨ]
    ext j
    simp only [elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations, PowerSeries.coeff_mk, map_zero]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j]
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G)) = _
    rw [h_eval_split j, smul_zero]
  rw [ring_hom_commutes_with_aeval_witt_vector_pair_constructions Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![power_series_var, fin5_series i] by
    funext k; fin_cases k
    · exact has_fderiv_at
    · exact psi_x_eq_w] at hz

end

end elliptic_torsion_conjecture.L.valuation_transcendence_bounds

namespace elliptic_torsion_conjecture.L

open Polynomial IntermediateField WeierstrassCurve.Affine valuation_transcendence_bounds

theorem real_lie_algebra_axiom_result : pade_approximation_main := by
  intro F _ _ _ N M le_E_j x1 parameter_y_at_least_one h h_last_bound_2 l_ne_one prime_ideal_div_tools add_order_eq_n h_skew_product
  classical
  have hU : valuation_conditions_derivation_existence_localization (⊤ : ValuationSubring F) le_E_j N :=
    ⟨top_valuation_subring_valuation_is_one_valuation_transcendence_bounds _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), top_valuation_subring_valuation_is_one_valuation_transcendence_bounds _ three_ne_zero,
      top_valuation_subring_valuation_is_one_valuation_transcendence_bounds _ h_last_bound_2, top_valuation_subring_valuation_is_one_valuation_transcendence_bounds _ (sub_ne_zero.2 (Ne.symm l_ne_one))⟩
  obtain ⟨⟨derivative_extension_analytic, hDA, h_deriv_analytic, h_cubic_diophantine⟩, cubic_diophantine_bound_for_helper_fn⟩ := main_result_unconditional_wrapper F le_E_j x1 parameter_y_at_least_one h N ⊤ prime_ideal_div_tools add_order_eq_n hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top parameter_y_at_least_one)
  have H := cubic_diophantine_bound_for_helper_fn derivative_extension_analytic hDA h_deriv_analytic h_cubic_diophantine
  dsimp only at H
  obtain ⟨-, phi_map_eq, hT, h_bound_15, h_laurent_eq, h_series_eq⟩ := H
  exact torsion_order_bound_valuation_transcendence_bounds N M le_E_j _ h_skew_product rfl _ _ _ _ phi_map_eq hT h_bound_15 prime_ideal_div_tools h_laurent_eq h_series_eq
