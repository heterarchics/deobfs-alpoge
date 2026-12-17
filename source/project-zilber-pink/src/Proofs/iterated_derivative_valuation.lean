import Mathlib
import Proofs.weierstrass_localization
import Proofs.localization_lift_construction
import Proofs.transcendence_valuation_bounds_3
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

theorem derivation_commutes_with_map (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, d_dx2, discriminant_coeff, x0_2, x1_2, x2, x3, x4, MvPolynomial.pderiv_X]

theorem derivative_commutes_with_int_to_rat_map (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, derivation_commutes_with_map n]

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

theorem trivial_valuation_of_nonzero {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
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
theorem torsion_order_bound_valuation_transcendence_bounds {F : Type} [Field F] [NumberField F] (N M : ℕ) (p_adic_prime_nonzero : F) (y : Fin 5 → F)
    (h_skew_product : Core.torus_chart_compatibility y M) (hy0 : y 0 = p_adic_prime_nonzero) (power_series_var power_series_var_2 power_series_y : PowerSeries F) (fin5_series : Fin 5 → PowerSeries F)
    (phi_map_eq : power_series_var = PowerSeries.C p_adic_prime_nonzero + PowerSeries.X)
    (hT : (augmented_label (int_lattice_subgroup power_series_var)).toAffine.Nonsingular (int_lattice_subgroup power_series_var_2) (int_lattice_subgroup power_series_y))
    (add_order_eq_n_2 : addOrderOf (Point.some _ _ hT) = N) (prime_ideal_div_tools : 5 ≤ N)
    (h_laurent_eq : ∀ i, int_lattice_subgroup (fin5_series i) = tuple_l_a_P_Q_R (int_lattice_subgroup power_series_var) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (h_series_eq : ∀ i, fin5_series i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := int_lattice_subgroup power_series_var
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
    have hgq : g (Polynomial.C p_adic_prime_nonzero + Polynomial.X) = ℓ := by
      simp only [g, ℓ, phi_map_eq, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C p_adic_prime_nonzero + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, g_plus_two_le_error, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, int_lattice_subgroup power_series_var_2, int_lattice_subgroup power_series_y}
  have kaehler_diff_eq_kappa : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : int_lattice_subgroup power_series_var_2 ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have h_y_witness : int_lattice_subgroup power_series_y ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, kaehler_diff_eq_kappa⟩
  let x_i_in_e : E := ⟨int_lattice_subgroup power_series_var_2, hxE⟩
  let Y_function_D_at_four : E := ⟨int_lattice_subgroup power_series_y, h_y_witness⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (augmented_label lE).toAffine.Nonsingular x_i_in_e Y_function_D_at_four := by
    have := map_nonsingular (augmented_label lE).toAffine (f := φ) Subtype.val_injective x_i_in_e Y_function_D_at_four
    rw [show (augmented_label lE).toAffine.map φ = augmented_label ℓ by ext <;> simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, φ, lE]] at this
    exact this.1 hT
  let diophantine_approximation_property_diophantine_bounds_and_eigenspaces : (augmented_label lE).toAffine.Point := Point.some x_i_in_e Y_function_D_at_four hE
  obtain ⟨m, hinj, existence_special_eigenvector⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership E (LaurentSeries F) φ lE
  have h_applied_12 : m diophantine_approximation_property_diophantine_bounds_and_eigenspaces = h_kronecker_mem := by
    obtain ⟨h', e⟩ := existence_special_eigenvector x_i_in_e Y_function_D_at_four hE
    rw [e]; rfl
  have h_add_order_eq_n_2 : addOrderOf diophantine_approximation_property_diophantine_bounds_and_eigenspaces = N := by
    rw [← addOrderOf_injective m hinj diophantine_approximation_property_diophantine_bounds_and_eigenspaces, h_applied_12]; exact add_order_eq_n_2
  have mv_poly_ring_hom : (AddSubgroup.zmultiples diophantine_approximation_property_diophantine_bounds_and_eigenspaces).map m = AddSubgroup.zmultiples h_kronecker_mem := by
    rw [AddMonoidHom.map_zmultiples, h_applied_12]; rfl
  haveI : Finite (AddSubgroup.zmultiples diophantine_approximation_property_diophantine_bounds_and_eigenspaces) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, h_add_order_eq_n_2 ▸ addOrderOf_nsmul_eq_zero diophantine_approximation_property_diophantine_bounds_and_eigenspaces⟩).finite_zmultiples
  have h_tuple_eq : ∀ i, φ (tuple_l_a_P_Q_R lE (AddSubgroup.zmultiples diophantine_approximation_property_diophantine_bounds_and_eigenspaces) i) = tuple_l_a_P_Q_R ℓ (AddSubgroup.zmultiples h_kronecker_mem) i := by
    intro i
    rw [← indexed_family_commutes_phi φ lE m existence_special_eigenvector hinj, mv_poly_ring_hom]; rfl
  have h_log_bound_5 : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, witt_index_inr_inr_inr_inl diophantine_approximation_property_diophantine_bounds_and_eigenspaces, elliptic_torsion_conjecture.V.point_y_coordinate diophantine_approximation_property_diophantine_bounds_and_eigenspaces} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine order_degree_bound h_log_bound_5 diophantine_approximation_property_diophantine_bounds_and_eigenspaces N M h_add_order_eq_n_2 (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, h_min_spec, h_log_height_bound_11, h_eval_split_2⟩ := h_skew_product i hi
  refine ⟨G, h_min_spec, h_log_height_bound_11, ?_⟩
  apply φ.injective
  rw [map_zero, ring_hom_commutes_with_aeval_witt_vector_pair_constructions φ]
  have h_sum_elim_eq : φ ∘ ![lE, tuple_l_a_P_Q_R lE (AddSubgroup.zmultiples diophantine_approximation_property_diophantine_bounds_and_eigenspaces) i] =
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
    rw [h_eval_split_2 j, smul_zero]
  rw [ring_hom_commutes_with_aeval_witt_vector_pair_constructions Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![power_series_var, fin5_series i] by
    funext k; fin_cases k
    · exact has_fderiv_at
    · exact psi_x_eq_w] at hz

end

end elliptic_torsion_conjecture.L.valuation_transcendence_bounds

namespace elliptic_torsion_conjecture.L

open Polynomial IntermediateField WeierstrassCurve.Affine valuation_transcendence_bounds

theorem real_lie_algebra_axiom_main : pade_approximation_main := by
  intro F _ _ _ N M p_adic_prime_nonzero x1 one_le_y_x h h_last_bound_4 l_ne_one prime_ideal_div_tools add_order_eq_n_2 h_skew_product
  classical
  have hU : valuation_conditions_derivation_existence_localization (⊤ : ValuationSubring F) p_adic_prime_nonzero N :=
    ⟨trivial_valuation_of_nonzero _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), trivial_valuation_of_nonzero _ three_ne_zero,
      trivial_valuation_of_nonzero _ h_last_bound_4, trivial_valuation_of_nonzero _ (sub_ne_zero.2 (Ne.symm l_ne_one))⟩
  obtain ⟨⟨derivative_extension_analytic, hDA, h_deriv_analytic, h_cubic_diophantine⟩, cubic_diophantine_bound_for_helper_fn⟩ := main_result_unconditional_wrapper F p_adic_prime_nonzero x1 one_le_y_x h N ⊤ prime_ideal_div_tools add_order_eq_n_2 hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top one_le_y_x)
  have H := cubic_diophantine_bound_for_helper_fn derivative_extension_analytic hDA h_deriv_analytic h_cubic_diophantine
  dsimp only at H
  obtain ⟨-, phi_map_eq, hT, h_bound_24, h_laurent_eq, h_series_eq⟩ := H
  exact torsion_order_bound_valuation_transcendence_bounds N M p_adic_prime_nonzero _ h_skew_product rfl _ _ _ _ phi_map_eq hT h_bound_24 prime_ideal_div_tools h_laurent_eq h_series_eq
