module
public import Proofs.expanding_poly_annihilation
public import Proofs.aeval_nonvanishing
public import Proofs.schmidt_subspace_height
public import Proofs.ring_hom_evaluation
public import Proofs.nonsingular_jacobian_lift
public import Proofs.shifted_var_independence
public import Proofs.derivation_basis_jacobian
import Proofs.height_integrality_etale

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem g_dominates_identity_bounded_complexity_framework {G : ℕ → ℕ} (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h_bounded_3.2 b)

private theorem g_le_iterated_g {G : ℕ → ℕ} (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) (m : ℕ) : G m ≤ algebraic_independence_bounding.iterated_triple_apply G m := by
  have h : m ≤ algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m :=
    (Nat.le_add_right m 2).trans (Nat.le_self_pow (by positivity) _)
  exact h_bounded_3.1 (h.trans ((g_dominates_identity_bounded_complexity_framework h_bounded_3 _).trans (g_dominates_identity_bounded_complexity_framework h_bounded_3 _)))

private theorem constant_coeff_aeval_commutes_schmidt_bunnell_jacobian {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

private theorem aeval_algebra_map_commutes {ι R K : Type} [CommRing R] [Algebra ℤ R] [CommRing K]
    [Algebra R K] (w : ι → R) (p : MvPolynomial ι ℤ) :
    aeval (fun i => algebraMap R K (w i)) p = algebraMap R K (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem schmidt_subspace_log_height_bound {G : ℕ → ℕ} (h_bounded_3 : good_function_structure_probabilistic_independence_bounds G) (intro_hypothesis_2 : size_bound_class.entropy_admissibility G) {k : Type}
    [Field k] [NumberField k] {r : ℕ} {w_type : Type} {ρ : w_type → MvPolynomial (Fin (r + 1)) k}
    (ω : gluing_data ρ) {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    {ι : Type} [Fintype ι] (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (m : ℕ) (hm : ∀ i ∉ T, bounded_height_number_field_structure m (poly_ring i)) (hcard : Fintype.card ι ≤ m)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (Z : number_field_data_structure_derivations_and_power_series_independence k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l))) (I₀ : Fin Z.n → Fin ω.g)
    (h_bound_property : Fintype.card (Fin Z.n → Fin ω.g) ≤ algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) (schmidt_subspace_conditions : MvPolynomial ι ℤ)
    (h_analytic_5 : aeval x schmidt_subspace_conditions ≠ 0) (P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ)
    (hP : ∀ I, bounded_height_number_field_structure (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) (P I))
    (hPe : ∀ I, e (Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) I) *
      algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w schmidt_subspace_conditions) ^ Z.n =
        algebraMap _ _ (aeval w (P I)))
    (hI₀ : Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) I₀ ≠ 0) (hP₀ : aeval x (P I₀) ≠ 0)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) I / Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) I₀))
        (Z.ξ l))
    (exists_orthogonal_nilpotent_element : ¬ bounded_algebraic_dependence (G (algebraic_independence_bounding.scaled_triple_apply G m)) fun t : T => x t) (l : Fin (r + 1)) :
    logHeight₁ (z l) ≤
      (algebraic_independence_bounding.iterated_triple_apply G m + 1) * (logHeight (fun I => aeval x (P I)) + 2 * finrank ℚ F) := by
  classical
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (R := F) (RingHom.injective _)
  have h_intro_var_38 := intro_hypothesis_2.bounded_degree_polynomial_representation_height_integrality_etale_results
  have h_intro_ctx := intro_hypothesis_2.dependent
  have h_valuation_norm := intro_hypothesis_2.norm
  have jacobian_nondegenerate := intro_hypothesis_2.etale_composition_result
  set M := Z.cross_product_symmetry (fun a i => Z.submodule_x ω a (Z.D i)) with hM
  set W : ι → FractionRing (MvPowerSeries T F) := fun i => algebraMap _ _ (w i) with h_span
  have hWp := fun p : MvPolynomial ι ℤ =>
    aeval_algebra_map_commutes (K := FractionRing (MvPowerSeries T F)) w p
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hD : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w schmidt_subspace_conditions) ≠ 0 := by
    refine (map_ne_zero_iff _ hinj).2 fun h => h_analytic_5 ?_
    rw [← constant_coeff_aeval_commutes_schmidt_bunnell_jacobian x w hw0, h, map_zero]
  have he : Function.Injective e := e.toRingHom.injective
  set a : (Fin Z.n → Fin ω.g) → FractionRing (MvPowerSeries T F) := fun I =>
    algebraMap _ _ (aeval w (P I)) / algebraMap _ _ (aeval w (P I₀)) with ha_def
  have eval_nonzero_4 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    exact mul_ne_zero ((map_ne_zero_iff _ he).2 hI₀) (pow_ne_zero _ hD)
  have haM : ∀ I, a I = e (M I / M I₀) := fun I => by
    simp only [ha_def, ← hPe, map_div₀]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hD)
  have ha : ∀ I, bounded_rational_expression (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) W (a I) := fun I =>
    ⟨P I, P I₀, hP I, hP I₀, fun h => eval_nonzero_4 ((hWp _).symm.trans h),
      ((congrArg (· * a I) (hWp (P I₀))).trans (mul_div_cancel₀ _ eval_nonzero_4)).trans (hWp (P I)).symm⟩
  let E : alg_indep_data_algebraic_independence_bounding :=
    { K := FractionRing (MvPowerSeries T F), τ := T, y := fun t => W t,
      indep := by
        convert algebraic_independence_shifted_vars (T := T) (F := F) (fun t => x t) using 1
        all_goals first
          | exact Subsingleton.elim _ _
          | (funext t; simp only [h_span, h_w_mem_t]) }
  have power_ineq_hy1 : ∀ l, bounded_dependence_with_constant (G m) E.y (W l) :=
    jacobian_nondegenerate m ι (FractionRing (MvPowerSeries T F)) T poly_ring W hcard hm (by
      convert nonsingular_jacobian_power_series_lift T poly_ring x hx w hw0 hw using 1
      exact Subsingleton.elim _ _)
  have h_yh : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (W (witt_index_inr_inr_inr_inl l)) := by
    let φ := e.toRingHom.toRatAlgHom
    have is_unit_preserved_under_ring_map : (IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).map φ =
        IntermediateField.adjoin ℚ (Set.range a) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      congr 2
      funext I
      exact (haM I).symm
    have h := (halg l).ringHom_of_comp_eq
      ((IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).equivMap φ) e
      (AlgEquiv.injective _) (RingHom.ext fun _ => rfl)
    rw [is_unit_preserved_under_ring_map, h_e_on_witt_generators l] at h
    exact h
  have hτ : Fintype.card E.τ ≤ m :=
    (Fintype.card_le_of_injective (Subtype.val : T → ι) Subtype.val_injective).trans hcard
  obtain ⟨L, A, hL, hA, hlead, hrel⟩ :=
    existence_of_polynomial_annihilation h_bounded_3 h_intro_var_38 h_intro_ctx E W m hτ power_ineq_hy1 h_bound_property a ha (W (witt_index_inr_inr_inr_inl l)) (power_ineq_hy1 (witt_index_inr_inr_inr_inl l)) h_yh
  have hspec := power_series_fraction_ring_evaluation w x hw0 P (P I₀) hP₀
  have h_aeval_ne_zero_7 : aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A (Fin.last L)) ≠ 0 :=
    aeval_nonvanishing_transfer h_bounded_3 h_valuation_norm E W Subtype.val rfl a m
      (fun j => bounded_dependence_with_constant.mono (g_le_iterated_g h_bounded_3 m) (power_ineq_hy1 j))
      (fun j => in_set_iterate_2 h_bounded_3 h_intro_var_38 E W m power_ineq_hy1 a ha j)
      (A (Fin.last L)) (hA _) hlead x _ hspec exists_orthogonal_nilpotent_element
  have h_aeval_sum_zero : ∑ j, aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A j) * z l ^ (j : ℕ) = 0 := by
    let R : MvPolynomial (ι ⊕ (Fin Z.n → Fin ω.g)) ℤ :=
      ∑ j, rename Sum.inr (A j) * X (Sum.inl (witt_index_inr_inr_inr_inl l)) ^ (j : ℕ)
    have h2 := hspec R (by
      simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
        Sum.elim_comp_inr]
      exact hrel)
    simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
      Sum.elim_comp_inr] at h2
    rw [← hxc]
    exact h2
  have bounded_integral_power_and_root := schmidt_subspace_bounding_height A hA (fun I => aeval x (P I)) I₀ hP₀ (z l) h_aeval_ne_zero_7 h_aeval_sum_zero
  have hh := logHeight_nonneg (fun I => aeval x (P I))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have nonvanishing_log_representation : Real.log ((L : ℝ) + 1) ≤ algebraic_independence_bounding.iterated_triple_apply G m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 1 by positivity)
    have hL' : (L : ℝ) ≤ algebraic_independence_bounding.iterated_triple_apply G m := by exact_mod_cast hL
    linarith
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hS : (0 : ℝ) ≤ algebraic_independence_bounding.iterated_triple_apply G m := Nat.cast_nonneg _
  have h1 : (finrank ℚ F : ℝ) * Real.log (L + 1) ≤ finrank ℚ F * algebraic_independence_bounding.iterated_triple_apply G m :=
    mul_le_mul_of_nonneg_left nonvanishing_log_representation hd
  have h2 : (algebraic_independence_bounding.iterated_triple_apply G m : ℝ) * finrank ℚ F * Real.log 2 ≤ algebraic_independence_bounding.iterated_triple_apply G m * finrank ℚ F :=
    mul_le_of_le_one_right (mul_nonneg hS hd) h_log_two_nonneg
  nlinarith

end valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
