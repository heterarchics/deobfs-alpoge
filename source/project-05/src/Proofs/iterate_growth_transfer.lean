module
public import Proofs.height_bound_degree_split
public import Proofs.commuting_derivations
public import Proofs.bounded_step_existence
public import Proofs.schur_polynomial_transfer
public import Proofs.root_coefficient_bounds
public import Proofs.double_exponential_growth_bounds
public import Proofs.power_series_independence
public import Proofs.derivation_power_series_basis
public import Proofs.specialized_poly_derivative
public import Proofs.aeval_zero_constant
public import Proofs.aeval_option_substitution
public import Proofs.span_nonsingular_submatrix
public import Proofs.iterate_growth_bounds_4
public import Proofs.log_height_derivations_bound
import Proofs.homogeneous_aeval_scaling_2
import Proofs.mv_polynomial_l1_norm_2
import Proofs.poly_representation_theta
import Proofs.height_integrality_etale
public import Proofs.valuation_scalar_invariant
public import Proofs.derivation_restriction
public import Proofs.derivation_height_bound_2
public import Proofs.iterate_height_bound
public import Proofs.number_field_algebraicity

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial derivations_and_power_series_independence

section Helpers

private theorem iterate_fixed_point_lower_bound (w : ℕ → ℕ) (j m : ℕ) : m ≤ (algebraic_independence_bounding.bound_via_function w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

end Helpers

theorem growth_function_transfer_property_derivation_height_main_3 : derivation_height_main.auxiliary_height_bound_no_degree_split_transfer := by
  classical
  intro G G' left_kernel_of_one_minus_eps intro_hypothesis_2 h_lt_two_pow_2 h_extra_hypothesis_4 g k _ _ θ r w_type _ ρ hhom ω homogeneous_submodule_as_span hω hD F _ _ _ z norm_lt_rho hint hns
  have hdc_2 := hD.trivial_index_instantiation
  have h_bounded_3 : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hL : bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.entropy_admissibility G := intro_hypothesis_2 G fun _ => le_rfl
  have h_valuation_norm := hL.norm
  have jacobian_nondegen := hL.etale_composition_result
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [discriminant_log_nonneg_valuation_height_bounds_5 F]
  obtain ⟨o, h_nonvanishing_2, ho⟩ := hint
  set c : F := (z o)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero ho
  set z' : Fin (r + 1) → F := c • z with hz'
  have h_z_prime_eq_one : z' o = 1 := by simp [hz', hc, ho]
  have h_diff : logHeight z = logHeight z' := (logHeight_smul_eq_logHeight z hc0).symm
  have hbc : ω.restricted_log_height_good_points_derivations z = ω.restricted_log_height_good_points_derivations z' := (ω.number_field_valuation_smul_invariant z hc0).symm
  have h_aeval_zero_14 : ∀ i, aeval z' (ρ i) = 0 := by
    intro i
    obtain ⟨e, he⟩ := hhom i
    have h := he.aeval_homogeneous_scaling_aeval_scaling c z
    rw [norm_lt_rho i, mul_zero] at h
    rw [← h]
    congr 1
  have h_n_le_s : ¬ ω.schneider_transcendence_height fun l => algebraMap F (AlgebraicClosure F) (z' l) := by
    intro hs
    apply hns
    have hc' : algebraMap F (AlgebraicClosure F) c ≠ 0 := (map_ne_zero _).mpr hc0
    rw [← ω.valuation_smul_invariant _ hc']
    convert hs using 1
    funext l
    simp [hz']
  obtain ⟨ρ₀, P, h_deriv_nonvanishing, hB₀, h_deriv_bound_7, h_derivative_bound, hP⟩ := exists_specialized_polynomial_with_nonvanishing_derivative hdc_2 F z' o h_z_prime_eq_one
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z'
  set T₀ : Finset (Option (Fin (r + 1))) :=
    (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩ with hT₀
  have none_not_in_t : none ∉ T₀ := by simp [hT₀]
  have o_not_in_t0 : some o ∉ T₀ := by simp [hT₀]
  have h_card_le_r : T₀.card ≤ r := by simp [hT₀, Finset.card_erase_of_mem]
  obtain ⟨j, T, poly_ring, hj, h_index_bound_2, hxs, hbs, term_fceebf, hex⟩ :=
    algebraic_independence_bounding.bounded_step_from_initial h_deriv_nonvanishing (fun i _ => hB₀ i) (algebraic_independence_bounding.sum_of_iterated_terms G)
  set m := (algebraic_independence_bounding.bound_via_function (algebraic_independence_bounding.sum_of_iterated_terms G))^[j] (algebraic_independence_bounding.square_plus_two g)
  have place_log_norm_eq : r + 1 ≤ g := hdc_2.r_plus_one_le_g
  have preservation : algebraic_independence_bounding.square_plus_two g ≤ m := iterate_fixed_point_lower_bound _ _ _
  have hg2 : g + 2 ≤ m := le_trans (by unfold algebraic_independence_bounding.square_plus_two; nlinarith) preservation
  have hgm : g ≤ m := by omega
  have hcard : Fintype.card (Option (Fin (r + 1))) ≤ m := by simp; omega
  obtain ⟨hN1, hN2⟩ := dominance_pair_under_four_step_domination left_kernel_of_one_minus_eps g (finrank ℚ F) j (by omega)
  have sub_mem_span : ∀ i, i ∉ T₀ → i ∉ T := fun i hi h => hi (h_index_bound_2 h)
  have not_bounded_algebraic_dep : ¬ bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G (algebraic_independence_bounding.scaled_triple_apply G m)) fun t : T => x t :=
    fun h => hex (h.mono (by unfold algebraic_independence_bounding.sum_of_iterated_terms; omega))
  have exists_entropy_bound :
      ¬ bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G (max (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) (G (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m)))) fun t : T => x t :=
    fun h => hex (h.mono (by unfold algebraic_independence_bounding.sum_of_iterated_terms; omega))
  rw [h_diff, hbc]
  have h_quarter_nonneg : 0 ≤ (G' g : ℝ) * ω.restricted_log_height_good_points_derivations z' :=
    mul_nonneg (Nat.cast_nonneg _) (ω.height_nonneg_derivation_height_main z')
  rcases T.eq_empty_or_nonempty with hT | hT
  ·
    subst hT
    have hiso := algebraic_independence_bounding.log_height_bound_multivariate jacobian_nondegen hxs
      (fun i => hbs i (Finset.notMem_empty i)) hcard
    have hsub : logHeight z' ≤ logHeight x := logHeight_comp_le some x
    have logHeight_nat_bound : Fintype.card (Option (Fin (r + 1))) * G m * finrank ℚ F ≤
        bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G' g (finrank ℚ F) := by
      refine le_trans ?_ hN2
      simp only [Fintype.card_option, Fintype.card_fin]
      gcongr
      omega
    calc logHeight z' ≤ logHeight x := hsub
      _ ≤ (Fintype.card (Option (Fin (r + 1))) * G m : ℕ) * (finrank ℚ F : ℝ) := hiso
      _ ≤ (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G' g (finrank ℚ F) : ℝ) := by exact_mod_cast logHeight_nat_bound
      _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hdisc
      _ ≤ _ := le_add_of_nonneg_left h_quarter_nonneg
  obtain ⟨w, hw0, h_w_mem_t, hw⟩ := exists_power_series_satisfying_relations T poly_ring x hxs
  have wt_eq_prod_formula : w none = algebraMap F (MvPowerSeries T F) (x none) := by
    have h := aeval_zero_implies_constant (P.map (algebraMap ℤ F)) (w none) ?_ ?_
    · rwa [hw0] at h
    · have h0 := hw none (sub_mem_span none none_not_in_t)
      rw [term_fceebf none none_not_in_t, h_derivative_bound, ← Polynomial.aeval_algHom_apply, aeval_X] at h0
      rw [Polynomial.aeval_map_algebraMap]
      exact h0
    · have key : (P.map (algebraMap ℤ F)).derivative.eval (algebraMap k F θ) =
          algebraMap k F ((P.map (Int.castRingHom k)).derivative.eval θ) := by
        rw [Polynomial.derivative_map, Polynomial.derivative_map, Polynomial.eval_map,
          Polynomial.eval_map, Polynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      rw [hw0]
      exact key ▸ (map_ne_zero _).mpr hP
  have hwo : w (some o) = 1 := by
    have h0 := hw (some o) (sub_mem_span _ o_not_in_t0)
    rw [term_fceebf _ o_not_in_t0, h_deriv_bound_7, map_sub, aeval_X, map_one, sub_eq_zero] at h0
    exact h0
  obtain ⟨hspec, spectral_independence, hind⟩ := power_series_algebraic_independence_derivations_and_power_series_independence T poly_ring x w hw0 h_w_mem_t hw
  have h_extra_14 : algebraMap _ (FractionRing (MvPowerSeries T F)) (w none) =
      algebraMap k (FractionRing (MvPowerSeries T F)) θ := by
    rw [wt_eq_prod_formula]
    change algebraMap _ _ (algebraMap F _ (algebraMap k F θ)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (algebraMap F (FractionRing (MvPowerSeries T F))).injective
  have hnew : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
      aeval x h ≠ 0 := by
    intro h hh kernel_nonzero
    refine algebraic_independence_bounding.schur_polynomial_nonvanishing_transfer h_valuation_norm jacobian_nondegen h_lt_two_pow_2 hxs
      (fun i hi => (hbs i hi).mono (algebraic_independence_bounding.tower_double_exponential_lower_bound m)) (hcard.trans (algebraic_independence_bounding.tower_double_exponential_lower_bound m)) _
      hspec ?_ ?_ exists_entropy_bound h hh ?_
    · convert spectral_independence <;> exact Subsingleton.elim _ _
    · convert hind; exact Subsingleton.elim _ _
    · convert kernel_nonzero <;> exact Subsingleton.elim _ _
  have hgen : ∀ i, algebraMap _ (FractionRing (MvPowerSeries T F)) (w i) ∈
      IntermediateField.adjoin k
        (Set.range fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l))) := by
    rintro (_ | l)
    · rw [h_extra_14]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  obtain ⟨Z, e, ν, h_ev_and_height_bound, h_e_on_witt_generators, h_z_eq_eval⟩ :=
    power_series_derivations_realization (k := k) T poly_ring x hxs w hw0 h_w_mem_t hw some o hwo hgen
  have rho_negative : ∀ i, aeval Z.ξ (ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, h_q_norm_lt_rho⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [aeval_option_elimination θ q x rfl, h_q_norm_lt_rho]
      exact h_aeval_zero_14 i
    have h_w_nonneg : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) q = 0 := by
      by_contra kernel_nonzero
      exact hnew q (hq.mono (hgm.trans (algebraic_independence_bounding.tower_double_exponential_lower_bound m))) kernel_nonzero hx0
    apply (map_eq_zero_iff e (RingHom.injective e.toRingHom)).mp
    calc e (aeval Z.ξ (ρ i))
        = aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w (some l)))
            (main_theorem_41 θ q) := by
          rw [comp_aeval_apply, h_q_norm_lt_rho]
          exact congrArg (fun y => aeval y (ρ i)) (funext h_e_on_witt_generators)
      _ = 0 := by
          refine (aeval_option_elimination θ q
            (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h_extra_14).symm.trans ?_
          convert h_w_nonneg <;> exact Subsingleton.elim _ _
  have morphism_evaluation_at_points : ω.base_point_condition Z.o Z.ξ := ⟨by rw [h_ev_and_height_bound]; exact h_nonvanishing_2, Z.one, rho_negative⟩
  have h_deformation := ω.derivation_span_is_full homogeneous_submodule_as_span Z morphism_evaluation_at_points
  obtain ⟨I₀, hI₀⟩ := exists_nonvanishing_2x2_minor _ h_deformation
  by_cases halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.cross_product_symmetry (fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) I / Z.cross_product_symmetry (fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) I₀))
      (Z.ξ l)
  · have h1 := derivation_height_main.log_height_bound_via_derivations h_bounded_3 hL h_extra_hypothesis_4 ω hD z' o h_z_prime_eq_one h_nonvanishing_2 T poly_ring x hxs m
      hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 h_w_mem_t hw wt_eq_prod_formula Z e ν
      h_ev_and_height_bound h_e_on_witt_generators h_z_eq_eval rho_negative I₀ hI₀ hnew halg not_bounded_algebraic_dep
    have eventually_near_zero_2 : (degree_bound_formula_derivation_height_main G m : ℝ) ≤ G' g := by exact_mod_cast iterate_bound_by_G_prime left_kernel_of_one_minus_eps g j (by omega)
    refine h1.trans (add_le_add (mul_le_mul_of_nonneg_right eventually_near_zero_2 (ω.height_nonneg_derivation_height_main z'))
      (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    exact_mod_cast hN1
  · exact absurd (gluing_data_structure_derivation_height_main.number_field_algebraicity_result main_theorem_placeholder_derivations_and_power_series_independence ω hω hdc_2 z' o h_z_prime_eq_one h_nonvanishing_2 T poly_ring x
      hxs m hbs hcard hgm some none (fun _ => rfl) rfl Option.eq_none_or_eq_some w hw0 h_w_mem_t hw wt_eq_prod_formula
      Z e ν h_ev_and_height_bound h_e_on_witt_generators h_z_eq_eval rho_negative I₀ hI₀ hnew halg) h_n_le_s

end valuation_height_bounds_4.derivation_height_main
