module
public import Proofs.trivial_index_gluing
public import Proofs.iterate_height_bound
public import Proofs.height_finite_place_bounds_2
public import Proofs.fractional_linear_bounds_2
public import Proofs.height_bound_degree_split
public import Proofs.derivation_basis_jacobian
public import Proofs.double_exponential_growth_bounds
public import Proofs.jacobian_adjugate_degree_bound
public import Proofs.derivation_constant_coeff
public import Proofs.schmidt_bunnell_jacobian
public import Proofs.schmidt_subspace_height_2
public import Proofs.archimedean_height_bounds_2
public import Proofs.alg_hom_evaluation
public import Proofs.fractional_linear_bounds
public import Proofs.multiplicative_height_bounds
import Proofs.poly_representation_theta

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial derivations_and_power_series_independence

private theorem constant_coeff_aeval_commutes_derivation_height_main {R S σ τ : Type} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (u : σ → MvPowerSeries τ S) (p : MvPolynomial σ R) :
    MvPowerSeries.constantCoeff (aeval u p) =
      aeval (fun l => MvPowerSeries.constantCoeff (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem log_height_bound_via_derivations {G : ℕ → ℕ} (h_bounded_3 : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G)
    (intro_hypothesis_2 : bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.entropy_admissibility G) (h_extra_hypothesis_4 : bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G))
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {w_type : Type} [Fintype w_type]
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k}
    (ω : gluing_data_structure_derivation_height_main ρ) (hD : derivation_height_main.bounded_complexity_condition_derivation_height_main g θ ρ ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (h_cross_block : z o = 1) (ho : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) (m : ℕ)
    (hm : ∀ i ∉ T, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure m (poly_ring i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (n_dim : ι) (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l) (linear_term_eq : x n_dim = algebraMap k F θ)
    (hcov : ∀ i, i = n_dim ∨ ∃ l, i = witt_index_inr_inr_inr_inl l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (poly_ring i) = 0) (wt_eq_prod_formula : w n_dim = algebraMap F (MvPowerSeries T F) (x n_dim))
    (Z : number_field_data_structure_derivations_and_power_series_independence k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_ev_and_height_bound : Z.o = o) (h_e_on_witt_generators : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (witt_index_inr_inr_inr_inl l)))
    (h_z_eq_eval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (rho_negative : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.cross_product_symmetry (fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure (algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (halg : (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.cross_product_symmetry (fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) I /
        Z.cross_product_symmetry (fun a i => Z.submodule_x ω.trivial_index_instantiation a (Z.D i)) I₀)) (Z.ξ l)))
    (exists_orthogonal_nilpotent_element : ¬ bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence (G (algebraic_independence_bounding.scaled_triple_apply G m)) fun t : T => x t) :
    logHeight z ≤ degree_bound_formula_derivation_height_main G m * ω.restricted_log_height_good_points_derivations z +
      algebraic_independence_bounding.combined_bound_extension_existence_and_growth_bounds G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G) m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have house_zero_eq_zero_house_function_and_theta_polynomials : aeval (fun l => w (witt_index_inr_inr_inr_inl l)) (ρ i) = 0 := by
      apply IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
      rw [← derivations_and_power_series_independence.schmidt_bunnell_jacobian.alg_hom_commutes_with_aeval_schmidt_bunnell_jacobian Z e (fun l => w (witt_index_inr_inr_inr_inl l)) h_e_on_witt_generators,
        rho_negative, map_zero, map_zero]
    have h := congrArg MvPowerSeries.constantCoeff house_zero_eq_zero_house_function_and_theta_polynomials
    rw [constant_coeff_aeval_commutes_derivation_height_main, map_zero] at h
    simpa only [hw0, hxc] using h
  have hr : r + 1 ≤ m := hD.trivial_index_instantiation.r_plus_one_le_g.trans hgm
  have h_remainder_13 : ω.g ≤ m := hD.trivial_index_instantiation.omega_g_le_g.trans hgm
  have hm1 : 1 ≤ m := by omega
  have hn : Z.n ≤ m := by
    have h_card_congr := Fintype.card_congr ν
    simp only [Fintype.card_fin, Fintype.card_coe] at h_card_congr
    have := Finset.card_le_univ T
    omega
  obtain ⟨schmidt_subspace_conditions, N, -, hN, h_nonneg_expr, hDN⟩ :=
    derivations_and_power_series_independence.schmidt_bunnell_jacobian.jacobi_analytic_dependence_degree_bound T poly_ring x hx m hm hcard w h_w_mem_t hw
  obtain ⟨P, hP, hPe, hPx⟩ := derivations_and_power_series_independence.schmidt_bunnell_jacobian.main_approximation_theorem_schmidt_bunnell_jacobian ω.trivial_index_instantiation hD.trivial_index_instantiation z o T x m hcard hgm witt_index_inr_inr_inr_inl n_dim
    hxc linear_term_eq w hw0 wt_eq_prod_formula Z e ν h_ev_and_height_bound h_e_on_witt_generators h_z_eq_eval schmidt_subspace_conditions N hN hDN
  set Φ := derivations_and_power_series_independence.schmidt_bunnell_jacobian.wronskian_determinant_schmidt_bunnell_jacobian ω.trivial_index_instantiation z o (derivations_and_power_series_independence.schmidt_bunnell_jacobian.pderiv_constant_coeff w) witt_index_inr_inr_inr_inl ν with hΦ
  have h_aeval_ne_zero_2 : aeval w schmidt_subspace_conditions ≠ 0 := fun h => h_nonneg_expr (by
    rw [← derivations_and_power_series_independence.schmidt_bunnell_jacobian.aeval_constant_coeff_commutes_schmidt_bunnell_jacobian x w hw0, h, map_zero])
  have sup_tangent_det_pos : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    refine mul_ne_zero ((map_ne_zero_iff e (RingHom.injective e.toRingHom)).2 hI₀)
      (pow_ne_zero _ ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries T F) _)).2 h_aeval_ne_zero_2
  have hP₀ : aeval x (P I₀) ≠ 0 :=
    hnew (P I₀) (hP I₀) (by rwa [← MvPolynomial.aeval_algebraMap_apply] at sup_tangent_det_pos)
  have frac_ring_lift : Φ I₀ ≠ 0 := fun h => hP₀ (by rw [hPx I₀, h, mul_zero])
  have hfP : logHeight (fun I => aeval x (P I)) = logHeight Φ := by
    have : (fun I => aeval x (P I)) = aeval x schmidt_subspace_conditions ^ Z.n • Φ := by
      funext I
      rw [hPx I, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ h_nonneg_expr)]
  have h_bound_property : Fintype.card (Fin Z.n → Fin ω.g) ≤ algebraic_independence_bounding.tower_double_exponential_extension_existence_and_growth_bounds m := by
    simpa [Fintype.card_fun] using derivations_and_power_series_independence.schmidt_bunnell_jacobian.power_bounded_by_double_exponential h_remainder_13 hn
  have hypothesis_name := fun l => derivations_and_power_series_independence.schmidt_bunnell_jacobian.schmidt_subspace_log_height_bound h_bounded_3 intro_hypothesis_2 ω.trivial_index_instantiation z T poly_ring x hx m hm
    hcard witt_index_inr_inr_inr_inl hxc w hw0 h_w_mem_t hw Z e h_e_on_witt_generators I₀ h_bound_property schmidt_subspace_conditions h_nonneg_expr P hP hPe hI₀ hP₀ halg exists_orthogonal_nilpotent_element l
  obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hD.trivial_index_instantiation.exists_nonzero_poly_vanishing_at_theta
  have hθ : logHeight₁ (algebraMap k F θ) ≤ 2 * ((m : ℝ) + 1) * finrank ℚ F := by
    have h_log_height_bound_4 : logHeight₁ (algebraMap k F θ) ≤ 2 * (g + 1) * finrank ℚ F := by
      refine derivations_and_power_series_independence.schmidt_bunnell_jacobian.algebraic_element_log_height_bound μ hμ0 mu_factor _ ?_
      have := MvPolynomial.aeval_algebraMap_apply F (fun _ : Unit => θ) μ
      simp only [Function.comp_def] at this
      rw [this, poly_vanishing_at_theta, map_zero]
    have h_kernel_membership : (g : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hgm 1
    have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
    nlinarith
  have hframe := valuation_height_bounds_4.derivation_height_main.schmidt_bunnell_jacobian.schmidt_bunnell_main_bound h_extra_hypothesis_4 ω hD z o h_cross_block ho hz T poly_ring x hx m hm hcard
    hgm witt_index_inr_inr_inr_inl n_dim hxc linear_term_eq hcov (derivations_and_power_series_independence.schmidt_bunnell_jacobian.pderiv_constant_coeff w)
    (derivations_and_power_series_independence.schmidt_bunnell_jacobian.pderiv_cc_of_linear_series x w h_w_mem_t)
    (fun s i hi => derivations_and_power_series_independence.schmidt_bunnell_jacobian.derivative_vanishing_sum poly_ring x w hw0 hw s i hi)
    (derivations_and_power_series_independence.schmidt_bunnell_jacobian.number_field_jacobian_condition z o h_cross_block x witt_index_inr_inr_inr_inl hxc w hw0 Z e h_e_on_witt_generators rho_negative) ν I₀ frac_ring_lift exists_orthogonal_nilpotent_element
  have hdisc : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by linarith [discriminant_log_nonneg_valuation_height_bounds_5 F]
  have hsum :
      ∑ l, logHeight₁ (z l) ≤ m * (algebraic_independence_bounding.iterated_triple_apply G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
    calc ∑ l, logHeight₁ (z l)
        ≤ ∑ _l : Fin (r + 1), ((algebraic_independence_bounding.iterated_triple_apply G m + 1) * (logHeight Φ + 2 * finrank ℚ F) : ℝ) :=
          Finset.sum_le_sum fun l _ => by rw [← hfP]; exact hypothesis_name l
      _ = (r + 1) * ((algebraic_independence_bounding.iterated_triple_apply G m + 1) * (logHeight Φ + 2 * finrank ℚ F)) := by simp
      _ ≤ _ := by
          rw [← mul_assoc]
          have hr' : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr
          have : (0 : ℝ) ≤ (algebraic_independence_bounding.iterated_triple_apply G m + 1) * (logHeight Φ + 2 * finrank ℚ F) := by
            positivity
          push_cast at hr'
          nlinarith
  simpa only [algebraic_independence_bounding.combined_bound_extension_existence_and_growth_bounds, degree_bound_formula_derivation_height_main] using valuation_height_bounds_4.derivation_height_main.schmidt_bunnell_jacobian.hz_bound_by_D
    (R := algebraic_independence_bounding.iterated_triple_apply G m) (C := bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G (algebraic_independence_bounding.scaled_triple_apply G m) (finrank ℚ F)) (d := finrank ℚ F)
    hm1 hdisc (logHeight_nonneg _) (ω.height_nonneg_derivation_height_main z)
    (bounded_height_framework.V.homogeneous_aeval_and_localization.log_height_le_sum_log_height_one_height_bounds_valuations z) hsum hθ
    (by simpa only [algebraic_independence_bounding.scaled_triple_apply, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using hframe)

end valuation_height_bounds_4.derivation_height_main
