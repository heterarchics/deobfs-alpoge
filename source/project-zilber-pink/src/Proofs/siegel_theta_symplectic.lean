import Proofs.symplectic_reduction
import Proofs.symplectic_vanishing
import Proofs.transfer_operator_bounds
import Proofs.gaussian_sum_zmod_lift_2
import Proofs.gaussian_theta_bounds
import Proofs.homogeneous_poly_matrix_vanishing

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.N
open matrix_quadratic_form_bounds.extended_scheme_height_properties bounded_height_framework.gaussian_theta_transformations Matrix Complex MvPolynomial

theorem positive_sequence_with_symplectic_property_siegel_theta_bound : height_discriminant_degree_bounds.positive_sequence_with_symplectic_property_height_discriminant_degree_bounds fun g => 1 / (truncated_composition_in_kernel g : ℝ) := fun g =>
  ⟨by have := positivity_siegel_theta_bound_2 g; positivity, fun τ hτ => by
    obtain ⟨γ, h⟩ := membership_implies_reduction τ hτ
    obtain ⟨hs, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := valuation_bound_by_inverse h
    exact ⟨γ.1, γ.2, r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hs.1.apply i j] at this), minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩⟩

theorem opaque_function_is_positive (g : ℕ) : 0 < auxiliary_bound_g_squared g := Nat.succ_pos _

theorem fourier_bound_property_holds_for_auxiliary_bound : height_discriminant_degree_bounds.integer_fourier_bound_property auxiliary_bound_g_squared := by
  have h := max_function_satisfies_integer_fourier_bound _ _ symplectic_action_well_definedness_instance positive_sequence_with_symplectic_property_siegel_theta_bound
    (ceiling_of_K_gives_fourier_bound_gaussian_theta_transformations _ theta_spanning_property_conclusion theta_span_submodule_main theta_product_formula_main height_one_spectrum_exists)
    main_result_3
  intro g a b ha hb
  have hr : (truncated_composition_in_kernel g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (positivity_siegel_theta_bound_2 g).ne'
  have hle : max (⌈2 * (((g : ℝ) + 3 * ((g : ℝ) + 1)) / (1 / (truncated_composition_in_kernel g : ℝ)) ^ 2)⌉₊ + 1) 1 ≤ auxiliary_bound_g_squared g :=
    max_le (Nat.succ_le_succ (Nat.ceil_le.2 (le_of_eq (by push_cast; field_simp; ring)))) (opaque_function_is_positive g)
  exact h g a b (hle.trans ha) (hle.trans hb)

theorem homogeneous_polynomial_vanishing_step (g n : ℕ) (hn : n = auxiliary_bound_g_squared g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → ∀ k : ℕ,
    ∀ F, modular_form_transformation_property ((k + 1) * (2 * n) ^ 2) τ F → structure_lt_m (2 * n) (k + 1) τ F := by
  have h := fourier_bound_property_holds_for_auxiliary_bound g
  rw [← hn] at h
  obtain ⟨N₀, rfl⟩ : ∃ N₀, n = N₀ + 1 := ⟨_, hn⟩
  intro τ hτ
  have hle : N₀ + 1 ≤ (2 * (N₀ + 1)) ^ 2 := by nlinarith
  have h1 : ∀ F, modular_form_transformation_property ((2 * (N₀ + 1)) ^ 2) τ F → structure_lt_m (2 * (N₀ + 1)) 1 τ F := fun F hF =>
    homogeneous_poly_span_closed (by rintro _ ⟨u, rfl⟩; exact theta_function_is_degree_one (by omega) hτ u)
      (theta_span_submodule_main g _ τ (by positivity) hτ F hF)
  intro k
  induction k with
  | zero => intro F hF; rw [zero_add, one_mul] at hF; exact h1 F hF
  | succ k ih =>
    intro F hF
    rw [add_mul (k + 1), one_mul] at hF
    refine homogeneous_poly_span_closed ?_ (h _ _ (hle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) hle τ hτ F hF)
    rintro _ ⟨f, f', hf, hf', rfl⟩
    obtain ⟨P, hP, e⟩ := ih f hf
    obtain ⟨Q, hQ, e'⟩ := h1 f' hf'
    exact ⟨P * Q, hP.mul hQ, fun w => by simp [e, e']⟩

theorem theta_function_is_good_family_at_auxiliary_level (g n : ℕ) (en : n = auxiliary_bound_g_squared g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ →
    smooth_theta_and_homogeneous_polynomials.compatible_family_truncated_gauge_approximation (theta_function_gaussian_theta_transformations_3 (2 * n) τ) := by
  have h := homogeneous_polynomial_vanishing_step g n en
  have hn : 0 < n := en ▸ opaque_function_is_positive g
  intro τ hτ
  have hN : 0 < 2 * n := by omega
  have hN' : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd := fun c => riemann_theta_function_differentiable g (2 * n) τ c hτ
  refine ⟨?_, fun z s v boolean_component_weight => ?_, fun w a b => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := main_theorem_gaussian_theta_transformations_7 g (2 * n) τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : upper_triangle_indices g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, tau_deformation_by_basis, theta_function_gaussian_theta_transformations_3] using this
  · have hl := Fintype.linearIndependent_iff.1 (bounded_height_framework.gaussian_theta_transformations.theta_function_gaussian_sum_identities.theta_derivative_linear_independence_theta_function_gaussian_sum_identities g (2 * n) τ z hN ⟨n, rfl⟩ hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← boolean_component_weight]
        congr 1
        ext c
        have e1 : fderiv ℂ (theta_function_gaussian_theta_transformations_3 (2 * n) τ) z v c =
            fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 (2 * n) τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => theta_series_with_shift_gaussian_theta_transformations_3 (2 * n) τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] shift_pair g (2 * n) → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩
  · obtain ⟨P, hP, e⟩ := h τ hτ 7
      (fun x => theta_series_with_shift_gaussian_theta_transformations_3 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x - w) a *
        theta_series_with_shift_gaussian_theta_transformations_3 (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x + w) b)
      ⟨((hd a).comp (by fun_prop)).mul ((hd b).comp (by fun_prop)), fun m x => ⟨by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, theta_shift_invariance_theta_modular_forms_and_root_of_unity hN hτ.1], by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, theta_shift_quadratic_phase hN hτ.1]
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2
        simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        push_cast; ring⟩⟩
    refine ⟨fun x => eval x P, ⟨P, hP, fun _ => rfl⟩, fun z => ?_⟩
    have := e (((2 * n : ℕ) : ℂ)⁻¹ • z)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hN', mul_one, one_smul] at this
    exact this

theorem nonhomogeneous_siegel_main (g N n : ℕ) (hN : 0 < N) (hn : n = ((g + 1) * N ^ 2) ^ g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ →
    ∀ W : (shift_pair g N → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ,
      ∃ F : MvPolynomial (Option (Option (Fin g))) ℂ, F ≠ 0 ∧ F.IsHomogeneous ((g + 1) * n) ∧
        ∀ z, eval (W (theta_function_gaussian_theta_transformations_3 N τ z)) F = 0 := by
  classical
  have quadratic_form_real_part_nonnegativity : 0 < n := by rw [hn]; positivity
  intro τ hτ W
  let d : (Option (Fin g) → Fin (n + 1)) → Option (Option (Fin g)) →₀ ℕ := fun e =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((g + 1) * n - ∑ j, (e j : ℕ)) fun j => e j
  have hdi : Function.Injective d := fun e e' h => funext fun j => Fin.ext (by
    simpa [d] using DFunLike.congr_fun h (some j))
  have total_coeff_degree : ∀ e, (monomial (d e) (1 : ℂ)).IsHomogeneous ((g + 1) * n) := by
    intro e
    refine isHomogeneous_monomial _ ?_
    have hle : ∑ j, (e j : ℕ) ≤ (g + 1) * n := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (e j : ℕ)) n fun j _ => Nat.lt_succ_iff.1 (e j).2
      simpa using this
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel hle
  have hb := homogeneous_poly_span_dim_bound_gaussian_theta_transformations_2 g N ((g + 1) * n) τ hN (by positivity) hτ
  generalize theta_function_gaussian_theta_transformations_3 N τ = φ at hb ⊢
  clear_value d
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ | ∃ G : MvPolynomial (shift_pair g N) ℂ,
    G.IsHomogeneous ((g + 1) * n) ∧ f = fun z => eval (φ z) G} with hV
  let Λ : MvPolynomial (shift_pair g N) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ :=
    { toFun := fun G z => eval (φ z) G
      map_add' := fun G H => funext fun z => by simp
      map_smul' := fun c G => funext fun z => by simp [smul_eval] }
  have hfin : FiniteDimensional ℂ V := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (restrictTotalDegree (shift_pair g N) ℂ ((g + 1) * n)).map Λ) (Submodule.span_le.2 ?_)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_restrictTotalDegree _ _ _).2 hG.totalDegree_le, rfl⟩
  have hmem : ∀ e, (fun z => eval (W (φ z)) (monomial (d e) (1 : ℂ))) ∈ V := by
    intro e
    obtain ⟨P, hP, eisenstein_e2⟩ := smooth_theta_and_homogeneous_polynomials.is_homogeneous_poly_func_comp_linear (total_coeff_degree e) W
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    funext z
    exact eisenstein_e2 (φ z)
  obtain ⟨f, hf⟩ : ∃ f : (Option (Fin g) → Fin (n + 1)) → V,
      ∀ e z, (f e).1 z = eval (W (φ z)) (monomial (d e) (1 : ℂ)) := ⟨fun e => ⟨_, hmem e⟩, fun _ _ => rfl⟩
  have hnl : ¬ LinearIndependent ℂ f := by
    intro hl
    have h1 := hl.fintype_card_le_finrank.trans hb
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] at h1
    have h2 : ((g + 1) * n * N ^ 2) ^ g = n ^ (g + 1) := by
      rw [mul_right_comm, mul_pow, ← hn, pow_succ']
    rw [h2] at h1
    exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero g)))
  obtain ⟨c, hc, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨∑ e, C (c e) * monomial (d e) 1, fun h0 => he₀ ?_,
    IsHomogeneous.sum _ _ _ fun e _ => (total_coeff_degree e).C_mul _, fun z => ?_⟩
  · have := congrArg (fun P : MvPolynomial (Option (Option (Fin g))) ℂ => P.coeff (d e₀)) h0
    simpa [coeff_sum, coeff_monomial, hdi.eq_iff] using this
  · have := congrFun (congrArg Subtype.val hc) z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf,
      Submodule.coe_zero, Pi.zero_apply] at this
    simp only [map_sum, map_mul, eval_C]
    exact this

theorem theta_valuation_trivial_under_divisibility (g N K : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) : ∀ M : ℕ, 0 < M → N * K.factorial ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → smooth_theta_and_homogeneous_polynomials.nonvanishing_existence (theta_function_gaussian_theta_transformations_3 N τ) (jet_extension_exists τ M) K := by
  let m : ℕ → ℕ := fun k => N * (k + 1).factorial
  have hm : ∀ k, 0 < m k := fun k => Nat.mul_pos hN (Nat.factorial_pos _)
  have h := fun k => theta_function_gaussian_sum_identities.homogeneous_poly_vanishing_via_matrix g N (k + 1) hN h2
  intro M hM hd τ hτ k hk G hG boolean_component_weight z
  cases k with
  | zero =>
    have h1 := hG.is_homogeneous_poly_func_smul 0 (theta_function_gaussian_theta_transformations_3 N τ z)
    have h2 := hG.is_homogeneous_poly_func_smul 0 (theta_function_gaussian_theta_transformations_3 N τ (jet_extension_exists τ M 0))
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [← h1, h2, boolean_component_weight]
  | succ k =>
    obtain ⟨P, hP, e⟩ := hG
    obtain ⟨l, hl⟩ : m k ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial hk)).trans hd
    rw [e]
    refine h k τ P hτ hP (fun p q => ?_) z
    have h_last_bound_4 : (l : ℂ) ≠ 0 := by
      rintro h0
      rw [Nat.cast_eq_zero.1 h0] at hl
      omega
    have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hm k).ne'
    have : jet_extension_exists τ M (l • (p, q)) = combined_index_map τ (m k) p q := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
      show (l : ℂ) • (M : ℂ)⁻¹ • shift_vector τ p q = (m k : ℂ)⁻¹ • shift_vector τ p q
      rw [smul_smul, hl]
      congr 1
      push_cast; field_simp
    show eval (theta_function_gaussian_theta_transformations_3 N τ (combined_index_map τ (m k) p q)) P = 0
    rw [← this, ← e]
    exact boolean_component_weight _

theorem symplectic_equivalence_of_matrices (g M : ℕ) (hM : 0 < M) (eval_homogeneous_division_equivalence : factorial_bound_siegel_theta_bound g ∣ M) (τ τ' : triplet_structure g) (hτ : symmetric_positive_definite_imag τ) (hτ' : symmetric_positive_definite_imag τ')
    (log_height_div : theta_proportional_gaussian_theta_transformations_2 M τ τ') :
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, congruent_identity_mod_n (M * 2) γ ∧ τ' = numerator_block γ τ := by
  obtain ⟨n, en⟩ : ∃ n, n = auxiliary_bound_g_squared g := ⟨_, rfl⟩
  have hn : 0 < n := en ▸ opaque_function_is_positive g
  have weighted_monomial_function := theta_function_is_good_family_at_auxiliary_level g n en
  have hN : 0 < 2 * n := by omega
  have hrel := nonhomogeneous_siegel_main g (2 * n) _ hN rfl
  have hden := theta_valuation_trivial_under_divisibility g (2 * n) (height_lower_approx g) hN ⟨n, rfl⟩
  have hmM : 2 * n * (height_lower_approx g).factorial ∣ M := by rw [en]; exact eval_homogeneous_division_equivalence
  have hNM : 2 * n ∣ M := (dvd_mul_right _ _).trans hmM
  have h2 : 2 ∣ M := (dvd_mul_right _ _).trans hNM
  have eK : height_lower_approx g = Fintype.card (shift_pair g (2 * n)) * ((g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g) +
      (g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g + 16 := by
    rw [height_lower_approx, ← en, add_mul, one_mul, two_mul g, pow_add]
    simp
  obtain ⟨R, b, hR⟩ := smooth_theta_and_homogeneous_polynomials.global_affine_equivalence (κ := Option (Fin g)) (weighted_monomial_function τ hτ) (weighted_monomial_function τ' hτ') (jet_extension_exists τ M) (jet_extension_exists τ' M)
    (by simp [add_comm]) (hrel τ hτ) (by omega) (by omega) (by omega) (hden M hM hmM τ hτ) (hden M hM hmM τ' hτ')
    fun a => by
      obtain ⟨s, hs, e⟩ := theta_modular_transformation_proportionality g (2 * n) M τ τ' a.1 a.2 hM hNM hτ.1 hτ'.1 log_height_div
      refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
      show theta_function_gaussian_theta_transformations_3 (2 * n) τ (combined_index_map τ M a.1 a.2) =
        s⁻¹ • theta_function_gaussian_theta_transformations_3 (2 * n) τ' (combined_index_map τ' M a.1 a.2)
      rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hF : ∀ z, theta_proportional_gaussian_theta_transformations_3 2 τ τ' z
      (LinearMap.toMatrix' (R : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) *ᵥ z + b) := by
    intro z
    obtain ⟨s, hs, e⟩ := hR z
    refine ⟨s, hs, funext fun c => ?_⟩
    obtain ⟨c', hc'⟩ := zmod_lift_decomposition hn c
    have := congrFun e c'
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, hc'] at this
    rw [LinearMap.toMatrix'_mulVec]
    exact this
  refine theta_equivalence_implies_symplectic theta_quasi_periodicity_main theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities
    (main_theorem_31 riemann_theta_function_differentiable theta_function_gaussian_sum_identities.theta_nonvanishing_theta_function_gaussian_sum_identities
      theta_function_gaussian_sum_identities.two_congruence_implies_lattice_membership_holds_theta_function_gaussian_sum_identities theta_quasi_periodicity_main quasi_periodicity_implies_exp_form_gaussian_theta_transformations_2)
    g M τ τ' _ b hM h2 hτ hτ' hF fun p q => ?_
  obtain ⟨κ₁, hκ₁, e₁⟩ := hF (combined_index_map τ M p q)
  obtain ⟨κ₂, hκ₂, e₂⟩ := theta_modular_transformation_proportionality g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 log_height_div
  rw [Nat.cast_ofNat]
  refine theta_function_gaussian_sum_identities.two_congruence_implies_lattice_membership_holds_theta_function_gaussian_sum_identities g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
  rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]

end matrix_quadratic_form_bounds.N
