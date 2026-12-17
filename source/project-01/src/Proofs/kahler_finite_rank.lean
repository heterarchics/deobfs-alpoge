module
public import Proofs.valuation_extension_complex

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open _root_.bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds _root_.bounded_height_framework_2.gaussian_theta_transformations.Dual _root_.bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems NumberField Module

namespace kahler_diff_finrank

theorem finrank_omega_eq_g {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (hB : dual_kaehler_jacobian_transcendence) {T : Fin g → F} (hT : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L T) : finrank F Ω[F⁄L] = g := by
  obtain ⟨-, hind, scaled_transcendence_basis⟩ := hB L F g T
  obtain ⟨-, -, D, hD⟩ := scaled_transcendence_basis hT
  have hli : LinearIndependent F fun j => KaehlerDifferential.D L F (T j) := by
    by_contra h
    apply hind.1 hT.1
    rw [eval_2, (exteriorPower.ιMulti F g).map_linearDependent _ h, smul_zero]
  have homogeneous_submodule_as_span : ⊤ ≤ Submodule.span F (Set.range fun j => KaehlerDifferential.D L F (T j)) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [hD f]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk hli homogeneous_submodule_as_span), Fintype.card_fin]

end kahler_diff_finrank

public theorem main_implication_chain_result_valuation_extension_main_theorems :
    verification_structure_A → equivariance_preserving → dual_extension_main_theorem → zero_dimensional_algebra_ring_homomorphism → height_bound_via_coefficients → polynomial_growth_condition_valuation_extension_main_theorems := by
  intro k hI hD morphism_evaluation_at_points hL c hc K _ A S hS m hm H hH
  have group_convolution_form : m.canonical_kahler_generator K A.function_field_adjoin =
      eval_2 K (m.coeff : A.function_field_adjoin) fun j => (m.coord j : _) := rfl
  have hx := ((k.dual_module_height_product_formula_statement K A.function_field_adjoin A.dim).1 m).1
  have hrank : finrank A.function_field_adjoin Ω[A.function_field_adjoin⁄K] = A.dim :=
    kahler_diff_finrank.finrank_omega_eq_g k.dual_frame_determinant_characterization_dual_height_bound_instances hx
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  suffices h : height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set K (𝓞 K) (m.canonical_kahler_generator K A.function_field_adjoin)) (H +
      ((A.dim * ((c A.dim (finrank ℚ K) + 7) * c A.dim (finrank ℚ K)) : ℕ) : ℝ) *
        (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)) by
    refine ⟨h, fun 𝒩 hN => ?_⟩
    rwa [k.polarization_data_result K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim hrank]
  by_cases h0 : A.dim = 0
  · obtain ⟨ψ, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hcov, hB⟩ := morphism_evaluation_at_points K A m hm h0
    refine hL K A.function_field_adjoin dual_algebraic_closure_Q (algebraMap K dual_algebraic_closure_Q) ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat A.dim m 1 H _ one_ne_zero hcov
      (fun c hc s => by simpa using hB c hc s) hH (by simp [h0])
  obtain ⟨_, L, _, W, ι, _, _, G, δ, n, ⟨𝒞⟩, hcard, nonvanishing_log_representation⟩ := hc K A S hS h0
  obtain ⟨F, _, _, ψ, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hcov, pred_trace⟩ := hI K A m hm h0
  have hdesc := fun s =>
    hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.function_field_adjoin) _ F ψ s nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hx pred_trace
  have tower_degree_lower_bound : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  refine hL K A.function_field_adjoin F (algebraMap K dual_algebraic_closure_Q) ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat A.dim m
    (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _
    (pow_ne_zero _ (mul_ne_zero tower_degree_lower_bound (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by simpa [group_convolution_form, Function.comp_def] using hdesc s c (group_convolution_form ▸ hc)) hH ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 𝒞.ne
  have hd : ((discr L).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 tower_degree_lower_bound
  have ha := (le_max_left _ _).trans nonvanishing_log_representation
  have hb := (le_max_right _ _).trans nonvanishing_log_representation
  have hk : ((Fintype.card ι * δ + 6 : ℕ) : ℝ) ≤ c A.dim (finrank ℚ K) + 6 := by
    exact_mod_cast Nat.add_le_add_right hcard 6
  have h1 := mul_le_mul hk ha (Real.log_natCast_nonneg n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul hd (pow_ne_zero _ hn),
    Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
  have key := mul_le_mul_of_nonneg_left (add_le_add hb h1) (Nat.cast_nonneg (α := ℝ) A.dim)
  push_cast at key ⊢
  linear_combination key

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
