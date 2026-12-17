module

public import Proofs.galois_l_function_property
public import Proofs.artin_l_function_rh
public import Proofs.dedekind_zeta_artin_conjecture
public import Proofs.dirichlet_series_rh
public import Proofs.completed_dirichlet_factor
public import Proofs.spectral_character_approx_2
public import Proofs.galois_compositum_existence
public import Proofs.decomposition_galois_lift
public import Proofs.euler_product_convergence
public import Proofs.galois_representation_height
public import Proofs.prime_ideal_norm_map
public import Proofs.height_restriction_subfield
public import Proofs.sum_zero_bound
public import Proofs.unramified_frobenius_count

@[expose] public section

namespace spectral_character_approximation

open NumberField

noncomputable section

theorem main_result_spectral_character_approximation_2 (hG : eight_conditions_conjunction) (hH : Hecke_functional_equation_and_growth) (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation) (hR : Artin_from_Hecke)
    (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (analytic_input_data (additive_combinatorics_sieve.arith_frob_density L)) → group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L)) :
    artin_l_function_conjecture_simplified := by
  obtain ⟨hB, h_product_bound_6, h_param_scheme, h_weighted_homog_sum, hMI, h_one_le_mul, -, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := galois_compositum_lift.exists_galois_compositum K L
  obtain ⟨W, _, _, _, ρ', h_one_le_rho_2, hdim⟩ := galois_compositum_lift.lift_representation_to_galois (M := M) hI ρ
  obtain ⟨ι, _, H, ψ, n, h_frobenius_defect_eq⟩ := hB Gal(M/ℚ) W ρ'
  have hχ : ∀ g, def_spectral_character_approximation M ρ g = ∑ i, (n i : ℂ) * induced_character (H i) (ψ i) g := fun g => by
    rw [← h_one_le_rho_2 g, h_frobenius_defect_eq g]
  have hpos : positive_type_character (def_spectral_character_approximation M ρ) := fun θ hθ => by
    have h := h_product_bound_6 Gal(M/ℚ) W ρ' θ hθ
    simp_rw [h_one_le_rho_2] at h
    exact h
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, def_spectral_character_approximation M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← h_one_le_mul Gal(M/ℚ) W ρ']
    simp_rw [h_one_le_rho_2]
  have hE : ∀ D : analytic_input_data (additive_combinatorics_sieve.arith_frob_density M), ∑ σ, D.average_gap 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.average_gap γ σ).re) → ∀ γ : ℝ, positive_definite (D.average_gap γ) :=
    fun D h0 _ γ => D.sum_zero_implies_bound (hQ M ⟨D⟩) (additive_combinatorics_sieve.galois_sum_multiplicative M) h0 γ
  obtain ⟨f, hf, hfz, hfe⟩ := l_function_analytic.scaled_gamma_minus_mu hH hR one_point_weighted_sum_probabilistic_independence_bounds h_poly_identity h_weighted_homog_sum h_param_scheme hMI hE H ψ n _ hχ hpos _ hm
  refine ⟨f, hf, hfz, fun s hs => ?_⟩
  have h := galois_l_function.artin_l_function_euler_product_convergence ρ P hP hs
  rwa [artin_l_indicator_galois_equality (M := M) ρ hs, hfe s hs] at h

theorem main_result_spectral_character_approximation_3 (hG : eight_conditions_conjunction) (hH : Hecke_functional_equation_and_growth) (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation)
    (hR : Artin_from_Hecke) (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (analytic_input_data (additive_combinatorics_sieve.arith_frob_density L)) → group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L)) :
    galois_rep_L_function_property_spectral_character_approximation := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  refine ⟨fun v => galois_l_function.galois_representation_height_one_spectrum ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := main_result_spectral_character_approximation_2 hG hH one_point_weighted_sum_probabilistic_independence_bounds hR h_poly_identity hQ K L V ρ P hP
  exact ⟨f, hf, hfe⟩

theorem main_result_spectral_character_approximation_4 (hG : eight_conditions_conjunction) (hH : Hecke_functional_equation_and_growth) (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation)
    (hR : Artin_from_Hecke) (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (analytic_input_data (additive_combinatorics_sieve.arith_frob_density L)) → group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L)) :
    irreducible_galois_rep_L_function_property := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ _ hirr hnt
  refine ⟨fun v => galois_l_function.galois_representation_height_one_spectrum ρ v, fun P hP => ?_⟩
  obtain ⟨f, hf, -, hfe⟩ := main_result_spectral_character_approximation_2 hG hH one_point_weighted_sum_probabilistic_independence_bounds hR h_poly_identity hQ K L V ρ P hP
  have hinv : ∀ g, ∀ x ∈ ρ.invariants, ρ g x ∈ ρ.invariants := by
    intro g x hx h
    rw [hx g]
    exact hx h
  have h0 : Module.finrank ℂ ρ.invariants = 0 := by
    rcases hirr ρ.invariants hinv with h | h
    · rw [h]
      simp
    · exfalso
      obtain ⟨g, hg⟩ := hnt
      apply hg
      ext x
      have hx : x ∈ ρ.invariants := h ▸ Submodule.mem_top
      exact hx g
  refine ⟨f, hf, fun s hs => ?_⟩
  simpa [h0] using hfe s hs

end

end spectral_character_approximation
