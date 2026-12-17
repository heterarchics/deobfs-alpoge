module

public import Proofs.galois_l_function_property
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

@[expose] public section

namespace spectral_character_approximation

open NumberField

noncomputable section

theorem artin_l_indicator_galois_equality {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] [IsGalois ℚ M] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) {s : ℂ} (hs : 1 < s.re) :
    L_function_series (rep_character_value ρ) s = L_function_series (K := ℚ) (def_spectral_character_approximation M ρ) s := by
  unfold def_spectral_character_approximation
  rw [galois_l_function.artin_l_function_galois_invariance _ hs]
  unfold L_function_series height_one_spectrum_term
  congr 1
  funext vj
  rw [galois_l_function.height_restriction_normal_subfield (rep_character_value ρ) vj.1 (vj.2 + 1) (by omega)]

theorem main_result_composite_spectral_character_approximation (hG : eight_conditions_conjunction) (hH : Hecke_functional_equation_and_growth) (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation)
    (hR : Artin_from_Hecke) (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half) : artin_l_function_conjecture_full_spectral_character_approximation := by
  obtain ⟨hB, -, -, h_weighted_homog_sum, hMI, h_one_le_mul, hInv, hI⟩ := hG
  intro K L _ _ _ _ _ _ V _ _ _ ρ P hP
  obtain ⟨M, _, _, _, _, _, _, _⟩ := galois_compositum_lift.exists_galois_compositum K L
  obtain ⟨W, _, _, _, ρ', h_one_le_rho_2, hdim⟩ := galois_compositum_lift.lift_representation_to_galois (M := M) hI ρ
  have hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, def_spectral_character_approximation M ρ g =
      (Module.finrank ℂ ρ.invariants : ℂ) := by
    rw [← hdim, ← h_one_le_mul Gal(M/ℚ) W ρ']
    simp_rw [h_one_le_rho_2]
  have hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ satisfies_system is_norm_on_R2 : ℕ,
      (def_spectral_character_approximation M ρ 1 + def_spectral_character_approximation M ρ τ) / 2 = satisfies_system ∧
      (def_spectral_character_approximation M ρ 1 - def_spectral_character_approximation M ρ τ) / 2 = is_norm_on_R2 ∧ Module.finrank ℂ ρ.invariants ≤ satisfies_system := by
    intro τ hτ
    obtain ⟨a, b, h1, h2, h3⟩ := hInv Gal(M/ℚ) W ρ' τ hτ
    refine ⟨a, b, ?_, ?_, hdim ▸ h3⟩
    · rw [← h_one_le_rho_2, ← h_one_le_rho_2, h1, h2]
      ring
    · rw [← h_one_le_rho_2, ← h_one_le_rho_2, h1, h2]
      ring
  by_cases h1 : Module.finrank ℂ V = 1
  · obtain ⟨ψ, hψ⟩ := galois_compositum_lift.one_dim_rep_as_character (M := M) ρ h1
    obtain ⟨f, g, hf, hg, hg0, h_cond, hfz, hfe, hg1⟩ :=
      l_function_analytic.gamma_support_indicator hH hR one_point_weighted_sum_probabilistic_independence_bounds h_poly_identity h_weighted_homog_sum hMI (ι := Unit) (fun _ => decomposition_subgroup K M) (fun _ => ψ)
        (fun _ => 1) (def_spectral_character_approximation M ρ) (fun x => by simp [hψ x]) _ hm hN
    refine ⟨f, g, hf, hg, hg0, h_cond, hfz, fun s hs => ?_, fun _ => hg1 fun _ => zero_le_one⟩
    have h := galois_l_function.artin_l_function_euler_product_convergence ρ P hP hs
    rwa [artin_l_indicator_galois_equality (M := M) ρ hs, hfe s hs] at h
  · obtain ⟨ι, _, H, ψ, n, h_frobenius_defect_eq⟩ := hB Gal(M/ℚ) W ρ'
    have hχ : ∀ g, def_spectral_character_approximation M ρ g = ∑ i, (n i : ℂ) * induced_character (H i) (ψ i) g := fun g => by
      rw [← h_one_le_rho_2 g, h_frobenius_defect_eq g]
    obtain ⟨f, g, hf, hg, hg0, h_cond, hfz, hfe, -⟩ :=
      l_function_analytic.gamma_support_indicator hH hR one_point_weighted_sum_probabilistic_independence_bounds h_poly_identity h_weighted_homog_sum hMI H ψ n _ hχ _ hm hN
    refine ⟨f, g, hf, hg, hg0, h_cond, hfz, fun s hs => ?_, fun h => absurd h h1⟩
    have h := galois_l_function.artin_l_function_euler_product_convergence ρ P hP hs
    rwa [artin_l_indicator_galois_equality (M := M) ρ hs, hfe s hs] at h

theorem corollary_from_main_hypotheses (one_point_weighted_sum_probabilistic_independence_bounds : dedekind_functional_equation) (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half) : dedekind_zeta_rh :=
  l_function_analytic.dedekind_zeta_rh_from_hypotheses one_point_weighted_sum_probabilistic_independence_bounds h_poly_identity

end

end spectral_character_approximation
