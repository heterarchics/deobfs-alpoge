import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.good_factorization_zeta
import Proofs.artin_l_function_characters
import Proofs.dirichlet_l_dedekind_zeta
import Proofs.nonvanishing_artin_l_function
import Proofs.dedekind_zeta_factorization
import Proofs.hecke_gamma_factor_differentiability

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem commutative_galois_artin_vanishes {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (hr : Artin_from_Hecke)
    (hhk : Hecke_functional_equation_and_growth) (ψ : Gal(L/K) →* ℂˣ) : has_good_factorization (smooth_sum_bound_property.choose_artin_l_function hr ψ) L := by
  classical
  have house_one_le_one_house_function_and_theta_polynomials : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (smooth_sum_bound_property.choose_artin_l_function hr (1 : Gal(L/K) →* ℂˣ)).toFun I = 1 := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ x hx =>
      rw [Ideal.isUnit_iff.mp hx]
      exact (smooth_sum_bound_property.choose_artin_l_function hr (1 : Gal(L/K) →* ℂˣ)).map_top
    | h₃ a p ha hp ih =>
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have hpp : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      rw [(smooth_sum_bound_property.choose_artin_l_function hr (1 : Gal(L/K) →* ℂˣ)).map_mul, ih ha]
      rw [mul_one]
      exact smooth_sum_bound_property.dirichlet_character_trivial_on_ideals (K := K) (L := L) hr ⟨p, hpp, hp0⟩
  have h_is_trivial : (smooth_sum_bound_property.choose_artin_l_function hr (1 : Gal(L/K) →* ℂˣ)).is_trivial :=
    fun I hI _ => house_one_le_one_house_function_and_theta_polynomials I hI
  have hprinc : ∀ χ : Gal(L/K) →* ℂˣ, (smooth_sum_bound_property.choose_artin_l_function hr χ).is_trivial ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      by_contra kernel_nonzero_2
      exact smooth_sum_bound_property.nontrivial_character_not_vanishing_artin_l_function_frobenius hr hab kernel_nonzero_2 h
    · rintro rfl
      exact h_is_trivial
  have hmem : ∀ χ : Gal(L/K) →* ℂˣ, χ ∈ smooth_sum_bound_property.all_characters_finset K L := by
    intro χ
    simp [smooth_sum_bound_property.all_characters_finset]
  choose F h_exists_f_2 hF using fun χ : Gal(L/K) →* ℂˣ => existence_differentiable_factorization hhk (smooth_sum_bound_property.choose_artin_l_function hr χ)
  refine ⟨F ψ, fun _ => 1, fun s => ∏ χ ∈ (smooth_sum_bound_property.all_characters_finset K L).erase ψ, F χ s, h_exists_f_2 ψ,
    differentiable_const 1, ?_, hF ψ, fun _ _ => one_ne_zero, ?_⟩
  · exact Differentiable.fun_finsetProd (fun χ _ => h_exists_f_2 χ)
  · intro s hs
    rw [one_mul, Finset.mul_prod_erase (smooth_sum_bound_property.all_characters_finset K L) (fun χ => F χ s) (hmem ψ),
      Finset.prod_congr rfl (fun χ _ => hF χ s hs), Finset.prod_mul_distrib,
      ← smooth_sum_bound_property.dedekind_zeta_factorization hr hab hs]
    congr 1
    rw [Finset.prod_congr rfl (fun χ _ => if_congr (hprinc χ) rfl rfl)]
    rw [Finset.prod_ite_eq' (smooth_sum_bound_property.all_characters_finset K L) 1 (fun _ => s - 1)]
    simp [hmem 1]

end

end invariant_function_structure.hecke_characters_and_lseries
