module

public import Proofs.artin_l_function_series
public import Proofs.galois_spectrum_summability
public import Proofs.frobenius_inertia_membership
public import Proofs.ideal_hecke_character

@[expose] public section

namespace spectral_character_approximation.galois_l_function

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem galois_l_function_identity [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : HeckeCharacter K)
    (hc : is_arith_frob_condition ψ c) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (L_function_series (fun g => (ψ g : ℂ)) s) = c.LSeries_2 s := by
  have hS := series_summable_for_re_gt_one (fun g : Gal(L/K) => (ψ g : ℂ)) hs
  have opaque_X_property_from_group_data : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, height_one_spectrum_term (fun g : Gal(L/K) => (ψ g : ℂ)) s (v, j) =
        -Complex.log (1 - ideal_hecke_euler_product.twisted_ideal_hom c s v.asIdeal) := by
    intro v
    refine Eq.trans ?_ (ideal_hecke_euler_product.log_series_has_sum_ideal_hecke_euler_product
      (ideal_hecke_euler_product.twisted_prime_ideal_norm_lt_one c hs v.isPrime v.ne_bot)).tsum_eq
    refine tsum_congr fun j => ?_
    have he : -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) := by
      push_cast
      ring
    rw [height_one_spectrum_term, frobenius_sum_equals_character_power ψ c hc v (j + 1) (by omega), ideal_hecke_euler_product.twisted_ideal_hom_apply,
      mul_pow, he, Complex.cpow_nat_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [L_function_series, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr opaque_X_property_from_group_data,
    ← ideal_hecke_euler_product.exp_euler_product_equals_zeta c hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - ideal_hecke_euler_product.twisted_ideal_hom c s P.1))]
  rfl

end spectral_character_approximation.galois_l_function
