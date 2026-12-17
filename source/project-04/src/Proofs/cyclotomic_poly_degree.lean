module

public import Proofs.class_polynomial_integrality
public import Proofs.qseries_modular_expansion
public import Proofs.teichmuller_power_series
public import Proofs.cyclotomic_ideal_div
public import Proofs.modular_form_approximation
public import Proofs.modular_form_level_reduction

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

variable {l : ℕ}

theorem cyclotomic_like_poly_nat_degree (hl : l.Prime) :
    (aggregating_integer_polynomial l).natDegree = 2 * l := by
  obtain ⟨c, hc, he⟩ := product_jacobian_prime_level hl
  obtain ⟨total_coeff_degree, hcoeff⟩ := qseries_coefficient_bound
    (P := (aggregating_integer_polynomial l).map (Int.castRingHom ℂ))
    (fun τ ↦ (aggregating_poly_product_formula l τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj]
  exact le_antisymm total_coeff_degree (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff, hc]; norm_num))

theorem cyclotomic_like_poly_leading_coeff (hl : l.Prime) :
    (aggregating_integer_polynomial l).leadingCoeff = -1 := by
  obtain ⟨c, hc, he⟩ := product_jacobian_prime_level hl
  obtain ⟨-, hcoeff⟩ := qseries_coefficient_bound
    (P := (aggregating_integer_polynomial l).map (Int.castRingHom ℂ))
    (fun τ ↦ (aggregating_poly_product_formula l τ).symm) he
  rw [Polynomial.leadingCoeff, cyclotomic_like_poly_nat_degree hl]
  rw [Polynomial.coeff_map, hc] at hcoeff
  exact Int.cast_injective (α := ℂ) (by simpa using hcoeff)

theorem cyclotomic_like_poly_mod_p (hl : l.Prime) :
    (aggregating_integer_polynomial l).map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2 := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ, c, hc, he⟩ := exists_teichmuller_integral_construction hl
  set E : ℤ[X] := aggregating_integer_polynomial l + (X ^ l - X) ^ 2 with hE
  have hg : ∀ τ : ℍ, (∏ x ∈ divisors_antidiagonal_triple_set l, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ))) +
      (e4_cubed_over_discriminant τ ^ l - e4_cubed_over_discriminant τ) ^ 2 = (E.map (Int.castRingHom ℂ)).eval (e4_cubed_over_discriminant τ) := by
    intro τ
    rw [← aggregating_poly_product_formula]
    simp [hE]
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (fun τ ↦ (∏ x ∈ divisors_antidiagonal_triple_set l, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ))) +
        (e4_cubed_over_discriminant τ ^ l - e4_cubed_over_discriminant τ) ^ 2) (γ • τ) =
      (fun τ ↦ (∏ x ∈ divisors_antidiagonal_triple_set l, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ))) +
        (e4_cubed_over_discriminant τ ^ l - e4_cubed_over_discriminant τ) ^ 2) τ := by
    intro γ τ
    dsimp only
    rw [hg, hg, modular_form_sl2_invariance]
  have hd := ModularForm.hasSum_qexp_modular_form.main_iteration_to hl.pos (fun τ ↦ hinv _ τ) he
  obtain ⟨P, -, local_hyp_2, hP⟩ := qexp_modular_form_polynomial_approximation (Ideal.span {1 - ζ}) one_pos hinv
    (fun n ↦ hc _) hd
  have h_one_le_prod : P.map (algebraMap (integralClosure ℤ ℂ) ℂ) = E.map (Int.castRingHom ℂ) :=
    polynomial_identity_on_j_range fun τ ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hP, hg]
  have hdvd : ∀ n, (l : ℤ) ∣ E.coeff n := by
    intro n
    apply cyclotomic_ideal_divisibility hl hζ
    have h1 := congrArg (fun Q : ℂ[X] ↦ Q.coeff n) h_one_le_prod
    simp only [Polynomial.coeff_map] at h1
    have h2 : ((E.coeff n : ℤ) : integralClosure ℤ ℂ) = P.coeff n := by
      apply Subtype.ext
      simpa using h1.symm
    rw [h2]
    exact local_hyp_2 n
  have house_zero_eq_zero_house_function_and_theta_polynomials : E.map (Int.castRingHom (ZMod l)) = 0 := by
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd n)
  have hsum : (aggregating_integer_polynomial l).map (Int.castRingHom (ZMod l)) + (X ^ l - X) ^ 2 = 0 := by
    simpa [hE, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
      using house_zero_eq_zero_house_function_and_theta_polynomials
  exact eq_neg_of_add_eq_zero_left hsum

end modular_forms_q_expansion
