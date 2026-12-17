module
public import Proofs.rational_point_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
open MvPolynomial

variable {k ι : Type} [Field k] {d : ℕ} {J : Ideal (MvPolynomial ι k)} {base : Fin d → MvPolynomial ι k}
  {P : MvPolynomial ι k} {den : MvPolynomial (Fin d) k} {num : ι → Polynomial (MvPolynomial (Fin d) k)}
  {W : Polynomial (MvPolynomial (Fin d) k)}

def rational_point_structure.quotient_ring_hom_lift (h : rational_point_structure J base P den num W) :
    Polynomial (MvPolynomial (Fin d) k) ⧸ Ideal.span {W} →+* MvPolynomial ι k ⧸ J :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk J).comp (Polynomial.eval₂RingHom (aeval base).toRingHom P))
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.2 h.h_eval_in_j, mul_zero]

def rational_point_structure.lift_to_localization_away_prime_ideal_localization (h : rational_point_structure J base P den num W) :
    away_localization_prime_ideal_localization W den →+* Localization.Away (Ideal.Quotient.mk J (aeval base den)) :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))
    (g := (algebraMap _ _).comp h.quotient_ring_hom_lift) (by
      rw [RingHom.comp_apply, rational_point_structure.quotient_ring_hom_lift, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem rational_point_structure.lift_commutes_with_eval (h : rational_point_structure J base P den num W) (a : Polynomial (MvPolynomial (Fin d) k)) :
    h.lift_to_localization_away_prime_ideal_localization (quotient_to_away_prime_ideal_localization W den a) = algebraMap _ _ (Ideal.Quotient.mk J (a.eval₂ (aeval base).toRingHom P)) := by
  rw [quotient_to_away_prime_ideal_localization, RingHom.comp_apply, rational_point_structure.lift_to_localization_away_prime_ideal_localization, IsLocalization.Away.lift_eq, RingHom.comp_apply, rational_point_structure.quotient_ring_hom_lift,
    Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_eval₂RingHom]

theorem rational_point_structure.lift_commutes_with_multivariate_map (h : rational_point_structure J base P den num W) (x : MvPolynomial ι k) :
    h.lift_to_localization_away_prime_ideal_localization (eval_num_over_den W den num x) = algebraMap _ _ (Ideal.Quotient.mk J x) := by
  suffices e : h.lift_to_localization_away_prime_ideal_localization.comp (eval_num_over_den W den num) = (algebraMap _ _).comp (Ideal.Quotient.mk J) from
    congrArg (fun f => f x) e
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, RingHom.comp_apply, eval_num_over_den, eval₂Hom_C]
    show h.lift_to_localization_away_prime_ideal_localization (quotient_to_away_prime_ideal_localization W den (Polynomial.C (C c))) = algebraMap _ _ (Ideal.Quotient.mk J (C c))
    rw [h.lift_commutes_with_eval, Polynomial.eval₂_C]
    simp
  · intro l
    have boolean_component_weight : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (aeval base den)))
        (Ideal.Quotient.mk J (aeval base den)) *
        h.lift_to_localization_away_prime_ideal_localization (IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))) = 1 := by
      have hc := h.lift_commutes_with_eval (Polynomial.C den)
      rw [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
      rw [← hc, quotient_to_away_prime_ideal_localization, RingHom.comp_apply, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have he : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (aeval base den)))
        (Ideal.Quotient.mk J (aeval base den)) * algebraMap _ _ (Ideal.Quotient.mk J (X l)) =
        algebraMap _ _ (Ideal.Quotient.mk J ((num l).eval₂ (aeval base).toRingHom P)) := by
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq.2 (h.num_eval_in_ideal l)]
    rw [RingHom.comp_apply, RingHom.comp_apply, eval_num_over_den, eval₂Hom_X', map_mul, h.lift_commutes_with_eval]
    linear_combination (-h.lift_to_localization_away_prime_ideal_localization (IsLocalization.Away.invSelf
      (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den)))) * he +
      algebraMap _ _ (Ideal.Quotient.mk J (X l)) * boolean_component_weight

theorem rational_point_structure.eval_inverse_of_lift (h : rational_point_structure J base P den num W) (a : Polynomial (MvPolynomial (Fin d) k)) :
    eval_num_over_den W den num (a.eval₂ (aeval base).toRingHom P) = quotient_to_away_prime_ideal_localization W den a := by
  have hR : (eval_num_over_den W den num).comp (aeval base).toRingHom = (quotient_to_away_prime_ideal_localization W den).comp Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [eval_num_over_den]
    · intro j
      simpa using h.eval_num_den j
  conv_rhs => rw [← Polynomial.eval₂_C_X (p := a)]
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, hR, h.eval_eq_4]

theorem localization_away_is_domain (hW : W.Monic) (hirr : Irreducible W) (hden : den ≠ 0) : IsDomain (away_localization_prime_ideal_localization W den) := by
  have : (Ideal.span {W}).IsPrime :=
    (Ideal.span_singleton_prime hW.ne_zero).2 (UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr)
  have hc : Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den) ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have total_coeff_degree := hW.natDegree_le_of_dvd (Polynomial.C_ne_zero.2 hden) h0
    rw [Polynomial.natDegree_C, Nat.le_zero, hW.natDegree_eq_zero] at total_coeff_degree
    exact hirr.not_isUnit (total_coeff_degree ▸ isUnit_one)
  exact Localization.Away.isDomain hc

theorem rational_point_structure.factor_is_unit_mod_J (h : rational_point_structure J base P den num W) (hW : W.Monic) (hden : den ≠ 0)
    {A B : Polynomial (MvPolynomial (Fin d) k)} (hAB : W = A * B)
    (hA : A.eval₂ (aeval base).toRingHom P ∈ J) : IsUnit B := by
  have h0 : quotient_to_away_prime_ideal_localization W den A = 0 := by
    rw [← h.eval_inverse_of_lift]
    exact h.eval_zero_2 _ hA
  rw [quotient_to_away_prime_ideal_localization, RingHom.comp_apply] at h0
  obtain ⟨⟨m, hm⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))) _ _).1 h0
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  dsimp only at hn
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hAB,
    mul_comm (Polynomial.C den ^ n) A] at hn
  have h_poly_coeff_nonneg : A ≠ 0 := by
    rintro rfl
    exact hW.ne_zero (by rw [hAB, zero_mul])
  have hdvd : B ∣ Polynomial.C den ^ n := (mul_dvd_mul_iff_left h_poly_coeff_nonneg).1 hn
  have hB0 : B.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero _ (Polynomial.C_ne_zero.2 hden))
    rw [← Polynomial.C_pow, Polynomial.natDegree_C] at hle
    omega
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB]
    exact hW
  have hcoeff : B.leadingCoeff = B.coeff 0 := by rw [Polynomial.leadingCoeff, hB0]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hB0, Polynomial.isUnit_C, ← hcoeff]
  exact IsUnit.of_mul_eq_one_right _ hlc

theorem rational_point_structure.ideal_is_prime_prime_ideal_localization (h : rational_point_structure J base P den num W) (hW : W.Monic) (hirr : Irreducible W) (hden : den ≠ 0)
    (hreg : ∀ x, aeval base den * x ∈ J → x ∈ J) : J.IsPrime := by
  have := localization_away_is_domain hW hirr hden
  have house_pow_le_pow_house : ∀ (n : ℕ) (y : MvPolynomial ι k), aeval base den ^ n * y ∈ J → y ∈ J := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_assoc] at hy
      exact ih y (hreg _ hy)
  have hmem : ∀ x, eval_num_over_den W den num x = 0 → x ∈ J := by
    intro x hx
    have h1 := h.lift_commutes_with_multivariate_map x
    rw [hx, map_zero] at h1
    obtain ⟨⟨m, hm⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (Ideal.Quotient.mk J (aeval base den))) _ _).1 h1.symm
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
    dsimp only at hn
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact house_pow_le_pow_house n x hn
  refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
  · have h1 := h.eval_zero_2 1 ((Ideal.eq_top_iff_one _).1 htop)
    rw [map_one] at h1
    exact one_ne_zero h1
  · have h1 := h.eval_zero_2 _ hxy
    rw [map_mul, mul_eq_zero] at h1
    exact h1.imp (hmem x) (hmem y)

theorem rational_point_structure.irreducible (h : rational_point_structure J base P den num W) (hW : W.Monic) (total_coeff_degree : 0 < W.natDegree) (hden : den ≠ 0)
    (left_kernel_of_one_minus_eps : J.IsPrime) : Irreducible W := by
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos _ total_coeff_degree, fun A B hAB => ?_⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 := h.h_eval_in_j
  rw [hAB, Polynomial.eval₂_mul] at homogeneous_form_eval_diophantine_approximation_main_2
  rcases left_kernel_of_one_minus_eps.mem_or_mem homogeneous_form_eval_diophantine_approximation_main_2 with hA | hB
  · exact Or.inr (h.factor_is_unit_mod_J hW hden hAB hA)
  · exact Or.inl (h.factor_is_unit_mod_J hW hden (hAB.trans (mul_comm A B)) hB)

end bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
