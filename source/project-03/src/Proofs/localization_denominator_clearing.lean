module
public import Proofs.reduce_mod_p_polynomial

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
open MvPolynomial

theorem eval_variable_localization_formula {k σ ι : Type} [Field k] (V : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) (l : ι) :
    eval_num_over_den V den num (X l) =
      quotient_to_away_prime_ideal_localization V den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C den)) := by
  simp [eval_num_over_den]

theorem clearing_denominators_with_polynomial {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (V : Polynomial (MvPolynomial (Fin d) k)) (F : MvPolynomial ι ℤ) :
    ∃ (e : ℕ) (G : Polynomial (MvPolynomial (Fin d) ℤ)),
      aeval t den ^ e * aeval w F = G.eval₂ (aeval t).toRingHom x ∧
      eval_num_over_den V (int_to_ring_map k den) (fun l => (num l).map (int_to_ring_map k)) (int_to_ring_map k F) *
          quotient_to_away_prime_ideal_localization V (int_to_ring_map k den) (Polynomial.C (int_to_ring_map k den)) ^ e =
        quotient_to_away_prime_ideal_localization V (int_to_ring_map k den) (G.map (int_to_ring_map k)) := by
  set L := quotient_to_away_prime_ideal_localization V (int_to_ring_map k den)
  set teichmuller_rep_eval := eval_num_over_den V (int_to_ring_map k den) (fun l => (num l).map (int_to_ring_map k))
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, ?_⟩
    · rw [Polynomial.eval₂_C]
      simp
    · simp [teichmuller_rep_eval, L]
  | add p q hp hq =>
    obtain ⟨e1, wronskian_valuation_bounds, h1, h_coeff_eq_9⟩ := hp
    obtain ⟨e2, G2, h2, h2'⟩ := hq
    refine ⟨e1 + e2, Polynomial.C den ^ e2 * wronskian_valuation_bounds + Polynomial.C den ^ e1 * G2, ?_, ?_⟩
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_add,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
      linear_combination (aeval t den) ^ e2 * h1 + (aeval t den) ^ e1 * h2
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_add, map_mul,
        map_pow] at h_coeff_eq_9 h2' ⊢
      linear_combination L (Polynomial.C (int_to_ring_map k den)) ^ e2 * h_coeff_eq_9 + L (Polynomial.C (int_to_ring_map k den)) ^ e1 * h2'
  | mul_X p l hp =>
    obtain ⟨e, G, h, h'⟩ := hp
    refine ⟨e + 1, G * num l, ?_, ?_⟩
    · simp only [Polynomial.eval₂_mul, map_mul, aeval_X] at h ⊢
      linear_combination (aeval t den * w l) * h + G.eval₂ (aeval t).toRingHom x * hnum l
    · have hinv : L (Polynomial.C (int_to_ring_map k den)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (int_to_ring_map k den))) = 1 :=
        IsLocalization.Away.mul_invSelf (S := away_localization_prime_ideal_localization V (int_to_ring_map k den))
          (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (int_to_ring_map k den)))
      simp only [Polynomial.map_mul, map_mul, MvPolynomial.map_X, teichmuller_rep_eval, eval_variable_localization_formula] at h' ⊢
      linear_combination (L ((num l).map (int_to_ring_map k)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (int_to_ring_map k den))) *
          L (Polynomial.C (int_to_ring_map k den))) * h' + L (G.map (int_to_ring_map k)) * L ((num l).map (int_to_ring_map k)) * hinv

theorem clearing_denominators_with_witness {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (ζ : K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hW : minimal_polynomial_condition_prime_ideal_localization ζ t x W)
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (ω : k) (hω : root_implies_root ζ ω) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (affine_theta_formula : aeval w F = eval_at_derivation ζ t x Q) :
    eval_num_over_den (W.map (spec k ω)) (int_to_ring_map k den) (fun l => (num l).map (int_to_ring_map k)) (int_to_ring_map k F) =
      quotient_to_away_prime_ideal_localization (W.map (spec k ω)) (int_to_ring_map k den) (Q.map (spec k ω)) := by
  obtain ⟨e, G, hK, hL⟩ := clearing_denominators_with_polynomial w t x den num hnum k (W.map (spec k ω)) F
  set V := W.map (spec k ω) with hV
  set L := quotient_to_away_prime_ideal_localization V (int_to_ring_map k den)
  set H : Polynomial (MvPolynomial (Option (Fin d)) ℤ) :=
    G.map (rename some).toRingHom - (Polynomial.C den ^ e).map (rename some).toRingHom * Q with h_height_def_2
  have hcomp : (aeval (R := ℤ) fun o : Option (Fin d) => o.elim ζ t).toRingHom.comp (rename some).toRingHom =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  have hH : eval_at_derivation ζ t x H = 0 := by
    simp only [eval_at_derivation] at affine_theta_formula
    simp only [eval_at_derivation, h_height_def_2, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_map, hcomp,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, ← affine_theta_formula]
    linear_combination -hK
  have implies_sum_bounds : W ≠ 1 := by
    intro h
    have := hW.2.1
    rw [h, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have total_coeff_degree := Polynomial.natDegree_modByMonic_lt H hW.1 implies_sum_bounds
  have log_height_division_bound := Polynomial.modByMonic_add_div H W
  have hR : eval_at_derivation ζ t x (H %ₘ W) = 0 := by
    have e1 : eval_at_derivation ζ t x H = eval_at_derivation ζ t x (H %ₘ W) + eval_at_derivation ζ t x W * eval_at_derivation ζ t x (H /ₘ W) := by
      conv_lhs => rw [← log_height_division_bound]
      simp only [eval_at_derivation, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [hH, hW.2.2.1, zero_mul, add_zero] at e1
    exact e1.symm
  have h_intro_var_54 := hW.2.2.2 (H %ₘ W) total_coeff_degree hR k ω hω
  have h_lv_zero : L V = 0 := by
    change algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {V}) V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self V), map_zero]
  have l_maps_to_zero : L (H.map (spec k ω)) = 0 := by
    rw [← log_height_division_bound, Polynomial.map_add, h_intro_var_54, zero_add, Polynomial.map_mul, map_mul, ← hV, h_lv_zero, zero_mul]
  have h_map_spec : H.map (spec k ω) =
      G.map (int_to_ring_map k) - Polynomial.C (int_to_ring_map k den) ^ e * Q.map (spec k ω) := by
    rw [h_height_def_2, Polynomial.map_sub, Polynomial.map_mul, reduce_mod_p_map_specialize, reduce_mod_p_map_specialize,
      Polynomial.map_pow, Polynomial.map_C]
  rw [h_map_spec, map_sub, map_mul, map_pow, sub_eq_zero] at l_maps_to_zero
  rw [l_maps_to_zero, mul_comm (L (Polynomial.C (int_to_ring_map k den)) ^ e)] at hL
  have hu : IsUnit (L (Polynomial.C (int_to_ring_map k den)) ^ e) :=
    (IsLocalization.Away.algebraMap_isUnit (S := away_localization_prime_ideal_localization V (int_to_ring_map k den))
      (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (int_to_ring_map k den)))).pow e
  exact hu.mul_left_inj.mp hL

end bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
