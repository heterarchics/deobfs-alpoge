module
public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler

namespace coeffwise_derivation_lift

variable {E M : Type} [CommRing E]

def coeffwise_apply (D : E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ β ∈ p.support, MvPolynomial.monomial β (D (p.coeff β))

theorem map_coeff_coeff (D : E → E) (hD : D 0 = 0) (p : MvPolynomial M E) (β : M →₀ ℕ) :
    (coeffwise_apply D p).coeff β = D (p.coeff β) := by
  classical
  unfold coeffwise_apply
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hD]

theorem coeffwise_commutes_with_map {E' : Type} [CommRing E'] (D : E → E) (D' : E' → E') (φ : E →+* E') (hD : D 0 = 0)
    (hD' : D' 0 = 0) (h : ∀ g, D' (φ g) = φ (D g)) (p : MvPolynomial M E) :
    MvPolynomial.map φ (coeffwise_apply D p) = coeffwise_apply D' (MvPolynomial.map φ p) := by
  ext β
  rw [MvPolynomial.coeff_map, map_coeff_coeff _ hD, map_coeff_coeff _ hD', MvPolynomial.coeff_map, h]

theorem indexed_coeffwise_commutes_with_map [Fintype M] {E' : Type} [CommRing E'] (D : M → E → E) (D' : M → E' → E')
    (φ : E →+* E') (hD : ∀ i, D i 0 = 0) (hD' : ∀ i, D' i 0 = 0) (h : ∀ i g, D' i (φ g) = φ (D i g))
    (p : MvPolynomial M E) :
    MvPolynomial.map φ (derivation_lift_to_mv_polynomial D p) = derivation_lift_to_mv_polynomial D' (MvPolynomial.map φ p) := by
  change MvPolynomial.map φ (∑ i, MvPolynomial.X i * coeffwise_apply (D i) p) =
    ∑ i, MvPolynomial.X i * coeffwise_apply (D' i) (MvPolynomial.map φ p)
  simp only [map_sum, map_mul, MvPolynomial.map_X, coeffwise_commutes_with_map _ _ φ (hD _) (hD' _) (h _)]

variable [Algebra ℚ E]

def coefficientwise_derivation (D : Derivation ℚ E E) :
    Derivation ℚ (MvPolynomial M E) (MvPolynomial M E) :=
  Derivation.mk'
    { toFun := coeffwise_apply D
      map_add' := fun p q => by
        ext β
        simp [map_coeff_coeff]
      map_smul' := fun r p => by
        ext β
        simp [map_coeff_coeff] }
    (fun p q => by
      classical
      ext β
      change (coeffwise_apply D (p * q)).coeff β = (p * coeffwise_apply D q + q * coeffwise_apply D p).coeff β
      rw [map_coeff_coeff _ (map_zero D), MvPolynomial.coeff_mul, map_sum, ← MvPolynomial.lcoeff_apply,
        map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, mul_comm q, MvPolynomial.coeff_mul,
        MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Derivation.leibniz, map_coeff_coeff _ (map_zero D), map_coeff_coeff _ (map_zero D), smul_eq_mul,
        smul_eq_mul]
      ring)

end coeffwise_derivation_lift

open coeffwise_derivation_lift in
theorem main_theorem_7 : coeffwise_derivation_lift := by
  intro E M _ _ _ D
  refine ⟨⟨∑ i, (MvPolynomial.X i : MvPolynomial M E) • coefficientwise_derivation (D i), fun p => ?_⟩, ?_⟩
  · rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]
    rfl
  · intro E' _ _ D' φ h f m
    have key : ∀ n, MvPolynomial.map φ ((fun g => derivation_lift_to_mv_polynomial (fun i => D i) g + f * g)^[n] 1) =
        (fun g => derivation_lift_to_mv_polynomial (fun i => D' i) g + MvPolynomial.map φ f * g)^[n] 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_add, map_mul,
          indexed_coeffwise_commutes_with_map _ _ φ (fun i => map_zero (D i)) (fun i => map_zero (D' i)) h]
    simp only [scale_lattice_mod_M, PowerSeries.coeff_mk, map_rat_smul, key]

end valuation_height_bounds_3.heights_valuations_kahler
