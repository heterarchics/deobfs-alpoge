module
public import Proofs.witt_poly_pushforward

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial witt_vector_length_two
open scoped Polynomial.Bivariate
variable (p : ℕ) [Fact p.Prime] (k : Type) {K A : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A]

structure p_semiderivation (red : A →+* K) (D : A → K) : Prop where
  map_add : ∀ u v, D (u + v) = D u + D v
  map_mul : ∀ u v, D (u * v) = red u ^ p * D v + red v ^ p * D u
  map_algebraMap : ∀ l : witt_vector_length_two p k, D (algebraMap (witt_vector_length_two p k) A l) = 0

@[ext] structure frobenius_lift_linear_recurrence_and_polynomial_bounds (red : A →+* K) where
  hom : A →+* witt_vector_length_two p K
  witt_coeff_eq_red : ∀ u, witt_coeff_zero_ring_hom (hom u) = red u
  frobenius_lift : ∀ l : witt_vector_length_two p k, hom (algebraMap (witt_vector_length_two p k) A l) = map_data (algebraMap k K) l

variable (K A) in
structure perfect_ring_data where
  red : A →+* K
  coord : A
  residue_map_coe_eq_residue : ∀ l : witt_vector_length_two p k, red (algebraMap (witt_vector_length_two p k) A l) = algebraMap k K (witt_coeff_zero_ring_hom l)
  red_nonzero_is_unit : ∀ u, red u ≠ 0 → IsUnit u
  deriv_vanishes : ∀ D, p_semiderivation p k red D → D coord = 0 → ∀ u, D u = 0
  frobenius_lift_exists : Nonempty (frobenius_lift_linear_recurrence_and_polynomial_bounds p k red)

variable {p k}

namespace frobenius_lift_linear_recurrence_and_polynomial_bounds
variable {red : A →+* K}

def digit_value (φ : frobenius_lift_linear_recurrence_and_polynomial_bounds p k red) (u : A) : K := witt_coeff_one (φ.hom u)

theorem lift_coordinate_add (φ : frobenius_lift_linear_recurrence_and_polynomial_bounds p k red) (u v : A) :
    φ.digit_value (u + v) = φ.digit_value u + φ.digit_value v + fermat_quotient_sum p (red u) (red v) := by
  simp only [digit_value, map_add, ghost_map_add, witt_coeff_eq_red]

theorem lift_coordinate_mul [CharP K p] (φ : frobenius_lift_linear_recurrence_and_polynomial_bounds p k red) (u v : A) :
    φ.digit_value (u * v) = red u ^ p * φ.digit_value v + red v ^ p * φ.digit_value u := by
  simp only [digit_value, map_mul, ghost_map_mul_char_p, witt_coeff_eq_red]

theorem lift_coordinate_algebra_map (φ : frobenius_lift_linear_recurrence_and_polynomial_bounds p k red) (l : witt_vector_length_two p k) :
    φ.digit_value (algebraMap (witt_vector_length_two p k) A l) = algebraMap k K (witt_coeff_one l) := by
  simp only [digit_value, frobenius_lift, witt_map_coeff1]

theorem lift_commutes_with_polynomial_eval (φ : frobenius_lift_linear_recurrence_and_polynomial_bounds p k red) (x y : A) (Q : (witt_vector_length_two p k)[X][Y]) :
    φ.hom (aevalAeval x y Q) = (map_poly_along_ring_hom (algebraMap k K) Q).evalEval (φ.hom x) (φ.hom y) := by
  have h : φ.hom.comp (aevalAeval x y : (witt_vector_length_two p k)[X][Y] →ₐ[witt_vector_length_two p k] A).toRingHom =
      (evalEvalRingHom (φ.hom x) (φ.hom y)).comp (mapRingHom (mapRingHom (map_data (algebraMap k K)))) := by
    ext c <;> simp [φ.frobenius_lift]
  exact congr($h Q)

theorem difference_of_lifts_is_semiderivation [CharP K p] (φ φ' : frobenius_lift_linear_recurrence_and_polynomial_bounds p k red) :
    p_semiderivation p k red fun u => φ'.digit_value u - φ.digit_value u where
  map_add u v := by simp only [lift_coordinate_add]; ring
  map_mul u v := by simp only [lift_coordinate_mul]; ring
  map_algebraMap l := by simp only [lift_coordinate_algebra_map, sub_self]

end frobenius_lift_linear_recurrence_and_polynomial_bounds

namespace perfect_ring_data
variable (M : perfect_ring_data p k K A)

abbrev Lift : Type := frobenius_lift_linear_recurrence_and_polynomial_bounds p k M.red

abbrev lift_to_extended_index : K := M.red M.coord

theorem red_commutes_with_two_var_poly_eval (x y : A) (Q : (witt_vector_length_two p k)[X][Y]) :
    M.red (aevalAeval x y Q) = aevalAeval (M.red x) (M.red y) (restrict_witt_vector_polynomial Q) := by
  have h : M.red.comp (aevalAeval x y : (witt_vector_length_two p k)[X][Y] →ₐ[witt_vector_length_two p k] A).toRingHom =
      (aevalAeval (M.red x) (M.red y) : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom witt_coeff_zero_ring_hom)) := by
    ext c <;> simp [M.residue_map_coe_eq_residue]
  exact congr($h Q)

theorem red_commutes_with_aeval (x : A) (Q : (witt_vector_length_two p k)[X]) : M.red (aeval x Q) = aeval (M.red x) (Q.map witt_coeff_zero_ring_hom) := by
  have h : M.red.comp (algebraMap (witt_vector_length_two p k) A) = (algebraMap k K).comp witt_coeff_zero_ring_hom :=
    RingHom.ext M.residue_map_coe_eq_residue
  rw [aeval_def, aeval_def, hom_eval₂, h, eval₂_map]

theorem red_preserves_ring_inverse (u : A) : M.red (Ring.inverse u) = (M.red u)⁻¹ := by
  by_cases hu : IsUnit u
  · refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← map_mul, Ring.inverse_mul_cancel u hu, map_one]
  · have h0 : M.red u = 0 := by_contra fun h => hu (M.red_nonzero_is_unit u h)
    rw [Ring.inverse_non_unit u hu, map_zero, h0, inv_zero]

variable [CharP K p] (d : Derivation k K K)

theorem d_pow_p_is_semiderivation : p_semiderivation p k M.red fun u => d (M.red u) ^ p where
  map_add u v := by simp only [map_add, add_pow_char]
  map_mul u v := by simp only [map_mul, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow]
  map_algebraMap l := by
    simp only [M.residue_map_coe_eq_residue, Derivation.map_algebraMap, zero_pow (Fact.out : p.Prime).ne_zero]

def shift (φ : M.Lift) (ξ : K) : M.Lift where
  hom :=
    { toFun u := φ.hom u + trunc_mk_coeff0 (ξ * d (M.red u) ^ p)
      map_one' := by
        simp [Derivation.map_one_eq_zero, zero_pow (Fact.out : p.Prime).ne_zero]
      map_mul' u v := by
        rw [map_mul, add_mul, mul_add, mul_add, verschiebung_product_zero, add_zero, vs_scalar_mul_teichmuller,
          mul_comm (trunc_mk_coeff0 _) (φ.hom v), vs_scalar_mul_teichmuller, φ.witt_coeff_eq_red, φ.witt_coeff_eq_red, add_assoc, ← teichmuller_add]
        congr 2
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_pow_char, mul_pow, mul_pow]
        ring
      map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' u v := by
        simp only [map_add, add_pow_char, mul_add, teichmuller_add]
        abel }
  witt_coeff_eq_red u := by simp [φ.witt_coeff_eq_red]
  frobenius_lift l := by
    simp [M.residue_map_coe_eq_residue, φ.frobenius_lift, zero_pow (Fact.out : p.Prime).ne_zero]

theorem shift_formula_bounded_lift_integrality (φ : M.Lift) (ξ : K) (u : A) :
    (M.shift d φ ξ).digit_value u = φ.digit_value u + ξ * d (M.red u) ^ p :=
  teichmuller_rep_add _ _

variable {d}

theorem exists_lift_vanishing_at_u {u : A} (hu : d (M.red u) ≠ 0) : ∃ φ : M.Lift, φ.digit_value u = 0 := by
  obtain ⟨φ⟩ := M.frobenius_lift_exists
  refine ⟨M.shift d φ (-φ.digit_value u / d (M.red u) ^ p), ?_⟩
  rw [shift_formula_bounded_lift_integrality, div_mul_cancel₀ _ (pow_ne_zero _ hu), add_neg_cancel]

variable (hd : d M.lift_to_extended_index = 1)
include hd

theorem semiderivation_determined_by_coord {D : A → K} (hD : p_semiderivation p k M.red D) (u : A) : D u = d (M.red u) ^ p * D M.coord := by
  have hE : p_semiderivation p k M.red fun v => D v - d (M.red v) ^ p * D M.coord :=
    have h := M.d_pow_p_is_semiderivation d
    { map_add v w := by rw [hD.map_add, h.map_add]; ring
      map_mul v w := by rw [hD.map_mul, h.map_mul]; ring
      map_algebraMap l := by rw [hD.map_algebraMap, h.map_algebraMap, zero_mul, sub_zero] }
  have h0 : D M.coord - d (M.red M.coord) ^ p * D M.coord = 0 := by
    rw [show M.red M.coord = M.lift_to_extended_index from rfl, hd, one_pow, one_mul, sub_self]
  exact sub_eq_zero.mp (M.deriv_vanishes _ hE h0 u)

theorem lift_difference_formula (φ φ' : M.Lift) (u : A) :
    φ'.digit_value u - φ.digit_value u = d (M.red u) ^ p * (φ'.digit_value M.coord - φ.digit_value M.coord) :=
  M.semiderivation_determined_by_coord hd (φ.difference_of_lifts_is_semiderivation φ') u

theorem lift_uniqueness_when_d_nonzero {φ φ' : M.Lift} {u : A} (hu : d (M.red u) ≠ 0) (h : φ.digit_value u = φ'.digit_value u) :
    φ = φ' := by
  have hc : φ'.digit_value M.coord - φ.digit_value M.coord = 0 := by
    have := M.lift_difference_formula hd φ φ' u
    rw [h, sub_self, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ hu)
  refine frobenius_lift_linear_recurrence_and_polynomial_bounds.ext (RingHom.ext fun v => trunc_inj (by rw [φ.witt_coeff_eq_red, φ'.witt_coeff_eq_red]) ?_)
  have := M.lift_difference_formula hd φ φ' v
  rw [hc, mul_zero, sub_eq_zero] at this
  exact this.symm

end perfect_ring_data
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
