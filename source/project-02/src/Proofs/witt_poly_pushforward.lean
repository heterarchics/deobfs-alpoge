module
public import Proofs.witt_vector_subring

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial witt_vector_length_two
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def restrict_witt_vector_polynomial (Q : (witt_vector_length_two p R)[X][Y]) : R[X][Y] := Q.map (mapRingHom witt_coeff_zero_ring_hom)

def map_poly_along_ring_hom (f : R →+* S) (Q : (witt_vector_length_two p R)[X][Y]) : (witt_vector_length_two p S)[X][Y] := Q.map (mapRingHom (map_data f))

def flatten_bivariate_poly (Q : (witt_vector_length_two p R)[X][Y]) : R[X][Y] :=
  witt_coeff_one ((map_poly_along_ring_hom ((C : R[X] →+* R[X][Y]).comp C) Q).evalEval (trunc_mk_coeff1 (C X)) (trunc_mk_coeff1 Y))

theorem map_commutes_with_derivative_linear_recurrence_and_polynomial_bounds (Q : (witt_vector_length_two p R)[X][Y]) : restrict_witt_vector_polynomial (derivative Q) = derivative (restrict_witt_vector_polynomial Q) := by
  exact (derivative_map Q _).symm

theorem pushforward_commutes_with_derivative (f : R →+* S) (Q : (witt_vector_length_two p R)[X][Y]) :
    map_poly_along_ring_hom f (derivative Q) = derivative (map_poly_along_ring_hom f Q) := by
  exact (derivative_map Q _).symm

theorem map_preserves_monic {Q : (witt_vector_length_two p R)[X][Y]} (hQ : Q.Monic) : (restrict_witt_vector_polynomial Q).Monic := hQ.map _

theorem pushforward_composition_law (f : R →+* S) (Q : (witt_vector_length_two p R)[X][Y]) :
    restrict_witt_vector_polynomial (map_poly_along_ring_hom f Q) = (restrict_witt_vector_polynomial Q).map (mapRingHom f) := by
  simp only [restrict_witt_vector_polynomial, map_poly_along_ring_hom, map_map, mapRingHom_comp, coeff0_natural]

theorem pushforward_composition {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S) (Q : (witt_vector_length_two p R)[X][Y]) :
    map_poly_along_ring_hom g (map_poly_along_ring_hom f Q) = map_poly_along_ring_hom (g.comp f) Q := by
  simp only [map_poly_along_ring_hom, map_map, mapRingHom_comp, witt_map_comp_witt_vector_length_two]

theorem eval_commutes_with_ring_hom_linear_recurrence_and_polynomial_bounds (f : R →+* S) (Q : (witt_vector_length_two p R)[X][Y]) (x y : witt_vector_length_two p R) :
    map_data f (Q.evalEval x y) = (map_poly_along_ring_hom f Q).evalEval (map_data f x) (map_data f y) := by
  exact (map_mapRingHom_evalEval (map_data f) Q x y).symm

theorem flatten_commutes_with_pushforward (f : R →+* S) (Q : (witt_vector_length_two p R)[X][Y]) :
    flatten_bivariate_poly (map_poly_along_ring_hom f Q) = (flatten_bivariate_poly Q).map (mapRingHom f) := by
  have h : ((C : S[X] →+* S[X][Y]).comp C).comp f =
      (mapRingHom (mapRingHom f)).comp ((C : R[X] →+* R[X][Y]).comp C) := by
    ext a; simp
  have key := eval_commutes_with_ring_hom_linear_recurrence_and_polynomial_bounds (p := p) (mapRingHom (mapRingHom f)) (map_poly_along_ring_hom ((C : R[X] →+* R[X][Y]).comp C) Q)
    (trunc_mk_coeff1 (C X)) (trunc_mk_coeff1 Y)
  simp only [witt_map_teichmuller_witt_vector_length_two, coe_mapRingHom, map_C, map_X] at key
  rw [flatten_bivariate_poly, flatten_bivariate_poly, pushforward_composition, h, ← pushforward_composition, ← key, witt_map_coeff1, coe_mapRingHom]

variable [Algebra R S]

omit [Fact p.Prime] in
private theorem aevalAeval_eq_map_evalEval (a b : S) (P : R[X][Y]) :
    aevalAeval a b P = (P.map (mapRingHom (algebraMap R S))).evalEval a b := by
  rw [← eval₂_eval₂RingHom_apply]
  change ((aevalAeval a b).toRingHom : R[X][Y] →+* S) P = eval₂RingHom (eval₂RingHom (algebraMap R S) a) b P
  congr 1
  ext <;> simp

theorem evalAeval_commutes_with_flatten (Q : (witt_vector_length_two p R)[X][Y]) (x y : witt_vector_length_two p S) :
    witt_coeff_zero_ring_hom ((map_poly_along_ring_hom (algebraMap R S) Q).evalEval x y) =
      aevalAeval (witt_coeff_zero_ring_hom x) (witt_coeff_zero_ring_hom y) (restrict_witt_vector_polynomial Q) := by
  rw [aevalAeval_eq_map_evalEval, ← pushforward_composition_law, restrict_witt_vector_polynomial, map_mapRingHom_evalEval]

theorem eval_at_constants_commutes_with_flatten (Q : (witt_vector_length_two p R)[X][Y]) (x y : S) :
    witt_coeff_one ((map_poly_along_ring_hom (algebraMap R S) Q).evalEval (trunc_mk_coeff1 x) (trunc_mk_coeff1 y)) = aevalAeval x y (flatten_bivariate_poly Q) := by
  have h : ((aevalAeval x y).toRingHom : R[X][Y] →+* S).comp ((C : R[X] →+* R[X][Y]).comp C) = algebraMap R S := by
    ext a; simp
  have key := eval_commutes_with_ring_hom_linear_recurrence_and_polynomial_bounds (p := p) ((aevalAeval x y).toRingHom : R[X][Y] →+* S)
    (map_poly_along_ring_hom ((C : R[X] →+* R[X][Y]).comp C) Q) (trunc_mk_coeff1 (C X)) (trunc_mk_coeff1 Y)
  have hx : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) (C X) = x := by simp
  have hy : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) Y = y := by simp
  rw [witt_map_teichmuller_witt_vector_length_two, witt_map_teichmuller_witt_vector_length_two, hx, hy] at key
  rw [flatten_bivariate_poly, ← h, ← pushforward_composition, ← key, witt_map_coeff1]
  rfl

theorem eval_eval_char_p_decomposition [CharP S p] (Q : (witt_vector_length_two p R)[X][Y]) (x : S) (y : witt_vector_length_two p S) :
    witt_coeff_one ((map_poly_along_ring_hom (algebraMap R S) Q).evalEval (trunc_mk_coeff1 x) y) = aevalAeval x (witt_coeff_zero_ring_hom y) (flatten_bivariate_poly Q) +
      aevalAeval x (witt_coeff_zero_ring_hom y) (derivative (restrict_witt_vector_polynomial Q)) ^ p * witt_coeff_one y := by
  conv_lhs => rw [← teichmuller_decomposition y, ← map_evalRingHom_eval, taylor_step_char_p, teichmuller_rep_add,
    map_evalRingHom_eval, derivative_map, map_evalRingHom_eval, ← pushforward_commutes_with_derivative,
    eval_at_constants_commutes_with_flatten, evalAeval_commutes_with_flatten]
  simp only [ghostComponent0_of_trunc_mk_coeff1, map_commutes_with_derivative_linear_recurrence_and_polynomial_bounds]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
