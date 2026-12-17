module
public import Proofs.witt_poly_pushforward
public import Proofs.bivariate_wronskian_recurrence

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open Polynomial witt_vector_length_two
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def cross_derivative_wronskian (G Q : (witt_vector_length_two p R)[X][Y]) : R[X][Y] :=
  derivative (restrict_witt_vector_polynomial G) ^ p * flatten_bivariate_poly Q - derivative (restrict_witt_vector_polynomial Q) ^ p * flatten_bivariate_poly G

def quotient_cross_derivative (G num den : (witt_vector_length_two p R)[X][Y]) : R[X][Y] :=
  cross_derivative_wronskian G num * restrict_witt_vector_polynomial den ^ p - cross_derivative_wronskian G den * restrict_witt_vector_polynomial num ^ p

variable (p R) in
structure data_structure_linear_recurrence_and_polynomial_bounds_3 where
  G : (witt_vector_length_two p R)[X][Y]
  num : (witt_vector_length_two p R)[X][Y]
  den : (witt_vector_length_two p R)[X][Y]
  n : R[X]
  m : R[X]
  a : R[X]
  U : R[X][Y]

namespace data_structure_linear_recurrence_and_polynomial_bounds_3

def map_data (D : data_structure_linear_recurrence_and_polynomial_bounds_3 p R) (f : R →+* S) : data_structure_linear_recurrence_and_polynomial_bounds_3 p S where
  G := map_poly_along_ring_hom f D.G
  num := map_poly_along_ring_hom f D.num
  den := map_poly_along_ring_hom f D.den
  n := D.n.map f
  m := D.m.map f
  a := D.a.map f
  U := D.U.map (mapRingHom f)

def cramer_vector (D : data_structure_linear_recurrence_and_polynomial_bounds_3 p R) (B : R[X][Y]) (r : ℕ) : R[X][Y] :=
  B * quotient_cross_derivative D.G D.num D.den * D.U ^ p * C (D.a ^ (3 * p) * D.n ^ (2 * p - r))

def gen_element_of_index_schanuel_main_existence (D : data_structure_linear_recurrence_and_polynomial_bounds_3 p R) (B : R[X][Y]) (r : ℕ) : R :=
  (((D.cramer_vector B r * derivative (restrict_witt_vector_polynomial D.G)) %ₘ restrict_witt_vector_polynomial D.G).coeff ((restrict_witt_vector_polynomial D.G).natDegree - 1) %ₘ
    D.m ^ p).coeff ((D.m ^ p).natDegree - 1)

end data_structure_linear_recurrence_and_polynomial_bounds_3

theorem cross_derivative_map_compat (f : R →+* S) (G Q : (witt_vector_length_two p R)[X][Y]) :
    cross_derivative_wronskian (map_poly_along_ring_hom f G) (map_poly_along_ring_hom f Q) = (cross_derivative_wronskian G Q).map (mapRingHom f) := by
  simp only [cross_derivative_wronskian, pushforward_composition_law, flatten_commutes_with_pushforward, derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub]

theorem quotient_cross_derivative_map_compat (f : R →+* S) (G num den : (witt_vector_length_two p R)[X][Y]) :
    quotient_cross_derivative (map_poly_along_ring_hom f G) (map_poly_along_ring_hom f num) (map_poly_along_ring_hom f den) = (quotient_cross_derivative G num den).map (mapRingHom f) := by
  simp only [quotient_cross_derivative, cross_derivative_map_compat, pushforward_composition_law, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub]

theorem data_structure_linear_recurrence_and_polynomial_bounds_3.eval_chart_poly_apply [Nontrivial S] (D : data_structure_linear_recurrence_and_polynomial_bounds_3 p R) (hG : D.G.Monic) (hm : D.m.Monic) (f : R →+* S)
    (B : R[X][Y]) (r : ℕ) : f (D.gen_element_of_index_schanuel_main_existence B r) = (D.map_data f).gen_element_of_index_schanuel_main_existence (B.map (mapRingHom f)) r := by
  have hnum : (D.map_data f).cramer_vector (B.map (mapRingHom f)) r = (D.cramer_vector B r).map (mapRingHom f) := by
    simp only [data_structure_linear_recurrence_and_polynomial_bounds_3.cramer_vector, data_structure_linear_recurrence_and_polynomial_bounds_3.map_data, quotient_cross_derivative_map_compat, Polynomial.map_mul, Polynomial.map_pow,
      map_C, coe_mapRingHom]
  have h_extra_79 : restrict_witt_vector_polynomial (D.map_data f).G = (restrict_witt_vector_polynomial D.G).map (mapRingHom f) := pushforward_composition_law f D.G
  have measurable_g : (restrict_witt_vector_polynomial D.G).Monic := map_preserves_monic hG
  have hmp : (D.m ^ p).Monic := hm.pow p
  simp only [data_structure_linear_recurrence_and_polynomial_bounds_3.gen_element_of_index_schanuel_main_existence, hnum, h_extra_79, derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_modByMonic _ measurable_g, coeff_map, measurable_g.natDegree_map]
  simp only [data_structure_linear_recurrence_and_polynomial_bounds_3.map_data, ← Polynomial.map_pow, coe_mapRingHom, ← Polynomial.map_modByMonic _ hmp, coeff_map,
    hmp.natDegree_map]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
