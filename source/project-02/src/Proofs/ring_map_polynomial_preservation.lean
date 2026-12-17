module
public import Proofs.trivial_size_measure

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R S : Type} [CommRing R] [CommRing S] {ν : subadditive_monotone_functional R} {n : ℕ} {s : graph_data_with_weight_condition} {ψ φ : Type}

theorem hilbert_iancu_auxiliary_data.model_bounded.preserved_under_ring_map_variant6 {κ : Type} {N : ℕ} {t : hilbert_iancu_auxiliary_data κ N R} (h : t.model_bounded ν n) (f : R →+* S) :
    (t.pair_data_map f).model_bounded (trivial_size_measure S) n :=
  ⟨fun c => (bivariate_poly_map_le ν f (t.χ c)).trans (h.eqn c),
    fun γ => (poly_size_map_le ν f (t.τ γ)).trans (h.trace γ)⟩

theorem coefficient_data.model_bounded.preserved_under_ring_map_variant6 {t : coefficient_data s R} (h : t.model_bounded ν n) (f : R →+* S) :
    (t.pair_data_map f).model_bounded (trivial_size_measure S) n :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, fun η => (bivariate_poly_map_le ν f (t.product_except_index η)).trans (h.product_except_index η),
    fun η => (poly_size_map_le ν f (t.denom η)).trans (h.denom η),
    fun η => (poly_size_map_le ν f (t.poly_coeff_map η)).trans (h.poly_coeff_map η), h.degree_bound_3⟩

theorem table_data.model_bounded.preserved_under_ring_map_variant6 {t : table_data s φ R} (h : t.model_bounded ν n) (f : R →+* S) :
    (t.pair_data_map f).model_bounded (trivial_size_measure S) n :=
  ⟨fun _ _ => Nat.zero_le _, fun c η => (h.table c η).preserved_under_ring_map_variant6 f⟩

theorem pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.preserved_under_ring_map_variant6 {t : pair_data_linear_recurrence_and_polynomial_bounds R} (h : t.model_bounded ν n) (f : R →+* S) :
    (t.pair_data_map f).model_bounded (trivial_size_measure S) n :=
  ⟨(bivariate_poly_map_le ν f t.num).trans h.num, (bivariate_poly_map_le ν f t.den).trans h.den,
    (bivariate_poly_map_le ν f t.poly_ring_2).trans h.poly_ring_2,
    (bivariate_poly_map_le ν f t.bivariate_poly).trans h.bivariate_poly,
    (poly_size_map_le ν f t.n).trans h.poly, (poly_size_map_le ν f t.term_hdrcwx).trans h.term_hdrcwx,
    h.degree_bound_3, (poly_size_map_le ν f t.a).trans h.inverse, (bivariate_poly_map_le ν f t.χ).trans h.eqn,
    Nat.zero_le _⟩

theorem cell_solution_data.model_bounded.preserved_under_ring_map_variant6 {t : cell_solution_data s φ R} (h : t.model_bounded ν n) (f : R →+* S) :
    (t.pair_data_map f).model_bounded (trivial_size_measure S) n :=
  ⟨h.base.preserved_under_ring_map_variant6 f, h.classes.preserved_under_ring_map_variant6 f, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩

theorem full_data_linear_recurrence_and_polynomial_bounds.model_bounded.preserved_under_ring_map_variant6 {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R} (h : t.model_bounded ν n) (f : R →+* S) :
    (t.pair_data_map f).model_bounded (trivial_size_measure S) n :=
  ⟨h.base.preserved_under_ring_map_variant6 f, h.classes.preserved_under_ring_map_variant6 f, fun c => (h.pair c).preserved_under_ring_map_variant6 f,
    fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
