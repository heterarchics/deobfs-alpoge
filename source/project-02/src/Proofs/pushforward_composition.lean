module
public import Proofs.weight_ring_hom_compat
public import Proofs.pair_data_pivot_conditions

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {R S : Type} [CommRing R] [CommRing S]

namespace pair_data_linear_recurrence_and_polynomial_bounds

variable (P : pair_data_linear_recurrence_and_polynomial_bounds R) (b : coefficient_data s R) (A B : s.σ.Γ) (e : ℕ)

theorem map_map_eq_comp {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (P.pair_data_map f).pair_data_map g = P.pair_data_map (g.comp f) := by
  simp only [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, Polynomial.map_map, mapRingHom_comp, RingHom.comp_apply]

theorem pushforward_map_pushforward_compose_group (f : R →+* S) : (P.pair_data_map f).def_pushforward_compose_group = P.def_pushforward_compose_group.map f := by
  simp only [def_pushforward_compose_group, pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, coeff_map, coe_mapRingHom, Polynomial.map_mul, map_C]

theorem fiber_finite_v2 : (P.curry_at_pair b A e).Finite := by
  exact (((((((((finite_zero_set_bivariate _).union (finite_zero_set_bivariate _)).union (finite_zero_set_bivariate _)).union
    (finite_zero_set_bivariate _)).union (finite_zero_set_bivariate _)).union (finite_zero_set_univariate _)).union (finite_zero_set_univariate _)).union
      (finite_zero_set_univariate _)).union (Set.finite_iUnion fun _ => finite_zero_set_bivariate _)).insert _

theorem image_2 (f : R →+* S) : (P.pair_data_map f).curry_at_pair (b.pair_data_map f) A e = f '' P.curry_at_pair b A e := by
  have hG : (b.eqn_poly A).Monic := hyperbolic_graph_data.poly_c_is_monic b.core A
  simp only [curry_at_pair, Set.image_insert_eq, Set.image_union, Set.image_iUnion, ← zero_set_map_bivariate, ← zero_set_map_univariate,
    coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2, coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3, pushforward_map_pushforward_compose_group, ← Polynomial.map_pow,
    ← map_modByMonic _ hG]
  rfl

theorem exists_finite_set_lifting : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ P' : pair_data_linear_recurrence_and_polynomial_bounds A, P'.pair_data_map A.subtype = P := by
  refine ⟨bivariate_coeff_range P.num ∪ bivariate_coeff_range P.den ∪ bivariate_coeff_range P.poly_ring_2 ∪ bivariate_coeff_range P.bivariate_poly ∪
    coeff_range P.n ∪ coeff_range P.term_hdrcwx ∪ coeff_range P.a ∪ bivariate_coeff_range P.χ ∪ {P.lcInv}, ?_, fun A hA => ?_⟩
  · exact ((((((((finite_zero_set_bivariate _).union (finite_zero_set_bivariate _)).union (finite_zero_set_bivariate _)).union
      (finite_zero_set_bivariate _)).union (finite_zero_set_univariate _)).union (finite_zero_set_univariate _)).union (finite_zero_set_univariate _)).union
        (finite_zero_set_bivariate _)).union (Set.finite_singleton _)
  simp only [Set.union_subset_iff, Set.singleton_subset_iff] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, reduction_coordinate_height_dichotomy⟩, h7⟩, z_sub_x_ne_zero⟩, h_sub_ne_zero⟩ := hA
  obtain ⟨num, hnum⟩ := coefficients_in_subring_lift_bivariate h1
  obtain ⟨den, hden⟩ := coefficients_in_subring_lift_bivariate h2
  obtain ⟨pc, hpc⟩ := coefficients_in_subring_lift_bivariate h3
  obtain ⟨omega_matrix_def, hwc⟩ := coefficients_in_subring_lift_bivariate h4
  obtain ⟨n, hn⟩ := lattice_lift_subring h5
  obtain ⟨w, hw⟩ := lattice_lift_subring reduction_coordinate_height_dichotomy
  obtain ⟨a, ha⟩ := lattice_lift_subring h7
  obtain ⟨χ, hχ⟩ := coefficients_in_subring_lift_bivariate z_sub_x_ne_zero
  refine ⟨⟨num, den, pc, omega_matrix_def, n, w, P.degree_bound_3, a, χ, ⟨P.lcInv, h_sub_ne_zero⟩⟩, ?_⟩
  simp only [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, hnum, hden, hpc, hwc, hn, hw, ha, hχ, Subring.coe_subtype]

variable {P b A B e}

theorem validity_conditions_ring_homomorphism_compatibility.map (h : P.validity_conditions_ring_homomorphism_compatibility b A B e) (f : R →+* S) :
    (P.pair_data_map f).validity_conditions_ring_homomorphism_compatibility (b.pair_data_map f) A B e := by
  have hE : (b.pair_data_map f).eqn_poly = fun c => (b.eqn_poly c).map (mapRingHom f) :=
    funext (coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2 b f)
  have hN : (b.pair_data_map f).index_zero_index_type_constructors_3 A = fun t => (b.index_zero_index_type_constructors_3 A t).map (mapRingHom f) :=
    funext (coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3 b f A)
  have hD {x y : R[X][Y]} (hxy : x ∣ y) : x.map (mapRingHom f) ∣ y.map (mapRingHom f) :=
    Polynomial.map_dvd _ hxy
  refine ⟨?_, h.nonzero.map f, ?_, ?_, h.coeff_one_degree_le_3.map _, fun j => ?_, ?_, ?_, ?_⟩
  · rw [hE, hN]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using hD h.fraction
  · rw [hE]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, derivative_map] using hD h.polar
  · rw [hE, pushforward_map_pushforward_compose_group]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, map_commute_linear_recurrence_and_polynomial_bounds_3] using hD h.wronskian
  · simp only [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (h.coeff_degree_bound j)
  · rw [hE, hN]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, Polynomial.map_sum, hyperbolic_graph_data.map_ring_hom_map_ring_hom_group_3] using hD h.eqn
  · rw [pushforward_map_pushforward_compose_group]
    exact h.discriminant_of_polynomial.map f
  · rw [pushforward_map_pushforward_compose_group]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using Polynomial.map_dvd f h.bezout_identity_polynomial

theorem validity_conditions_ring_homomorphism_compatibility.t_condition_local_global {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : jointly_injective_family f)
    (h : ∀ o, (P.pair_data_map (f o)).validity_conditions_ring_homomorphism_compatibility (b.pair_data_map (f o)) A B e) : P.validity_conditions_ring_homomorphism_compatibility b A B e := by
  have hF := hf.polynomial
  have hG : (b.eqn_poly A).Monic := hyperbolic_graph_data.poly_c_is_monic b.core A
  have hE (o : Ω) : (b.pair_data_map (f o)).eqn_poly = fun c => (b.eqn_poly c).map (mapRingHom (f o)) :=
    funext (coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2 b (f o))
  have hN (o : Ω) : (b.pair_data_map (f o)).index_zero_index_type_constructors_3 A = fun t => (b.index_zero_index_type_constructors_3 A t).map (mapRingHom (f o)) :=
    funext (coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3 b (f o) A)
  have hnorm : coeff_one_and_degree_le (s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group) P.def_pushforward_compose_group :=
    hf.degree_le_bounded_by_family fun o => pushforward_map_pushforward_compose_group P (f o) ▸ (h o).discriminant_of_polynomial
  refine ⟨hF.int_div_coe_div hG fun o => ?_, hf.divisibility_by_family fun o => (h o).nonzero, hF.int_div_coe_div hG fun o => ?_,
    hF.int_div_coe_div hG fun o => ?_, hF.degree_le_bounded_by_family fun o => (h o).coeff_one_degree_le_3, fun j => hf.natDegree_bounded_by_family fun o => ?_,
    hF.int_div_coe_div hG fun o => ?_, hnorm, hf.int_div_coe_div (hnorm.pad_with_N.pow e) fun o => ?_⟩
  · have h1 := (h o).fraction
    rw [hE, hN] at h1
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using h1
  · have h1 := (h o).polar
    rw [hE] at h1
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, derivative_map] using h1
  · have h1 := (h o).wronskian
    rw [hE, pushforward_map_pushforward_compose_group] at h1
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, map_commute_linear_recurrence_and_polynomial_bounds_3] using h1
  · simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, coeff_map] using (h o).coeff_degree_bound j
  · have h1 := (h o).eqn
    rw [hE, hN] at h1
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, Polynomial.map_sum, hyperbolic_graph_data.map_ring_hom_map_ring_hom_group_3] using h1
  · have h1 := (h o).bezout_identity_polynomial
    rw [pushforward_map_pushforward_compose_group] at h1
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using h1

end pair_data_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
