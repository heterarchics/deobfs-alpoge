import Proofs.fibonacci_growth_bounds
import Proofs.subvariety_transcendence_framework

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation Matrix
variable {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F) (sp : basis_existence_decomposition.subvariety_rank_equivalence F) {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {R : ℕ}
theorem predicate_implication (h : uniform_filtration_lift_structure F S) : m_def F S := fun D _ R e s M l => e ▸ h.nm D M R s l
include sp
theorem dc_condition.roundtrip (h : dc_condition D c 𝔱 R) : basis_existence_decomposition.good_trivialization_at_R R D c 𝔱 := ⟨h.1, h.2.1, (sp R _ 𝔱 h.1.1 h.1.2.1.1).2 h.2.2.2, basis_existence_decomposition.rank_condition_equiv.1 h.2.2.1⟩
theorem v_implies_w_condition (nat_literal_bound : basis_existence_decomposition.bounded_fiber_count_basis_existence_decomposition F) : basis_diagonalization F := fun D c 𝔱 R h => (nat_literal_bound.1 D c 𝔱 R (h.roundtrip sp)).2.2
include g
theorem roundtrip_2 (h : basis_existence_decomposition.good_trivialization_at_R R D c 𝔱) : dc_condition D c 𝔱 (F R) :=
  ⟨monotone_in_rank_bound h.1 (g.inverse_right_mul_eq_one R), h.2.1, valuation_bound_monotone_in_radius (basis_existence_decomposition.rank_condition_equiv.2 h.2.2.2) (g.inverse_right_mul_eq_one R), (sp R _ 𝔱 h.1.1 h.1.2.1.1).1 h.2.2.1⟩
theorem predicate_self (first_coord_increases : basis_existence_decomposition.one_implies_rho F) : one_implies_rho F := fun D 𝔱 R o h => (first_coord_increases D 𝔱 R h.1 (h.roundtrip sp).2.2.1 o).imp fun _ k =>
  ⟨o, predicate_monotone_bounded_integer_matrix_constructions_7 h.2.2.2 (g.inverse_right_mul_eq_one R), fun i => basis_existence_decomposition.rank_condition_equiv.2 (k.1 i), fun i j => integer_to_ring_algebraic (k.2 i j)⟩
theorem of_bounded_integer_matrix_constructions_2 (trace_zero_sl2_subalgebra : basis_existence_decomposition.universal_U_decomposition F) : universal_U_decomposition (iterate_99 F) := fun D c 𝔱 R h U r =>
  let ⟨D₁, h_analytic_decomp, φ, z, l, a, b, e, f⟩ := trace_zero_sl2_subalgebra D c 𝔱 U R (h.roundtrip sp) r
  ⟨D₁, h_analytic_decomp, φ, z, l, (roundtrip_2 g sp ⟨a, l.one.1.1, b, basis_existence_decomposition.rank_condition_equiv.1 a.2.2⟩).up (g.max_bound_bounded_arithmetic_instances_3_2 2), square_upper_bound (fun i j => integer_to_ring_algebraic (e i j)) (g.max_bound_bounded_arithmetic_instances_3_2 1),
    valuation_bound_monotone_in_radius (basis_existence_decomposition.rank_condition_equiv.2 f) (g.max_bound_bounded_arithmetic_instances_3_2 1)⟩
theorem of_bounded_integer_matrix_constructions_3 (tr : basis_existence_decomposition.existence_x F) (property_embedding_monotone_in_R : basis_existence_decomposition.consequences F) : consequences (iterate_99 F) := fun D R s => by
  refine ⟨?_, fun k => (property_embedding_monotone_in_R D R s k).1.imp fun _ h => (roundtrip_2 g sp h).up (g.max_bound_bounded_arithmetic_instances_3_2 2)⟩
  obtain ⟨y, -, 𝔱, a, b, -, e⟩ := tr D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial) ⟨_, trivial, mem_connectedComponentIn D.mem⟩
  have le : D.minimal_sub_object y ≤ 𝔱 := sInf_le a.2
  refine ⟨y, ⟨a.1, Submodule.span_eq_bot.2 ?_⟩, valuation_bound_monotone_in_radius (basis_existence_decomposition.rank_condition_equiv.2 e) (g.max_bound_bounded_arithmetic_instances_3_2 1)⟩
  rintro _ ⟨x, hx, x', hx', rfl⟩
  exact L.mem_iff_ad_zero.1 (b.ge (le hx')) x (le hx)

end fast_growing_bounds_algebraic.M
