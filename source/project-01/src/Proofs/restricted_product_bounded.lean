import Proofs.polarization_rational_basis
import Proofs.abelian_variety_l_function

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P
open lattice_reindexing_linear_maps.finite_cover_structure approximation_growth_bounds

theorem restricted_product_implies_bounded_finite_field (restricted_product_properties_main : restricted_product_properties) : bounded_finite_dimensional_field := by
  rintro K _ A - e g Φ R ⟨F, hj, hρ, -⟩ sc_iterate_predicate l
  obtain rfl := F.dim_eq
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨_, _, X, π, b⟩ := number_field_bracketing_existence (g := galois_stabilizer_spec.dim (to_algebra_object A)) (embed_real_vector (to_algebra_object A)) hε rfl
  obtain ⟨W, φ, n, -, -, z, torus_section, -⟩ := main_theorem_duality (n := Fin (8 * galois_stabilizer_spec.dim (to_algebra_object A))) b (Fintype.equivOfCardEq (by simp))
  obtain ⟨k, f, d, m, fx⟩ := polarization_and_intertwining_lift.field (A := embed_real_vector (to_algebra_object A)) (g := galois_stabilizer_spec.dim (to_algebra_object A)) hε rfl
  refine ⟨k, f, d.trans (Nat.mul_le_mul_right _ (le_one_of_le_enum sc_iterate_predicate (Le.mul (Le.le_factorial (Le.pow Le.le_of_le_default (Le.mul Le.le_of_le_default (Le.le_of_le_R l))))
    Le.le_of_le_default))), m, fun k' le r hr => ?_⟩
  have x := F.schematization_data_2
  refine polarization_and_intertwining_lift.index_type_constructor (A := embed_real_vector (to_algebra_object A)) (e := e) (P := F.period) (v := F.exp) (t := F.torsion) restricted_product_properties_main z (Φ.L.reindex_T r)
    ⟨by have := F.period_complex.1; rw [← hj] at this; exact this, F.period_complex.2.1,
    fun z => (F.kernel z).1, F.map_torsion, fun U s u y => matrix_quadratic_forms_2.coordinate_maps_intertwined_by_matrix (A := embed_real_vector (to_algebra_object A)) (v := F.exp) y
      ⟨x.1, x.2, x.3, x.4⟩,
    by simp⟩ (by simp; omega) (fun σ => ⟨(implies_4 (r σ)).1, (implies_4 (r σ)).2⟩) hr (fun σ => torus_section _ (fx _ fun x m => e.injective
      ((hr σ x).trans (σ.2 ⟨_, le m⟩)))) fun σ N m m' q => ?_
  have := (F.frobenius_action (implies_4 (r σ)) N m m').1 q
  rw [← hρ] at this
  exact this

end complex_torus_lattice.P
