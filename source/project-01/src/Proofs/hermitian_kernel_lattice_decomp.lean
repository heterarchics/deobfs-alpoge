import Proofs.height_proportionality_relation
import Proofs.exponential_map_surjectivity
import Proofs.theta_function_lattice_bounds

namespace matrix_quadratic_forms_2.height_approximation_main.hermitian_kernel_lattice_decomposition

open ring_automorphism_lifting.K galois_stabilizer_spec Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {m g : ℕ}

private def extract_tuple_hermitian_kernel_lattice_decomposition (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) : vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) :=
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem poly_identity_from_evaluation {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)} {P Q : valuation_ring_structure A σ} {x : Fin m → ℂ}
    (h : c.lifts_to P.additive_spec_hom_left_component x) (k : c.lifts_to Q.additive_spec_hom_left_component x) : P = Q :=
  valuation_ring_structure.ext (congrArg (·.left) (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext (extract_tuple_hermitian_kernel_lattice_decomposition c) (P := P.hom) (Q := Q.hom) h k))

open Filter Topology in
private theorem discrete_subgroup_torsion_free {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : DiscreteTopology Λ) {v : Fin g → ℂ}
    (hm : ∀ s : ℂ, s • v ∈ Λ) : v = 0 := by
  have o : IsOpen {s : ℂ | s • v = 0} := by
    have := (discreteTopology_iff_isOpen_singleton_zero.1 hΛ).preimage
      (f := fun s : ℂ => (⟨s • v, hm s⟩ : Λ)) (by fun_prop)
    convert this using 1
    ext s
    simp [Subtype.ext_iff]
  obtain ⟨s, hs, s0⟩ : ∃ s : ℂ, s • v = 0 ∧ s ≠ 0 :=
    have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • v = 0 := nhdsWithin_le_nhds (o.mem_nhds (by simp))
    (hn.and self_mem_nhdsWithin).exists
  exact (smul_eq_zero.1 hs).resolve_left s0

theorem positive_definite_from_kernel {u : (Fin g → ℂ) →+ valuation_ring_structure A σ} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}
    (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) (hΛ : group_action_lifting.T.lattice_relation_data u.ker) (fin_measurable : group_action_lifting.T.theta_function_transformation_theta_function_analytic_lattice u.ker H ϑ)
    (co : ∀ z, c.lifts_to (u z).additive_spec_hom_left_component (ϑ z)) : H.PosDef := by
  have h₀ : ϑ ≠ 0 := fun e => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [e]; rfl)
  obtain ⟨substitution_hom, -, hk⟩ := fin_measurable.to_nat_primrec hΛ h₀
  have hu : ∀ v, H *ᵥ v = 0 → u v = 0 := fun v ratio_le_sum_cross => by
    have e : ϑ v = ϑ 0 := by simpa using hk v ratio_le_sum_cross 0
    have k : c.lifts_to (u v).additive_spec_hom_left_component (ϑ 0) := by rw [← e]; exact co v
    rw [← map_zero u]
    exact poly_identity_from_evaluation k (co 0)
  have ratio_le_sum_cross : ∀ v, H *ᵥ v = 0 → v = 0 := fun v ratio_le_sum_cross =>
    discrete_subgroup_torsion_free hΛ.1 fun s => hu _ (by rw [mulVec_smul, ratio_le_sum_cross, smul_zero])
  exact posDef_iff_dotProduct_mulVec.2 ⟨substitution_hom.isHermitian, fun v v0 =>
    (substitution_hom.dotProduct_mulVec_nonneg v).lt_of_ne' fun e => v0 (ratio_le_sum_cross v (substitution_hom.dotProduct_mulVec_zero_iff.1 e))⟩

end matrix_quadratic_forms_2.height_approximation_main.hermitian_kernel_lattice_decomposition
