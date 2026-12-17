import Proofs.block_diagonal_linear_maps
import Proofs.galois_lattice_liftability

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M L : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}
omit [NumberField K] [NumberField M]

theorem abelian_module_periodicity_structure.constant_color_count (h : abelian_module_periodicity_structure A X π) (relative_measure_of_cell_submodule : l ≠ 0) (k : ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _, π (l • a) = 0) :
    good_data_structure_galois_lattice_torsion X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.half_dim_intersection.sg, ⟨fun _ => frobenius_identity_matrix, by simp, relative_measure_of_cell_submodule, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem abelian_module_periodicity_structure.restrict_to_left_component (h : abelian_module_periodicity_structure A X π) (relative_measure_of_cell_submodule : l ≠ 0) (k : ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _, π (l • a) = 0) {γ : stabilizer_of_intermediate_field K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : kz_exponential_property.main_structure_unitary_approximation_setup A, (8 * l) • P = 0 → γ • P = P) :
    liftability_property_galois_lattice_torsion ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
