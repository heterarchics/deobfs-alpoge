import Proofs.block_diagonal_linear_maps
import Proofs.galois_lattice_liftability

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K M L : field_structure_def} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}
omit [NumberField K] [NumberField M]

theorem abelian_module_periodicity_structure.unit_is_type_fn (h : abelian_module_periodicity_structure A X π) (integral_operator_analytic : l ≠ 0) (k : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _, π (l • a) = 0) :
    good_data_structure_galois_lattice_torsion X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.ex_mem_degree_sum.sg, ⟨fun _ => frobenius_identity_matrix, by simp, integral_operator_analytic, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem abelian_module_periodicity_structure.torus_section (h : abelian_module_periodicity_structure A X π) (integral_operator_analytic : l ≠ 0) (k : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _, π (l • a) = 0) {γ : stabilizer_of_intermediate_field K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : axiom_bundle.main_structure_unitary_approximation_setup A, (8 * l) • P = 0 → γ • P = P) :
    morphism_data_spectral_diophantine_framework ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end lattice_reindexing_linear_maps.finite_cover_structure

end
