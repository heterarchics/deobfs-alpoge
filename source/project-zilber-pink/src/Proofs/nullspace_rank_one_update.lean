import Proofs.lie_bracket_weight_vectors
import Proofs.heisenberg_lie_subalgebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.M
open Matrix almost_complex_lattice_automorphic.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {ϖ m v : ι → ℤ}

theorem transpose_nullspace_preserved_under_update (h : local_solution_data_group_action_analytic_solution Aᵀ v) (i : ι) : local_solution_data_group_action_analytic_solution Aᵀ (v - Pi.single i ((A *ᵥ v) i)) := by
  obtain ⟨j, m, o, rfl⟩ := h
  exact ⟨j, _, o.s m i, by rw [sub_sub, vecMul_transpose, mulVec_sub, mulVec_single_one]; rfl⟩
theorem reduce_dot_product (v w : ι → ℤ) (i : ι) : v ⬝ᵥ (w - Pi.single i (w i) ᵥ* A) = (v - Pi.single i ((A *ᵥ v) i)) ⬝ᵥ w := by
  rw [dotProduct_sub, sub_dotProduct, dotProduct_comm v (_ ᵥ* A), ← dotProduct_mulVec, single_dotProduct, single_dotProduct,
    mul_comm]
theorem transpose_nullspace_preserved_by_integer_update (h : dominant_weight_condition Aᵀ ϖ) (o : weight_lattice_closure A ϖ m) : dominant_weight_condition Aᵀ (ϖ - m ᵥ* A) := by
  induction o with
  | z => rwa [zero_vecMul, sub_zero]
  | s m i _ ih => exact fun v k => by rw [add_vecMul, ← sub_sub, reduce_dot_product]; exact ih _ (transpose_nullspace_preserved_under_update k i)
theorem nilpotent_power_bounded_norm (h : dominant_weight_condition Aᵀ ϖ) (o : weight_lattice_closure A ϖ m) (i : ι) : |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have := transpose_nullspace_preserved_by_integer_update h o _ ⟨i, 0, .z, rfl⟩
  rwa [sub_zero, single_dotProduct, one_mul] at this
theorem orbit_pair_finite (d : A.det ≠ 0) (h : dominant_weight_condition Aᵀ ϖ) : ∃ s : Finset (ι → ℤ), (∀ m, m ∈ s ↔ weight_lattice_closure A ϖ m) ∧
    (∀ m ∈ s, ∀ i, m + Pi.single i ((ϖ - m ᵥ* A) i) ∈ s) ∧ ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have f : {m | weight_lattice_closure A ϖ m}.Finite := ((Set.finite_Icc (-1 : ι → ℤ) 1).preimage (f := fun m => ϖ - m ᵥ* A) fun a _ b _ e =>
    sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).subset fun m o =>
      ⟨fun i => (abs_le.1 (nilpotent_power_bounded_norm h o i)).1, fun i => (abs_le.1 (nilpotent_power_bounded_norm h o i)).2⟩
  exact ⟨f.toFinset, fun _ => f.mem_toFinset, fun m o i => f.mem_toFinset.2 (weight_lattice_closure.s m i (f.mem_toFinset.1 o)),
    fun m o => nilpotent_power_bounded_norm h (f.mem_toFinset.1 o)⟩

theorem modular_instance : m_property := fun 𝔤 _ _ _ _ H r b ϖ h => by
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  have d : b.A.det ≠ 0 := nondegenerate_iff_det_ne_zero.1 b.nondegen
  obtain ⟨s, a, zeta_norm_bounds, extract_witness_from_existential_bounded_field_degree_framework⟩ := orbit_pair_finite d h.2
  obtain ⟨ρ, p, q, -⟩ := projection_pair_data.lie_rep_extension_with_vanishing (e := b.e) (f := b.f) ⟨fun i j => by rw [(b.sl2 j).lie_e_f, b.lie_h_e], fun i j => by
    rw [(b.sl2 j).lie_e_f, b.lie_h_f], b.lie_e_f_ne⟩ d b.A_diag_eq_two (fun i => (b.sl2 i).e_ne_zero)
    (shift_matrices_form_representation b.A_diag_eq_two (cartan_matrix_negative_offdiag_and_positive_definite b).1 zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework) shift_matrix_hermitian_eq_transpose fun x => ⟨x, b.span_ef.ge trivial, by rw [sub_self]; exact zero_mem _⟩
  exact ⟨s, ρ, a, p, fun i => ⟨(q i).1, by rw [(q i).1, (q i).2]⟩⟩
end almost_complex_lattice_automorphic.LT.M
