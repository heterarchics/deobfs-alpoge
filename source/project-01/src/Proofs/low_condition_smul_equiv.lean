import Proofs.dual_paired_basis
import Proofs.abelian_structure_bundle

open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure
open galois_stabilizer_arithmetic hiding algebraic_closure_Q_galois_stabilizer_arithmetic
open algebraic_closure_rationals (algebraic_closure_Q_galois_stabilizer_arithmetic)
open scoped InnerProductSpace
noncomputable section
namespace lattice_reindexing_linear_maps

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : field_structure_def} [NumberField M] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem dual_subgroup_condition.low {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ growth_condition_transcendence_degree_bounds_6 n)} {l : ℕ} {L : AddSubgroup (pair_of_rational_vectors n)}
    (h : dual_subgroup_condition Φ l L) {a : pair_of_rational_vectors n} (ha : a ∈ growth_condition_transcendence_degree_bounds_6 n) : l • a ∈ L := (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := bilinear_form_integer_on_lattice_sigma_decomposition_and_lattice ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change alternating_bilinear_form_on_double n _ _ = alternating_bilinear_form_on_double n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem dual_subgroup_condition.integrality_gluing {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ growth_condition_transcendence_degree_bounds_6 n)} {l : ℕ} {L : AddSubgroup (pair_of_rational_vectors n)}
    (h : dual_subgroup_condition Φ l L) : ∃ T : pair_of_rational_vectors n ≃ₗ[ℚ] pair_of_rational_vectors n,
      (∀ a b, cross_term_matrix (T a) (T b) = cross_term_matrix a b) ∧ ∀ a, T a ∈ L ↔ a ∈ growth_condition_transcendence_degree_bounds_6 n := by
  have hl := h.ne
  have integral_operator_analytic : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ growth_condition_transcendence_degree_bounds_6 n, l • a ∈ L := fun _ => h.low
  obtain ⟨κ, _, _, u, v, G, hG⟩ := existence_of_dual_paired_basis_killing_lattice (β := alternating_bilinear_form_on_double n) (Λ := L) bilinear_form_is_alternating (fun x hx =>
    nondegenerate_on_basis (double_pi_basis n) fun i => by
      have := hx _ (m _ (basis_vectors_in_lattice_sigma_decomposition_and_lattice i))
      rw [map_nsmul, bilinear_form_is_alternating] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (double_pi_basis n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ integral_operator_analytic, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (basis_vectors_in_lattice_sigma_decomposition_and_lattice i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.is_unit_of_is_unit_submodule bilinear_form_is_alternating) sp
  have c := Fintype.card_congr ((double_pi_basis n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (double_pi_basis n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (double_pi_basis n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (double_pi_basis n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (alternating_bilinear_form_on_double n).comp T T = alternating_bilinear_form_on_double n := LinearMap.BilinForm.ext_basis (double_pi_basis n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.psi_alpha]
      simp [alternating_bilinear_form_on_double, double_pi_basis, cross_term_matrix]
    · rw [t1, t2, G.matrix_of_pair_index]
      simp [alternating_bilinear_form_on_double, double_pi_basis, cross_term_matrix, Pi.single_apply, eq_comm]
    · rw [t2, t1, bilinear_form_is_alternating, G.matrix_of_pair_index]
      simp [alternating_bilinear_form_on_double, double_pi_basis, cross_term_matrix, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.second_projection_is_family]
      simp [alternating_bilinear_form_on_double, double_pi_basis, cross_term_matrix])
  replace k : ∀ a b, cross_term_matrix (T a) (T b) = cross_term_matrix a b := fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => lattice_membership_integer_coordinates.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [double_pi_basis_repr, Sum.elim_inl, ← (bilinear_form_on_basis_elements a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (bilinear_form_on_basis_elements a i).2] at hz
      exact ⟨-z, by rw [double_pi_basis_repr, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (double_pi_basis n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := lattice_membership_integer_coordinates.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end lattice_reindexing_linear_maps

end
