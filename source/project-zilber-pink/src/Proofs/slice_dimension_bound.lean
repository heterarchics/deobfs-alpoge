import Proofs.block_diagonal_matrix

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.ultrafilter_limit_structure_probabilistic_independence_bounds_3
open matrix_quadratic_form_bounds Matrix approximation_growth_bounds.U.product_structure_property Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

theorem up (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (choice_b_le_T : transfer_data_structure_lie_adjugation_intertwining) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) : ultrafilter_limit_structure_probabilistic_independence_bounds_3 := by
  intro g j 𝔩 τ₀ p hn hp
  have hs : ∀ i, p i ∈ symm_implies g := fun i => (hp i).1
  have n₁ : ∀ i, compatible_tau_lie 𝔩 (p i) := fun i => ((galois_gl_finite_fiber_3 g 𝔩 τ₀ hn).2.1 _ (hp i)).1
  have ad : ∀ i, good_sequence_properties (minimal_sub_object (p i)) (p i) := fun i => ((choice_cp_log_q_bound g).2.2.2.2 _ (hs i)).1
  have nm : ∀ i, ∀ A ∈ minimal_sub_object (p i), ∀ B ∈ 𝔩, A * B - B * A ∈ 𝔩 := fun i A hA => (𝔩.mem_normalizer_iff A).1
    (((choice_cp_log_q_bound g).2.2.2.2 _ (hs i)).2 _ (((choice_cp_log_q_bound g).2.2.1 𝔩 _).2 (n₁ i).2.2) hA)
  let 𝔥 : Lie (j * g) :=
    { carrier := φ ℚ '' {A | (∀ i, A i ∈ minimal_sub_object (p i)) ∧ ∀ i k, A i - A k ∈ 𝔩}
      add_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        exact ⟨A + B, ⟨fun i => add_mem (a.1 i) (b.1 i), fun i k => by
          rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem (a.2 i k) (b.2 i k)⟩, map_add _ _ _⟩
      zero_mem' := ⟨0, ⟨fun _ => zero_mem _, fun _ _ => by simp⟩, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨A, a, rfl⟩
        exact ⟨c • A, ⟨fun i => (minimal_sub_object (p i)).smul_mem c (a.1 i), fun i k => by
          rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact 𝔩.smul_mem c (a.2 i k)⟩, map_smul _ _ _⟩
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨A * B - B * A, ⟨fun i => (minimal_sub_object (p i)).lie_mem (a.1 i) (b.1 i), fun i k => ?_⟩, by
          rw [map_sub, map_mul, map_mul]; rfl⟩
        convert sub_mem (nm k _ (a.1 k) _ (b.2 i k)) (nm i _ (b.1 i) _ (a.2 i k)) using 1
        simp only [Pi.sub_apply, Pi.mul_apply]
        noncomm_ring }
  have key : ∀ Y : Fin j → matrix_over g ℝ, φ ℝ Y ∈ real_span_lie 𝔥 ↔ (∀ i, Y i ∈ real_span_lie (minimal_sub_object (p i))) ∧ ∀ i k, Y i - Y k ∈ real_span_lie 𝔩 := fun Y => by
    have : ∀ l : ℝ →ₗ[ℚ] ℚ, (φ ℝ Y).map l ∈ 𝔥 ↔ (∀ i, (Y i).map l ∈ minimal_sub_object (p i)) ∧ ∀ i k, (Y i - Y k).map l ∈ 𝔩 := fun l => by
      rw [block_diagonal_map _ _ (map_zero l)]
      simp only [Matrix.map_sub _ (map_sub l)]
      exact (block_diagonal_injective _).mem_set_image
    simp only [toR_mem_span_toR, this]
    exact ⟨fun h => ⟨fun i l => (h l).1 i, fun i k l => (h l).2 i k⟩, fun h l => ⟨fun i => h.1 i l, fun i k => h.2 i k l⟩⟩
  have le : minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing p) ≤ 𝔥 := sInf_le (show cast_to_complex (reindex_family_via_equiv_structure_transfer_via_reindexing p) ∈ real_span_lie 𝔥 by
    rw [block_diag_real_map_decomposition hs, key]
    exact ⟨fun i => (ad i).2.2, fun i k => by simpa using sub_mem (hp i).2 (hp k).2⟩)
  let T := (real_span_lie 𝔥 ⊓ mono_order (reindex_family_via_equiv_structure_transfer_via_reindexing p)).comap (φ ℝ).toLinearMap
  have h₁ : finrank ℝ ↥(real_span_lie (minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing p)) ⊓ mono_order (reindex_family_via_equiv_structure_transfer_via_reindexing p)) ≤ finrank ℝ T := by
    refine (Submodule.finrank_mono fun X hX => ?_).trans (T.finrank_map_le (φ ℝ).toLinearMap)
    obtain ⟨Y, rfl⟩ : X ∈ LinearMap.range (φ ℝ).toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨A, -, rfl⟩, rfl⟩; exact ⟨_, (block_diag_toR_commutes A).symm⟩) (integral_form_monotone le hX.1)
    exact ⟨Y, ⟨integral_form_monotone le hX.1, hX.2⟩, rfl⟩
  have inf : ∀ i Y, Y ∈ real_span_lie 𝔩 → Y ∈ real_span_lie (minimal_sub_object (p i)) → Y ∈ real_span_lie (𝔩 ⊓ minimal_sub_object (p i)) := fun i Y a b =>
    (toR_mem_span_toR _ _).2 fun l => ⟨(toR_mem_span_toR _ _).1 a l, (toR_mem_span_toR _ _).1 b l⟩
  have h₂ : ∀ i, finrank ℝ ↥(real_span_lie (𝔩 ⊓ minimal_sub_object (p i)) ⊓ mono_order (p i)) ≤
      2 * finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (minimal_sub_object (p i)) (p i)) := fun i => by
    obtain ⟨-, -, a, b⟩ := (choice_b_le_T g _ (hs i)).2.2.2 (𝔩 ⊓ minimal_sub_object (p i)) ⟨hs i, fun A hA => hn.2.1 A hA.1, fun A hA =>
      inf i _ ((n₁ i).2.2 A hA.1) (((lie_algebra_decomp g _).2.1 _ (ad i)).1.2.2 A hA.2)⟩
    have m : ∀ 𝔪, 𝔩 ⊓ minimal_sub_object (p i) ≤ 𝔪 → slice (𝔩 ⊓ minimal_sub_object (p i)) (p i) ≤ slice 𝔪 (p i) := fun 𝔪 h =>
      Submodule.span_mono fun s hs => ⟨hs.1, Submodule.span_mono (Set.image_mono h) hs.2⟩
    rw [b, ← a]
    exact Nat.mul_le_mul_left 2 (Submodule.finrank_mono (le_inf (m _ inf_le_left) (m _ inf_le_right)))
  have h₃ : finrank ℝ T ≤ 4 * g ^ 2 + ∑ i, finrank ℝ ↥(real_span_lie (𝔩 ⊓ minimal_sub_object (p i)) ⊓ mono_order (p i)) := by
    rcases j with _ | j
    · exact finrank_zero_of_subsingleton.trans_le (Nat.zero_le _)
    let π : T →ₗ[ℝ] matrix_over g ℝ := (LinearMap.proj 0).comp T.subtype
    rw [← π.finrank_range_add_finrank_ker, ← finrank_pi_fintype]
    refine Nat.add_le_add ((Submodule.finrank_le _).trans_eq (by simp [finrank_matrix]; ring))
      (LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun i => LinearMap.codRestrict _
        ((LinearMap.proj i).comp (T.subtype.comp (LinearMap.ker π).subtype)) fun Y => ?_) fun Y Z h =>
          Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))))
    obtain ⟨a, b⟩ := (key _).1 Y.1.2.1
    have := b i 0
    rw [show Y.1.1 0 = 0 from Y.2, sub_zero] at this
    exact ⟨inf i _ this (a i), (block_diag_lattice_membership_iff hs _).1 Y.1.2.2 i⟩
  have h₄ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₂ i
  rw [← Finset.mul_sum] at h₄
  unfold sd product_height
  omega
theorem down_lemma (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (choice_b_le_T : transfer_data_structure_lie_adjugation_intertwining) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (lie_algebra_decomp : axiom_dimension_formula) : main_conjecture_implies_slice_dimension_bound := fun _ => up choice_cp_log_q_bound choice_b_le_T galois_gl_finite_fiber_3 lie_algebra_decomp

end approximation_growth_bounds.U.ultrafilter_limit_structure_probabilistic_independence_bounds_3
