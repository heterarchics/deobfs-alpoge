import Proofs.lattice_embedding_galois

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace diophantine_approximation_bounds_7.lie_subalgebra_derived_set_decompositions
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A
open NormedSpace (exp)
variable {m : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {L' : structure_alt_jac m} {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} {J' : vec_2 m ℝ}

theorem matrix_lie_algebra_image_characterization {Φ : Matrix (Fin D.n) (Fin m) ℝ} (h : y ∈ D.X) (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad D.L ℝ (Φ *ᵥ x) * Φ) (z : ad D.L ℝ (y - Φ *ᵥ J') * Φ = 0) (cn : ∀ x, ad L' ℝ x = 0 → x = 0)
    {V W : Submodule ℝ (vec_2 D.n ℝ)} (uniform_exponent_for_power_equality_in_number_fields : ∀ x, x ∈ V ↔ ∃ u, Φ *ᵥ u = x) (l : V ≤ W) (m : y ∈ W) (b : ∀ x ∈ W, ∀ x' ∈ W, ad D.L ℝ x *ᵥ x' ∈ V) :
    J' ∈ special_mu_set L' ∧ (fun x => Φ *ᵥ x + (y - Φ *ᵥ J')) '' affine_set L' J' = {x ∈ D.X | x - y ∈ W} := by
  have p : ∀ u, Φ *ᵥ u + (y - Φ *ᵥ J') ∈ special_mu_set D.L → u ∈ special_mu_set L' := fun u i => pull {()} (R := fun _ => Φ) i (fun _ => hr)
    (fun _ => by rw [ad_additive_adjoint_structure_constants, Matrix.add_mul, z, add_zero, hr]) (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans
      (mulVec_zero _).symm)) cn
  have h₀ : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
  have h' := p J' (by rwa [add_sub_cancel])
  have teichmuller_lift_zero_teichmuller_lift_aggregation : D.X = real_to_complex D.L y '' reindex_family_via_equiv_structure_transfer_via_reindexing D.L y := (connectedComponentIn_eq h).trans (complexify_cone_eq_image h₀).1
  refine ⟨h', Set.Subset.antisymm ?_ fun x ⟨a, c⟩ => ?_⟩
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (complexify_cone_eq_image h').1.le a
    obtain ⟨Y, -, d, -⟩ := exp_map_from_set_membership h' c
    refine ⟨?_, l ((uniform_exponent_for_power_equality_in_number_fields _).2 ⟨real_to_complex L' J' b - J', by rw [mulVec_sub]; beta_reduce; abel⟩)⟩
    have := exp_eigenvector_central_idempotent_decomposition (show ad D.L ℝ (Φ *ᵥ Y) *ᵥ (y - Φ *ᵥ J') = (0 : ℝ) • _ by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, z, zero_mulVec, neg_zero, zero_smul])
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← matrix_intertwines_exp (hr Y), ← mulVec_mulVec, ← d] at this
    convert exp_ad_preserves_set (Φ *ᵥ Y) h using 1
    exact (add_comm _ _).trans (eq_add_of_sub_eq this).symm
  obtain ⟨ψ, e⟩ := Φ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have k : ∀ c ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D.L y ∩ V, Φ *ᵥ (ψ (real_to_complex D.L y c - y) + J') + (y - Φ *ᵥ J') = real_to_complex D.L y c := fun c i => by
    obtain ⟨u, t⟩ := (uniform_exponent_for_power_equality_in_number_fields _).1 ((ad_stability_submodule_membership h₀ i.1 (fun u s v t => b u (l s) v (l t)) fun u s => b y m u (l s)).2 i.2)
    rw [mulVec_add, ← t, show ψ (Φ *ᵥ u) = u from LinearMap.congr_fun e u, t]
    abel
  obtain ⟨c', d, rfl⟩ := teichmuller_lift_zero_teichmuller_lift_aggregation.le a
  have i := b y m _ (l (b y m _ ((ad_stability_submodule_membership h₀ d (fun u s v t => l (b u s v t)) fun u s => l (b y m u s)).1 c)))
  replace i : c' ∈ V := by
    have t : left_mult_conjugation D.L y *ᵥ c' = -c' := d.1
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec] at t
    rw [show c' = -(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ c') by linear_combination (norm := module) (2 : ℝ)⁻¹ • t]
    exact neg_mem i
  refine ⟨_, ((cayley_domain_convex.inter V.convex).isPreconnected.image (fun c => ψ (real_to_complex D.L y c - y) + J') fun c i =>
    ((ψ.continuous_of_finiteDimensional.continuousAt.comp ((cayley_transform_continuous_at_simultaneous_diagonalization_lie i.1).sub continuousAt_const)).add
      continuousAt_const).continuousWithinAt).subset_connectedComponentIn ⟨0, ⟨(cayley_zero_in_domain h₀).1, V.zero_mem⟩, ?_⟩
    (Set.image_subset_iff.2 fun c i => p _ ((k c i).symm ▸ connectedComponentIn_subset _ _ (teichmuller_lift_zero_teichmuller_lift_aggregation.ge ⟨c, i.1, rfl⟩))) ⟨c', ⟨d, i⟩, rfl⟩, k c' ⟨d, i⟩⟩
  simp [← (cayley_zero_in_domain h₀).2]
theorem ad_action_in_span : ∀ x ∈ real_span_lie U, ∀ x' ∈ real_span_lie U, ad D.L ℝ x *ᵥ x' ∈ real_span_lie (D.shift_deriv U) :=
  ad_real_span_pair_closure fun x a x' b => coe_mem_real_span (Submodule.subset_span ⟨x, a, x', b, rfl⟩)
theorem lie_sub_of_sub (h : D.Sub U) : Lie.Sub D.L (cons_bit U) := fun x a w b => (Submodule.span_le (p := (cons_bit U).comap ((B D.L).flip w))).2
  (Set.forall_mem_image.2 fun u c => (Submodule.span_le (p := (cons_bit U).comap (B D.L (unit_conjugate (int_to_rat_coe u))))).2 (Set.forall_mem_image.2 fun v d =>
    show B D.L (unit_conjugate (int_to_rat_coe u)) (unit_conjugate (int_to_rat_coe v)) ∈ cons_bit U by rw [← real_embed_preserves_ad, ad_real_mulVec_coe]; exact Submodule.subset_span ⟨_, h u c v d, rfl⟩) b) a
variable (h : D.good_sequence_properties U y)
include h
theorem derived_set_subset_original : D.shift_deriv U ≤ U := Submodule.span_le.2 fun _ ⟨x, a, x', b, e⟩ => e ▸ h.2.1 x a x' b
theorem derived_set_satisfies_predicate : D.compatible_tau_lie (D.shift_deriv U) y := ⟨h.1, fun x a x' b => Submodule.subset_span ⟨x, derived_set_subset_original h a, x', derived_set_subset_original h b, rfl⟩,
  fun _ a => ad_action_in_span y h.2.2 _ (coe_mem_real_span (derived_set_subset_original h a))⟩
theorem decomposition_via_derived_set {u} (m : u ∈ real_span_lie U) : ∃ b ∈ real_span_lie (D.shift_deriv U), u - b ∈ real_span_lie (U ⊓ D.exists_commute U) := by
  obtain ⟨b, i, j⟩ := orthogonal_complement_projection _ (nondegenerate_on_span (derived_set_satisfies_predicate h)) u
  have k := sub_mem m (real_span_mono.2 (derived_set_subset_original h) i)
  exact ⟨b, i, real_span_inf.ge ⟨k, mem_span_iff_ad_zero.2 fun x a => nondegenerate_on_span (strong_implies_weak_condition h) _ (sub_implies_lie_sub h.2.1 x a _ k) fun x' a' => by
    rw [ad_skew_orthogonality, j _ (ad_action_in_span x a x' a'), neg_zero]⟩⟩
theorem faithfulness_of_adjoint_on_derived_set {w} (m : w ∈ real_span_lie (D.shift_deriv U)) (c : ∀ x ∈ real_span_lie (D.shift_deriv U), ad D.L ℝ w *ᵥ x = 0) : w = 0 := by
  have k : ∀ u ∈ real_span_lie U, ad D.L ℝ u *ᵥ w = 0 := fun u a => by
    obtain ⟨b, i, j⟩ := decomposition_via_derived_set h a
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← sub_add_cancel u b, mulVec_add, c b i, mem_span_iff_ad_zero.1 (real_span_inf.le j).2 w (real_span_mono.2 (derived_set_subset_original h) m), add_zero, neg_zero]
  refine nondegenerate_on_span (derived_set_satisfies_predicate h) w m fun x a => (toBilin'_apply' _ _ _).symm.trans
    ((real_span_le_iff (W := LinearMap.ker (toBilin' (transpose_relation D.L ℝ) w))).2 (fun v i => ?_) a)
  induction i using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨x, a, x', -, rfl⟩ := e
    rw [LinearMap.mem_ker, toBilin'_apply', ← ad_real_mulVec_coe, ← neg_eq_zero, ← ad_skew_orthogonality, k _ (coe_mem_real_span a), zero_dotProduct]
  | zero => exact (show int_to_rat_coe 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
  | add _ _ _ _ a b => exact coe_add_2 _ _ ▸ add_mem a b
  | smul t v _ a => exact (show int_to_rat_coe (t • v) = (t : ℝ) • int_to_rat_coe v from funext fun _ => Rat.cast_mul _ _) ▸ Submodule.smul_mem _ _ a
end diophantine_approximation_bounds_7.lie_subalgebra_derived_set_decompositions
