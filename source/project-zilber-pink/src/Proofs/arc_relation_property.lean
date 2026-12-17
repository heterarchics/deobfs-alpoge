import Proofs.matrix_eigenvalue_identities

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y b : vec_2 D.n ℝ} {w : vec_2 D.n ℂ}

theorem arc_relation_property_instance : N.arc_relation_property := fun D => ⟨fun y h => by
  have p := X_mem_domain_of_L h
  have k : ∀ x ∈ D.X, ∃ b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D.L y, real_to_complex D.L y b = x := fun x m => (complexify_cone_eq_image p).1.le ((on_X_is_X h).ge m)
  have c : Continuous D.pm := by
    have : Continuous D.embed_right_real := continuous_ad_D_L_R.comp (real_to_complex_linear_map_simultaneous_diagonalization_lie _).continuous_of_finiteDimensional
    unfold data_bundle_almost_complex_lattice_automorphic.pm
    fun_prop
  refine ⟨fun x m => ?_, fun x m => ?_⟩ <;> obtain ⟨b, q, rfl⟩ := k x m
  · have a := ContinuousAt.comp (f := fun x => D.pm x * D.pm y + (1 - D.pm x) * (1 - D.pm y))
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (pm_det_nonzero p q).isUnit.unit)) (by fun_prop)
    exact (((Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.comp
      (a.prodMk (c.matrix_mulVec continuous_const).continuousAt)).const_smul I).continuousWithinAt
  rw [co_equals_lie p q]
  refine ⟨eigenvector_neg_I_pm (eigenvalue_neg_I_lie q.1), holds_for_lie h q, pm_det_nonzero p q, fun O o => ?_⟩
  obtain ⟨O', o', s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 o
  have r : Filter.Tendsto (fun (ξ : vec_2 D.n ℂ) i => (ξ i).re) (𝓝 (Lie.evaluated_family_in_kernel D.L y b)) (𝓝 b) :=
    Continuous.tendsto' (by fun_prop) _ _ (real_part_of_lie_is_b y b)
  filter_upwards [nhdsWithin_le_nhds (r ((cayley_transform_continuous_at_simultaneous_diagonalization_lie q).preimage_mem_nhds o')), nhdsWithin_le_nhds (r (set_is_neighborhood p q)),
    self_mem_nhdsWithin] with ξ a1 a2 a3
  obtain ⟨u, v⟩ := real_part_reconstruction (negative_eigenvalue_identity p a3)
  exact ⟨_, s ⟨a1, (holds_for_lie h (a2 u)).1⟩, (co_equals_lie p (a2 u)).trans v⟩, exp_ad_preserves_data_structure D⟩


end almost_complex_lattice_automorphic.L
