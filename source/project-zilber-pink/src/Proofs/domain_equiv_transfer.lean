import Proofs.automorphic_transfer_hypotheses_2
import Proofs.lie_algebra_group_action
import Proofs.bounded_lattice_approximation_2
import Proofs.coproduct_map_properties
import Proofs.congruence_subgroup_action

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.kernel_structure_data_valuation_integrality_spectral
open almost_complex_lattice_automorphic augmented_filter_structure Matrix almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4

theorem domain_equiv_map_iff (x : full_theorem_hypotheses) {D : data_bundle_almost_complex_lattice_automorphic} {γ : gl_int D.n} (h : γ ∈ D.tag_of 1) (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) :
    D.good_sequence_properties U y ↔ D.good_sequence_properties (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) := by
  have f : ∀ γ ∈ D.tag_of 1, ∀ U y, D.good_sequence_properties U y → D.good_sequence_properties (U.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) := fun γ h U y a =>
    let n := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank (((x.lv D 1).1 γ).1 h).1 (bounded_lattice_approximation.strong_implies_weak_condition a)).1
    ⟨n.1, n.2.1, bounded_lattice_approximation.span_membership_under_map a.2.2⟩
  have i : int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
    rw [γ.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _))
  refine ⟨f γ h U y, fun a => ?_⟩
  have := f _ (inv_mem h) _ _ a
  rwa [transfer_structure_congruence.action_inv_right, ← Submodule.map_comp, ← mulVecLin_mul, i, mulVecLin_one, Submodule.map_id] at this

theorem transfer_existence_from_elements (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (t : local_contractibility) : transfer_existence_property := by
  intro g r B 𝔲 E₂ e₂ 𝔥 G γ δ hδ pd hγ sat
  obtain ⟨m1, double_poly_map, -⟩ := a.l.pair_product_compat g r g r
  obtain ⟨β, bound_iterated, -, k_leq_R_bound⟩ := double_poly_map 1 γ (fun _ => one_mulVec _) hγ
  obtain ⟨witness_lie, matrix_conjugate⟩ := theta_series_lie_algebra.exists_equivariant_conjugate a.G β 𝔥
  have k : ∀ s, ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔥 (theta_series_lie_algebra.combine_integrals s T) ↔ theta_series_lie_algebra.good_sequence_properties witness_lie (theta_series_lie_algebra.combine_integrals s (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T)) := fun s T hT => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := ((theta_series_lie_algebra.approx_trace_zero a.G a.l bound_iterated matrix_conjugate).2.2 _ h.1).2.1 h
      rwa [k_leq_R_bound s ((m1 _ _).1.1 h.1).1 T hT, theta_series_lie_algebra.gl_rep_one] at this
    · have s0 := ((m1 _ _).1.1 h.1).1
      have e := k_leq_R_bound s s0 T hT
      rw [theta_series_lie_algebra.gl_rep_one] at e
      have := ((theta_series_lie_algebra.approx_trace_zero a.G a.l (theta_series_lie_algebra.units_inv a.l bound_iterated) (theta_series_lie_algebra.divisibility_symmetry β matrix_conjugate)).2.2 _ h.1).2.1 h
      rwa [← e, theta_series_lie_algebra.action_inv_right a.G a.l bound_iterated ((m1 _ _).1.2 ⟨s0, hT⟩)] at this
  have i := theta_series_lie_algebra.units_inv a.l hγ
  have k' : ∀ s, ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, theta_series_lie_algebra.good_sequence_properties 𝔥 (theta_series_lie_algebra.combine_integrals s (matrix_quadratic_form_bounds.multiplicative_action_instance γ⁻¹.1 T)) ↔ theta_series_lie_algebra.good_sequence_properties witness_lie (theta_series_lie_algebra.combine_integrals s T) := fun s T hT => by
    have := theta_series_lie_algebra.action_inv_right a.G a.l i hT
    rw [inv_inv] at this
    rw [k s _ (theta_series_lie_algebra.group_action_preserves_subset a.G a.l i hT), this]
  obtain ⟨η, h1, -, h2, -⟩ := (t g r B).1 γ hγ δ hδ
  obtain ⟨ε, e⟩ := (y.lp _ _ _ e₂ pd).2.1 1 η
  have ac : ∀ p q, multiplicative_action_instance ε (transfer_structure_congruence.probability_x e₂ p q) = transfer_structure_congruence.probability_x e₂ p (multiplicative_action_instance η q) := fun p q => by rw [gamma_eval_pair_compat e, bounded_lattice_approximation.gl_rep_one]
  have l1 : ε ∈ E₂.tag_of 1 := Subgroup.subset_closure ⟨⟨fun z => by
    obtain ⟨c, d, rfl⟩ := coprod_map_surjective e₂ z
    rw [e, block_matrix_mul_vec_equivalence_block_matrix_properties, pd.1, pd.1, block_matrix_mul_equivalence_block_matrix_properties, block_matrix_mul_equivalence_block_matrix_properties, h1.1, Units.val_one, one_mulVec, one_mul, mul_one], Set.Subset.antisymm (by
      rintro _ ⟨z, u, rfl⟩
      obtain ⟨p, q, rfl⟩ := coprod_map_surjective e₂ z
      rw [ac]
      exact (pd.2.1 _ _).2 (((pd.2.1 p q).1 u).imp_right (bounded_lattice_approximation.action_preserves_parabolic h1))) fun z u => by
      obtain ⟨p, q, rfl⟩ := coprod_map_surjective e₂ z
      obtain ⟨q, v, rfl⟩ := h1.2.ge ((pd.2.1 p q).1 u).2
      exact ⟨_, (pd.2.1 p q).2 ⟨((pd.2.1 _ _).1 u).1, v⟩, ac p q⟩⟩, fun _ _ => one_dvd _⟩
  refine ⟨witness_lie, G.map (int_vec_to_rat ε).mulVecLin, fun T T' h Z u Z' u' => ?_, fun p z hz => and_congr (k _ _ hz.1) ?_⟩
  · have n := ((m1 _ _).1.1 h.1).2
    exact (k' Z Z' u'.1).1 (sat T _ ((k' T T' n).2 h) Z u _ (((theta_series_lie_algebra.approx_trace_zero a.G a.l i ((a.l.h_symplectic_axioms g r _
      ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 _ i).1).2.1 𝔲)).2.2 T' n).2.2.1.le ⟨Z', u', rfl⟩))
  · rw [domain_equiv_map_iff x l1, ac, (h2 z hz).2]
end automorphic_transfer_framework.kernel_structure_data_valuation_integrality_spectral
