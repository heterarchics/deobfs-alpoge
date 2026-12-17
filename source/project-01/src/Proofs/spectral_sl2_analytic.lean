import Proofs.spectral_operator_sl2
import Proofs.orthonormal_projection_bounds

open Filter Topology UniformSpace
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem theorem_implication_chain_spectral_sl2_analytic_4 : spectral_decomposition_axioms → structural_identities_prop → domain_invariance_prop → orthogonal_complement_solvability_prop → basis_characterization_prop := by
  intro coproduct_left_inclusion coeff_sum_expand_via_transition str lift_matrix_equation S _ _ P hP r b ⟨hb, sp⟩
  obtain ⟨bounding_sequence, e, e', -, -, -, mul_height_exp_bound_algebraic_dependence_transfer_3, -, -, -, -, -, -, -, -, ad, -⟩ := coeff_sum_expand_via_transition S P hP.1
  obtain ⟨s1, s2⟩ := str S P hP
  have group_span_via_action := lift_matrix_equation S P hP
  have exponent_phase : auxiliary_data_transcendence_bounded_freeness P.d P.d' := fun u v => by
    rw [e', LinearMap.add_apply, inner_add_right, ← bounding_sequence.h_weight_split u v, ← bounding_sequence.adj u v, ← inner_add_left]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun e u)
  have lower_half_digit : ∀ y ∈ P.adjoin_algebraic_of_algebraically_independent, ∀ i, y.completion (b i) ∈ Submodule.span ℂ (Set.range b) := fun y m i =>
    sp.ge (s2 y m _ (sp.le (Submodule.subset_span ⟨i, rfl⟩)))
  have mu := fun y (m : y ∈ P.adjoin_algebraic_of_algebraically_independent) => (ad y m).elim fun y' h => polynomial_structure_invariance.mul hb (y := y) (y' := y') h.2.symm (lower_half_digit y m) (lower_half_digit y' h.1) (self_matrix_representation b) fun _ => rfl
  have m1 : self_matrix_representation b 1 = 1 := Matrix.ext fun i j => (congrArg (⟪b i, ·⟫_ℂ) (polynomial_structure_invariance.completion_of_identity_is_identity (b j))).trans (orthonormal_iff_ite.1 hb i j)
  have nilpotent_part_in_domain : P.N ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (Or.inl rfl)
  have left_mul_end : P.L ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have h_lambda_in_adjoin : P.Λ ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have prime_ideal := (polynomial_structure_invariance.height_aeval_T (self_matrix_representation b) m1 (T := P.T) fun x => ((mu _ (add_mem nilpotent_part_in_domain (P.adjoin_algebraic_of_algebraically_independent.smul_mem (sub_mem left_mul_end h_lambda_in_adjoin) _))).1 x).2).2
  have wt : ∀ X c, weight_data P.h X c → weight_data (self_matrix_representation b P.h) (self_matrix_representation b X) c := fun X c h => by
    unfold weight_data at h ⊢
    rw [← ((mu _ mul_height_exp_bound_algebraic_dependence_transfer_3).1 X).1, ← ((mu _ mul_height_exp_bound_algebraic_dependence_transfer_3).1 X).2, ← map_sub, h, map_smul]
  have st : ∀ k ∈ Submodule.span ℂ (Set.range b), ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k) ∧
      (Tendsto (fun j => P.d_plus (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 (s j)) atTop (𝓝 0)) ∧
        Tendsto (fun j => P.d_minus (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.neg_composite_sigma_hodge_spectral_operators_and_structures_3 (s j)) atTop (𝓝 0) := fun k m => by
    obtain ⟨s, h1, h2⟩ := (s1 k).1.1 (sp.le m)
    exact ⟨s, h1, ⟨h2 _ (by simp), h2 _ (by simp)⟩, h2 _ (by simp), h2 _ (by simp)⟩
  have transition_matrix_entry : ∀ X ∈ [(P.d, P.d'), (P.d_plus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_2), (P.d_minus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_3)], ∀ a ∈ (Submodule.span ℂ (Set.range b))ᗮ, operator_data_spectral_sl2_analytic.is_orthogonal_family X.2 a →
      ∃ s : ℕ → S, Tendsto (fun j => ((X.1 (s j) : S) : Completion S)) atTop (𝓝 a) := fun X m a upper_half_digit p => by
    obtain ⟨u, -, s, -, h⟩ := group_span_via_action a (sp ▸ upper_half_digit) X m p
    exact ⟨s, h⟩
  refine ⟨?_, m1, mu, fun x x' h => Matrix.ext fun i j => (polynomial_structure_invariance.adjoint_extends_to_completion h (b i) (b j)).symm.trans (inner_conj_symm _ _).symm, ?_, ?_,
    ⟨?_, wt _ _ hP.1.sl.hL, wt _ _ hP.1.sl.hΛ, ?_⟩, fun u => ?_, fun x β => polynomial_structure_invariance.bound hb _ _ (polynomial_structure_invariance.completion_norm_bound x) β, ?_, fun s z t => ⟨polynomial_structure_invariance.adjoint_kernel_orthogonality exponent_phase ?_, polynomial_structure_invariance.adjoint_kernel_orthogonality exponent_phase.symm z⟩⟩
  · rw [← sp, finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]
  · exact (prime_ideal _).symm.trans ((congrArg (self_matrix_representation b) hP.1.subring_of_pairs).trans (map_zero _))
  · exact (map_sum (self_matrix_representation b) _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (prime_ideal _)))
  · rw [← ((mu _ left_mul_end).1 _).1, ← ((mu _ left_mul_end).1 _).2, ← map_sub, hP.1.sl.commutator_eq_h]
  · obtain ⟨n, hn⟩ := hP.1.sl.nil
    exact ⟨n, by rw [← (polynomial_structure_invariance.height_aeval_T (self_matrix_representation b) m1 fun x => ((mu _ h_lambda_in_adjoin).1 x).2).1, hn, map_zero]⟩
  · rw [← sp]
    exact ⟨(polynomial_structure_invariance.size hb u).1, (polynomial_structure_invariance.size hb u).2, polynomial_structure_invariance.mem_d_iff u⟩
  · refine List.forall_mem_cons.2 ⟨polynomial_structure_invariance.main_comparison hb exponent_phase (fun k m => (st k m).imp fun s h => ⟨h.1, ?_, ?_⟩) (transition_matrix_entry (P.d, P.d') (.head _)), List.forall_mem_cons.2
      ⟨polynomial_structure_invariance.main_comparison hb bounding_sequence.h_weight_split (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.1⟩) (transition_matrix_entry (P.d_plus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_2) (.tail _ (.head _))), List.forall_mem_singleton.2
        (polynomial_structure_invariance.main_comparison hb bounding_sequence.adj (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.2⟩) (transition_matrix_entry (P.d_minus, P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) (.tail _ (.tail _ (.head _)))))⟩⟩
    · have := h.2.1.1.add h.2.2.1
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e _).symm
    · have := h.2.1.2.add h.2.2.2
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e' _).symm
  · have : P.σ s = (-1 : ℂ) ^ 0 • s := ((coproduct_left_inclusion _ P.n P.T).2.2.2 S polynomial_structure_invariance.sq_2 0 s (Nat.zero_le _) (t.trans (by simp [pair_index_to_nat]))).2
    show -(P.σ (P.d (P.σ s))) = 0
    rw [this, map_smul, z, smul_zero, map_zero, neg_zero]

end ideal_saturation_main_theorems.spectral_sl2_analytic
