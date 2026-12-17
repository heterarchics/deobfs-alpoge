import Proofs.theta_abelian_heights
import Proofs.homogeneous_scaling_vanishing
import Proofs.integral_closure_analytic
import Proofs.slice_differentiable_analytic
set_option autoImplicit false

noncomputable section
open MvPolynomial

theorem theta_abelian_variety_heights.P.swap_sum_components (resolution_transfer_to_subfield : theta_abelian_variety_heights.subgroup_bound_via_pairing) : theta_abelian_variety_heights.bounded_height_difference := by
  intro E I I' J _ _ _ _ _ _ e α β f C ha hb kernel_nonzero hf hC hcov
  let γ : E → I ⊕ I' → ℂ := fun z => Sum.elim (α z) (β z)
  have hγ : ∀ z, γ z ≠ 0 := fun z h => (kernel_nonzero z).1 (funext fun i => congrFun h (Sum.inl i))
  have hcs : ring_automorphism_lifting.K.multi_cone_structure (J := Unit) (ι := fun _ => J) Set.univ (fun _ => f) :=
    { isOpen := hf.isOpen
      conn := hf.conn
      and_of_pred := fun _ => hf.and_of_pred
      ne := fun u hu _ => hf.ne u hu
      compact_set_of_matrices := by
        obtain ⟨K, h1, h2, h3⟩ := hf.compact_set_of_matrices
        refine ⟨K, h1, h2, fun u hu => ?_⟩
        obtain ⟨k, hk, c, hc⟩ := h3 u hu
        exact ⟨k, hk, fun _ => ⟨c, hc⟩⟩
      injective_linear_preserves_rank := fun u hu t ht => by
        obtain ⟨c, hc⟩ := ht ()
        exact hf.injective_linear_preserves_rank u hu t c hc }
  obtain ⟨S₀, h_regulator_bound⟩ := ring_automorphism_lifting.K.multi_cone_structure.finite_polynomial_characterization_with_compactness (J := Unit) (ι := fun _ => I ⊕ I') (f := fun _ => γ) hcs
    (fun _ => ring_automorphism_lifting.K.analytic_on_nhd_of_differentiable isOpen_univ (theta_abelian_variety_heights.P.ultraproduct_valuation_hierarchy.differentiable_sum_elim ha hb).differentiableOn)
    (fun u _ _ => hγ u) ⟨C, hC, Set.subset_univ _, fun u _ => by
      obtain ⟨w, hw, c, c', h1, h2, h3⟩ := hcov u
      refine ⟨w, hw, fun _ => ⟨c, funext fun i => ?_⟩, fun _ => ⟨c', h3⟩⟩
      rcases i with i | i
      · exact congrFun h1 i
      · exact congrFun h2 i⟩
  obtain ⟨B, hB⟩ := resolution_transfer_to_subfield I I' e {P | (∃ n, P.IsHomogeneous n) ∧ ∀ z, eval (γ z) P = 0} (fun P hP => hP.1) (by
    intro y hy h0
    by_contra hy0
    have hm : ring_automorphism_lifting.K.katznelson_vanishing_condition (J := Unit) (ι := fun _ => I ⊕ I') (RingHom.id ℂ) S₀ (fun _ => y) := by
      intro c m hm
      refine (theta_abelian_variety_heights.P.ultraproduct_valuation_hierarchy.eval2_sigma_rename_eq_eval_scaled m c y).trans ?_
      refine theta_abelian_variety_heights.P.ultraproduct_valuation_hierarchy.scaling_extension_via_homogeneous γ y (fun P h1 h2 => hy P ⟨h1, h2⟩) _ (fun z c' => ?_) _
      have h1 := (h_regulator_bound (fun _ => γ z) (fun _ => hγ z)).2
        ⟨z, Set.mem_univ _, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun _ => c') m hm
      exact (theta_abelian_variety_heights.P.ultraproduct_valuation_hierarchy.eval2_sigma_rename_eq_eval_scaled m (fun _ => c') (γ z)).symm.trans h1
    obtain ⟨u, -, hu⟩ := (h_regulator_bound (fun _ => y) (fun _ => hy0)).1 hm
    obtain ⟨c, hc⟩ := hu ()
    have hc' : y = c • γ u := hc
    have hc0 : c ≠ 0 := fun h => hy0 (by rw [hc', h, zero_smul])
    rcases h0 with h0 | h0
    · refine (kernel_nonzero u).1 (funext fun i => ?_)
      have h1 : y (Sum.inl i) = 0 := congrFun h0 i
      have h2 : y (Sum.inl i) = c * α u i := congrFun hc' (Sum.inl i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0
    · refine (kernel_nonzero u).2 (funext fun i => ?_)
      have h1 : y (Sum.inr i) = 0 := congrFun h0 i
      have h2 : y (Sum.inr i) = c * β u i := congrFun hc' (Sum.inr i)
      exact (mul_eq_zero.1 (h2.symm.trans h1)).resolve_left hc0)
  refine ⟨B, fun z a b s t h1 h2 => hB a b s t ?_ fun P hP => ?_⟩
  · rw [← h1]
    exact (kernel_nonzero z).1
  · rw [← h1, ← h2]
    exact hP.2 z
