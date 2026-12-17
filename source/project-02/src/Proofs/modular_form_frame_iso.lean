import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem modular_form_frame_isomorphism_consequence : full_axioms_to_frame_compat_prop := by
  intro conditional_select _ proj_omega_action en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ f' f₁' h' h₁'
  have fin (L : ℕ) : (clamped_quantized_step X b L).Finite := by
    obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
    exact hQ ▸ Set.finite_range Q
  let W : Set K := ({X.x} ∪ (Set.range f' ∪ Set.range f₁')) ∪
    ⋃ w ∈ weight_set n₀ n₁, Set.range (e w) ∪ Set.range fun j => X.D (e w j)
  have hW : W.Finite := ((Set.finite_singleton _).union ((Set.finite_range _).union (Set.finite_range _))).union
    ((weight_set n₀ n₁).finite_toSet.biUnion fun w _ => (Set.finite_range _).union (Set.finite_range _))
  have morphism_evaluation_at_points := ((Set.finite_range b).union ((Set.finite_range fun x : Fin r × Fin s => u x.1 x.2).union
    (Set.finite_range fun x : Fin r × Fin (dim g 2) => prod_mk_2 X b (u x.1) (e 2 x.2)))).union
    (((fin L).union ((fin L').union (fin L₁))).image2 (fun P φ => P.val φ) hW)
  refine ⟨morphism_evaluation_at_points.toFinset, fun T hT A q c M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ hq hc D hD h_open_cover_2 => ?_⟩
  subst hD
  simp only [Set.Finite.mem_toFinset] at hT
  obtain ⟨g1, g2, galois_factor_multiplicative⟩ : Set.range Q = clamped_quantized_step X b L ∧ Set.range Q' = clamped_quantized_step X b L' ∧ Set.range Q₁ = clamped_quantized_step X b L₁ := h_open_cover_2.clamped_quantized_step
  have v1 (j φ) (h : φ ∈ W) : (Q j).val φ ∈ T := hT _ (.inr ⟨_, .inl (g1 ▸ ⟨j, rfl⟩), φ, h, rfl⟩)
  have v2 (j φ) (h : φ ∈ W) : (Q' j).val φ ∈ T := hT _ (.inr ⟨_, .inr (.inl (g2 ▸ ⟨j, rfl⟩)), φ, h, rfl⟩)
  have v3 (j φ) (h : φ ∈ W) : (Q₁ j).val φ ∈ T := hT _ (.inr ⟨_, .inr (.inr (galois_factor_multiplicative ▸ ⟨j, rfl⟩)), φ, h, rfl⟩)
  have t1 (i j) : exponential_weight_set Q' f' i j ∈ T := v2 j _ (.inl (.inr (.inl ⟨i, rfl⟩)))
  have t2 (i j) : exponential_weight_set Q₁ f₁' i j ∈ T := v3 j _ (.inl (.inr (.inr ⟨i, rfl⟩)))
  have hx : X.x ∈ W := .inl (.inl rfl)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds (ν w) (hw : w ∈ weight_set n₀ n₁) (i j) : exponential_weight_set Q (fun i => ∑ j, c ν w i j • e w j) i j ∈ T ∧
      exponential_weight_set Q (fun i => X.D (∑ j, c ν w i j • e w j)) i j ∈ T := by
    have hp := weight_in_range_bounds hf.low.2.1 hf.low.2.2 hw
    obtain ⟨p1, p2⟩ := (proj_omega_action k K X s b hf.branch L w M Q _ (e w) (by omega) (hf.submodule_family_from_aux.1.mono hp.2) g1
      (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (hf.basis w hw).1)).2.1 _ (c ν w)
    rw [p1, p2, Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨sum_mem fun l _ => mul_mem (hc ν w i l) (v1 j _ (.inr (Set.mem_biUnion hw (.inl ⟨l, rfl⟩)))),
      sum_mem fun l _ => mul_mem (hc ν w i l) (v1 j _ (.inr (Set.mem_biUnion hw (.inr ⟨l, rfl⟩))))⟩
  obtain ⟨period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero, h_val_eq_max⟩ := weight_ge_two n₀ n₁
  refine ⟨⟨fun i => hT _ (.inl (.inl ⟨i, rfl⟩)), fun a i => hT _ (.inl (.inr (.inl ⟨(a, i), rfl⟩))),
    fun j => v1 j _ hx, fun j => v2 j _ hx, fun j => v3 j _ hx,
    ((no k K X s b hf.branch L' m M' Q' _ f' (by omega) hL' g2 (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h') h').2 σ' f h_open_cover_2.basis.1
      h_open_cover_2.unit.1).2.2 T t1,
    ((no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁' one_pos hL₁ galois_factor_multiplicative (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 h₁') h₁').2 σ₁ f₁ h_open_cover_2.basis.2
      h_open_cover_2.unit.2).2.2 T t2,
    fun ν => ⟨hq ν, fun i j => (bound_on_bind_one_pow_lie_lattice_entry_bounds ν _ period_matrix_col0 i j).1, bound_on_bind_one_pow_lie_lattice_entry_bounds ν _ between_points_inequality, fun i j => (bound_on_bind_one_pow_lie_lattice_entry_bounds ν _ weight_vector_root_height_bounds_3_3 i j).1,
      fun i j => (bound_on_bind_one_pow_lie_lattice_entry_bounds ν _ torsion_setup_w_four_eq_zero i j).1, fun i j => (bound_on_bind_one_pow_lie_lattice_entry_bounds ν _ h_val_eq_max i j).1, fun a i => ?_⟩⟩, t1, t2⟩
  obtain ⟨ξ, hξ⟩ := (conditional_select k K X s b hf.branch).1 (u a)
  have hm (j) : e 2 j ∈ X.R 2 0 := dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (hf.basis 2 period_matrix_col0).1 j
  show prod_mk_2 X b (u a) (∑ j, c ν 2 i j • e 2 j) ∈ T
  rw [← hξ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hm j)), map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, hξ _ (hm j)]
  exact mul_mem (hc ν 2 i j) (hT _ (.inl (.inr (.inr ⟨(a, j), rfl⟩))))

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
