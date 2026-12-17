import Mathlib
import Proofs.subfield_eval_algebraic_closure
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem equivariance_under_linear_isomorphism : equivariant_under_linear_iso := by
  intro G d e _ _ h S Γ L hS
  let φ : full_point G d e ≃ₜ full_point G d e :=
    (Homeomorph.refl _).prodCongr ((Homeomorph.refl _).prodCongr L.toHomeomorph)
  refine ⟨hS.ne, ?_, ?_, fun w_is_grade_zero hw0 => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hS.mem p hp
  · rintro γ hγ _ ⟨p, hp, rfl⟩
    exact ⟨_, hS.u_range_countable γ hγ p hp, rfl⟩
  · obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hS.loc w_is_grade_zero hw0
    refine ⟨r, hr, (fun σ w => ((σ w).1, L (σ w).2)) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨fun w hw => (analyticAt_fst.comp ((hB σ hσ).1 w hw)).prod
        ((L.analyticAt _).comp (analyticAt_snd.comp ((hB σ hσ).1 w hw))), fun w hw => ⟨_, (hB σ hσ).2 w hw, rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hw
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hw
      exact ⟨γ, hγ, _, ⟨σ, hσ, rfl⟩, by simp only [h1, fiber_action_on_point]⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨W, hW, hi⟩ := hS.inj p hp
    refine ⟨φ '' W, φ.isOpenMap.image_mem_nhds hW, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, q_bracket_bound, integral_valued_implies_bounded_denominator, e1⟩ _ ⟨⟨q', hq', rfl⟩, pm_identity, norm_inv_two_rat_le_one, e2⟩ hh
    obtain rfl : q_bracket_bound = q := φ.injective e1
    obtain rfl : pm_identity = q' := φ.injective e2
    rw [hi ⟨hq, integral_valued_implies_bounded_denominator⟩ ⟨hq', norm_inv_two_rat_le_one⟩ hh]

def ev_as_linear_map {G : ℕ} (τ : triplet_structure G) : matrix_over G ℂ →ₗ[ℂ] triplet_structure G where
  toFun := ev τ
  map_add' := fun a b => by simp only [ev, Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun c a => by simp only [ev, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem block_matrix_multiplication_identity {G : ℕ} {τ : triplet_structure G} {y : matrix_over G ℂ} (h : y.toBlocks₁₂ = τ * y.toBlocks₂₂) :
    y * fromRows (0 : triplet_structure G) (1 : triplet_structure G) = fromRows τ (1 : triplet_structure G) * y.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks y, fromBlocks_mul_fromRows]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, fromRows_mul, Matrix.one_mul, h]

theorem invertible_block_factorization {G : ℕ} {τ : triplet_structure G} {y : matrix_over G ℂ} (hd : y.det ≠ 0) (h : y.toBlocks₁₂ = τ * y.toBlocks₂₂) :
    ∃ k : triplet_structure G, fromRows τ (1 : triplet_structure G) = y * fromRows (0 : triplet_structure G) (1 : triplet_structure G) * k := by
  have h1 : fromCols (0 : triplet_structure G) (1 : triplet_structure G) * y⁻¹ * fromRows τ (1 : triplet_structure G) * y.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, ← block_matrix_multiplication_identity h, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hd.isUnit,
      fromCols_mul_fromRows]
    simp
  exact ⟨_, by rw [block_matrix_multiplication_identity h, Matrix.mul_assoc, mul_eq_one_comm.1 h1, Matrix.mul_one]⟩

theorem linear_independence_and_eigenvalue_property_good_uniformization_hypotheses_2 : linear_independence_and_eigenvalue_property_good_uniformization_hypotheses_3 := by
  refine fun G => ⟨fun d1 d2 _ _ z τ ω t h0 hs hi => ?_, fun σ τ A y x hd h1 h2 hx => ?_⟩
  · let φ := Fintype.linearCombination ℂ fun i : d1 => ev τ (ω (.inl i))
    refine ⟨LinearMap.range φ, ?_, fun b hb => ?_⟩
    · have hk : ∀ j, t j ∘ Sum.inl ∈ LinearMap.ker φ := fun j => by
        have := congrArg (ev_as_linear_map τ) (hs j)
        rw [map_sum, map_zero, Fintype.sum_sum_type] at this
        simp only [map_smul, show ∀ i, ev_as_linear_map τ (ω (.inr i)) = 0 from h0, smul_zero, Finset.sum_const_zero,
          add_zero] at this
        exact this
      have h1 : Fintype.card (Fin z) ≤ Module.finrank ℂ (LinearMap.ker φ) :=
        (finrank_span_eq_card hi).symm.trans_le
          (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hk)))
      have h2 := φ.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card] at h2
      rw [Fintype.card_fin] at h1
      omega
    · refine Submodule.span_le (p := (LinearMap.range φ).comap (ev_as_linear_map τ)) |>.2 ?_ hb
      rintro _ ⟨i | i, rfl⟩
      · rw [Fintype.range_linearCombination]
        exact Submodule.subset_span ⟨i, rfl⟩
      · show ev τ _ ∈ LinearMap.range φ
        rw [h0]
        exact Submodule.zero_mem _
  · rw [det_mul, mul_ne_zero_iff] at hd
    obtain ⟨k, hk⟩ := invertible_block_factorization hd.2 h1
    obtain ⟨k', hk'⟩ := invertible_block_factorization (by rw [det_mul]; exact mul_ne_zero hd.1 hd.2) h2
    have e0 : fromCols (1 : triplet_structure G) (-τ) * fromRows τ (1 : triplet_structure G) = 0 := by rw [fromCols_mul_fromRows]; simp
    have e1 : x * fromRows σ (1 : triplet_structure G) = fromRows σ (1 : triplet_structure G) * (x * fromRows σ (1 : triplet_structure G)).toRows₂ := by
      unfold ev at hx
      rw [Matrix.mul_assoc, ← fromRows_toRows (x * fromRows σ (1 : triplet_structure G)), fromCols_mul_fromRows, Matrix.one_mul,
        Matrix.neg_mul, add_neg_eq_zero] at hx
      rw [fromRows_mul, Matrix.one_mul, ← hx, fromRows_toRows]
    have e2 : A⁻¹ * fromRows τ (1 : triplet_structure G) = fromRows σ (1 : triplet_structure G) * (y.toBlocks₂₂ * k') := by
      rw [hk', Matrix.mul_assoc A, Matrix.mul_assoc A, nonsing_inv_mul_cancel_left _ _ hd.1.isUnit, block_matrix_multiplication_identity h1,
        Matrix.mul_assoc]
    have g_inverse_lipschitz : A * fromRows σ (1 : triplet_structure G) = fromRows τ (1 : triplet_structure G) * ((A * y).toBlocks₂₂ * k) := by
      rw [← Matrix.mul_assoc, ← block_matrix_multiplication_identity h2, Matrix.mul_assoc A, Matrix.mul_assoc A, ← hk]
    unfold ev
    rw [Matrix.mul_assoc, Matrix.mul_assoc (A * x), e2, ← Matrix.mul_assoc (A * x), Matrix.mul_assoc A x, e1,
      ← Matrix.mul_assoc A, g_inverse_lipschitz]
    simp only [← Matrix.mul_assoc, e0, Matrix.zero_mul]

end theta_series_lie_algebra.good_uniformization_hypotheses
