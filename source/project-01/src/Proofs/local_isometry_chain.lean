import Proofs.fisher_metric_correction

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
theorem local_isometry_inner_product_from_chain : linear_map_norm_bound_spectral_sl2_analytic → matrix_representation_spectral_sl2_analytic_3 → fibered_manifold_structure → characteristic_class_existence → cocycle_difference_vanishes → local_isometry_inner_product_property := by
  rintro of perm_cond_hyp perm_cond_apply family_restrict_to_inl equiv_fin_to_finsupp n N d J _ θ ⟨m, Γ, Z, ε, K, hθ⟩ k a b U G fg_implies_finite_span s hs
  have h := fun t ht => hθ (G t) (perm_cond_apply n N k d a b J U G fg_implies_finite_span t ht)
  have pj : ∀ t ∈ U, projection_structure_step_filtration_projection d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨O, over_spec_of, over_spec, Φ, μ', mt, cyclic_triplet_cost⟩ := equiv_fin_to_finsupp n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) fg_implies_finite_span pj s hs
  obtain ⟨rk, hig⟩ := perm_cond_hyp n (Fin m → ℂ) Γ (Z (G s)) (K (G s)) (E k) O (fun t => Z (G t)) (fun t => K (G t)) Φ μ' ∅ mt
  generalize (K (G s)).rank_in_subset = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] lp_two_complex, (K (G t)).P.matrix_submodule_retraction β ∧
      ∀ ξ μ, homogeneous_ideal_vanishing_condition d (G t) ξ (ε (G t)) μ → θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (to_int_finsupp (self_matrix_representation β ((K (G t)).a_component μ))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (over_spec ht)).2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, over_spec_of, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, coefficient_true_branch d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (to_int_finsupp (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (family_restrict_to_inl.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) fg_implies_finite_span pj t (over_spec ht) v).1
    have c := (of n _ Γ _ (K (G t)) r (β t) fr _ μ ((rk t ht).2 v) ((family_restrict_to_inl.1 n N d J _ _ _ _ (pj t (over_spec ht))).2.2 μ hμ).1).2.1 (cyclic_triplet_cost t ht v μ hμ)
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ideal_saturation_main_theorems.spectral_sl2_analytic
