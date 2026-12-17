module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups

variable {F : Type} [Field F]

private def weierstrass_torsion_points_set (W : WeierstrassCurve F) : weierstrass_points_algebraic_closure W → Set (AlgebraicClosure F)
  | 0 => ∅
  | .some x y _ => {x, y}

private lemma weierstrass_torsion_points_finite (W : WeierstrassCurve F) (T : weierstrass_points_algebraic_closure W) :
    (weierstrass_torsion_points_set W T).Finite := by
  cases T <;> simp [weierstrass_torsion_points_set]

private lemma galois_fixes_torsion_iff_fixes_coords (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points W σ T = T ↔ ∀ x ∈ weierstrass_torsion_points_set W T, σ x = x := by
  cases T with
  | zero => exact iff_of_true rfl (by simp [weierstrass_torsion_points_set])
  | some h => simp [weierstrass_torsion_points_set, galois_action_on_weierstrass_points, Affine.Point.map_some]

private lemma gl2_trivial_action_implies_identity {p : ℕ} (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = v) : g = 1 := by
  ext i j
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm]
    using congrFun (hg (Pi.single j 1)) i

theorem galois_representation_implication_valuation_height_bounds_5_2 : galois_representation_implication_valuation_height_bounds_5_3 := by
  classical
  intro hrep existence_of_differentiable_determinant_function hbasis ball_fun has_deriv_at_smul_single hprime
  obtain ⟨C₁, hC₁⟩ := has_deriv_at_smul_single
  obtain ⟨C₂, hC₂⟩ := hprime
  refine ⟨max C₁ C₂, fun F _ _ W p hΔ hp h3 h_det_norm_lower_bound ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := hbasis F W p hΔ h3
  obtain ⟨r, hr⟩ := hrep F W p e he
  by_cases hG : p ∣ Nat.card r.range
  · rcases ball_fun p r.range hG with ⟨v, boolean_component_weight, hfix⟩ | group_action_jet_smoothness
    · have hT : addOrderOf (e v) = p := by
        refine addOrderOf_eq_prime ?_ fun h ↦ boolean_component_weight (he.1 (h.trans (map_zero e).symm))
        rw [← map_nsmul]
        convert map_zero e
        ext i
        simp
      refine (hC₁ F W p (e v) hΔ hp h3 hT fun σ ↦ ?_).trans (by linarith [le_max_left C₁ C₂])
      obtain ⟨c, hc⟩ := hfix (r σ) (MonoidHom.mem_range.mpr ⟨σ, rfl⟩)
      rw [hr, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
      exact nsmul_mem (AddSubgroup.mem_zmultiples _) _
    · refine absurd ⟨e, he, fun g ↦ ?_⟩ h_det_norm_lower_bound
      obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (group_action_jet_smoothness g)
      exact ⟨σ, fun v ↦ by rw [hr, hσ]; rfl⟩
  · set S := ⋃ v, weierstrass_torsion_points_set W (e v)
    have hS : S.Finite := Set.finite_iUnion fun v ↦ weierstrass_torsion_points_finite W (e v)
    have h_galois_action_4 : ∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x := by
      intro σ
      simp only [S, Set.mem_iUnion, forall_exists_index]
      rw [forall_comm]
      simp_rw [← galois_fixes_torsion_iff_fixes_coords]
      refine ⟨fun h v ↦ by simp [hr, h], fun h ↦ ?_⟩
      exact gl2_trivial_action_implies_identity _ fun v ↦ he.1 ((hr σ v).symm.trans (h v))
    obtain ⟨L, hfd, h_extra_40, total_coeff_degree, hL⟩ := existence_of_differentiable_determinant_function F _ r S hS h_galois_action_4
    have hbound := hC₂ F W p L hΔ hp h3 hfd h_extra_40 (total_coeff_degree ▸ hG) fun σ hσ T hT ↦ by
      obtain ⟨v, rfl⟩ := he.2 T hT
      rw [hL] at hσ
      simp [hr, MonoidHom.mem_ker.mp hσ]
    have hh : 0 ≤ ht (j_invariant_variant W) := by unfold ht; positivity
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hpq : 1 / (p : ℝ) ≤ 2 / (p + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right hpq hh, le_max_right C₁ C₂]

end valuation_height_bounds_4
