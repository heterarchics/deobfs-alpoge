import Proofs.subvariety_filtration
import Proofs.homogeneous_integrality_transfer

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U
open matrix_quadratic_form_bounds MvPolynomial

theorem homogeneous_polynomial_nonvanishing_subvariety_transcendence_framework (matrix_right_inverse : F.adjoin_range_T) (matrix_left_inverse : F.subharmonic_constancy) (proj_second_component : F.domain_regular_axiom) (product_height : m_property) {g M : ℕ} {V : Set (triplet_structure g)} (lv : OpSubgroupStructure g M) (hV : Sub M V) :
    ∃ J : Fin (good_dim M V + 1) → separating_model_data g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (good_dim M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (rational_theta_series M τ ∘ J) Q = 0) → Q = 0 := by
  classical
  have monomial_to_poly := product_height g M _ lv.1
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  have sub : V ⊆ symm_implies g := by obtain ⟨T, -, e⟩ := hV.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (monomial_to_poly.ne τ₀ (sub h₀))
  obtain ⟨pr, -, -⟩ := ((matrix_left_inverse _ _ _ _ _ monomial_to_poly).2 c₀).1 V hV ⟨τ₀, h₀, hc⟩
  have h_dim_eval : good_dim M V = _ := (proj_second_component _ _ _ _ _ monomial_to_poly).2 V c₀ hV ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, -⟩ := matrix_right_inverse _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_dim_eval.le
  have mem : ∀ P, (∀ τ ∈ V, rational_theta_series M τ c₀ ≠ 0 → aeval (F.proportional_entries_from (rational_theta_series M) c₀ τ) P = 0) → P ∈ F.affine_substitution (rational_theta_series M) c₀ V :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  clear h_dim_eval a1
  generalize good_dim M V = w at j hj
  refine ⟨Fin.cons c₀ j, fun k Q hQ h => by_contra fun h0 => ?_⟩
  have key : ∀ z : Fin w → ℂ, aeval z (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) =
      aeval (Fin.cons 1 z : Fin (w + 1) → ℂ) Q := fun z => by
    rw [comp_aeval_apply]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have pair_relation_def := hj (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) (mem _ fun τ a b => by
    have e := X.aeval_homogeneous_scaling_rank_dimension_growth hQ (rational_theta_series M τ c₀)⁻¹ (rational_theta_series M τ ∘ (Fin.cons c₀ j : Fin (w + 1) → separating_model_data g M))
    rw [show aeval (rational_theta_series M τ ∘ _) Q = 0 from h τ a, mul_zero] at e
    rw [aeval_rename, key, ← e]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [b]
    · simpa [F.proportional_entries_from] using div_eq_inv_mul _ _)
  obtain ⟨x, x0, hx⟩ := X.nonzero_homogeneous_nonvanishing_point hQ h0 0
  have e := key (Fin.tail x)
  rw [pair_relation_def, map_zero, ← x0, Fin.cons_self_tail] at e
  exact hx e.symm

theorem indep_2 (fx : symplectic_structure) {g M : ℕ} {V : Set (triplet_structure g)} (lv : OpSubgroupStructure g M) (hV : Sub M V) :
    ∃ J : Fin (good_dim M V + 1) → separating_model_data g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (good_dim M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (rational_theta_series M τ ∘ J) Q = 0) → Q = 0 :=
  homogeneous_polynomial_nonvanishing_subvariety_transcendence_framework fx.smoothness_lifted_2 fx.clifford_identities fx.dimension_equals_height fx.exists_reduction lv hV

end approximation_growth_bounds.U
