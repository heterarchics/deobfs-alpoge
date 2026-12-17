import Proofs.valuation_wronskian_bound_2
import Proofs.derivation_extension_kahler

set_option autoImplicit false
namespace derivation_approximation_framework.wronskian_resultant_transcendence_invariance
open IntermediateField transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

theorem main_result_118 (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.analytic_divisor_factorization) : derivation_approximation_framework.height_bound_via_algebraic_map_derivation_approximation_framework := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ τ _ _ _ _ z D y D' hz hy halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := hz.tb.isAlgebraic_field
  have li : LinearIndependent L fun a i => D' a (j (z i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have ev : ∀ x, (∑ a, c a • D' a) x = ∑ a, c a * D' a x := fun x => by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      rfl
    have h0 := evaluation_map_zero (∑ a, c a • D' a) (Set.range j) (by
      rintro _ ⟨h, rfl⟩
      refine (parametrized_family_existence (du := hz.dual) (j := j) ((∑ a, c a • D' a).restrictScalars k) h).trans
        (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ((ev _).trans ?_) _)
      have h1 := congrFun hc i
      rw [Finset.sum_apply] at h1
      exact h1) (y b)
    rw [ev] at h0
    simpa [hy.dual] using h0
  obtain ⟨ρ, _, c, e, hd⟩ := matrix_det_nonzero_from_independent_spanning _ _ li (span_of_restricted_derivations_is_full F (hz.tb.1.map' j.injective))
  let θ : σ → Derivation k L L := fun a => Sum.elim (fun a => (D' a).restrictScalars k) (fun b => (c b).1) (e a)
  have theta_equiv : ∀ x : σ → L, wronskian_2x2 θ x =
      (Matrix.of fun a => Sum.elim (fun a i => D' a (x i)) (fun b i => (c b).1 (x i)) (e a)).det := by
    intro x
    unfold wronskian_2x2
    congr 1
    ext a i
    simp only [Matrix.of_apply, θ]
    rcases e a with p | p <;> rfl
  refine ⟨wronskian_2x2 θ (j ∘ z), by rw [theta_equiv]; exact hd, fun O hO u hu => ?_⟩
  rcases div_valuation_eq_one F L hy.fg τ y D' hy O hO with h | ⟨v, i, ratio_le_sum_cross, hπ⟩
  · exact h _
  obtain ⟨E, hE, -⟩ := (main_result_6_2 F L hy.fg τ v ratio_le_sum_cross.1).1
  have := hE.tb.isAlgebraic_field
  have keep : ∀ δ : Derivation k L L, (∀ f, δ (algebraMap F L f) ∈ O) → (∀ a, δ (v a) ∈ O) → ∀ x ∈ O, δ x ∈ O := by
    intro δ h1 h2 x hx
    refine shift_deriv F L hy.fg τ O v i (δ.restrictScalars ℤ) ratio_le_sum_cross hπ ?_ x trivial hx
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩) _
    · exact h1 f
    · exact h2 a
  obtain ⟨t, ht, cylinder_indicator⟩ := det_factorization_via_valuation_subring e (fun a i => D' a (j (u i))) (fun a i => E a (j (u i))) (fun b i => (c b).1 (j (u i)))
    (Matrix.of fun a a' => D' a (v a')) (fun b a => (c b).1 (v a)) O
    (fun a i => parametrized_family_existence (du := hE.dual) (j := AlgHom.id F L) (D' a) (j (u i)))
    (fun a i => keep ((E a).restrictScalars k) (fun f => by
      show E a (algebraMap F L f) ∈ O
      rw [Derivation.map_algebraMap]
      exact zero_mem O) (fun a' => by
      show E a (v a') ∈ O
      rw [hE.dual]
      split_ifs
      · exact one_mem O
      · exact zero_mem O) _ (hu i))
    (fun b i => by
      have ev : ∀ x, ((c b).1 - ∑ a, (c b).1 (v a) • (E a).restrictScalars k) x =
          (c b).1 x - ∑ a, (c b).1 (v a) * E a x := fun x => by
        rw [← Derivation.coeFnAddMonoidHom_apply, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
        rfl
      rw [← ev]
      refine keep _ (fun f => ?_) (fun a => ?_) _ (hu i)
      · obtain ⟨f', hf⟩ := (c b).2 f
        rw [ev, ← hf]
        simpa using hO.2 f'
      · rw [ev]
        simp [hE.dual])
  refine ⟨v, (valuation_extension_property_instance F L hy.fg τ O v i ratio_le_sum_cross).2.1, ?_⟩
  rw [← wronskian_jacobian_factorization (du := hz.dual) (j := j) θ u, theta_equiv, one_mul, pow_one]
  refine (congrArg O.valuation cylinder_indicator).trans_le ?_
  rw [map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff t).2 ht)

end derivation_approximation_framework.wronskian_resultant_transcendence_invariance
