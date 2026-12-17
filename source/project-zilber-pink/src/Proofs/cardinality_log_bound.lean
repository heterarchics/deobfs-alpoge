module
public import Proofs.galois_twist_approximation
public import Proofs.field_isometry_surjection
public import Proofs.convex_sum_rearrangement
public import Proofs.zmod_lift_equidistribution
public import Proofs.uniform_fiber_cardinality
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.cardinality_log_quotient_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cardinality_bound_via_log (w : main_construction_data_additive_combinatorics_sieve L) (p : transcendental_witness L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ))
    (hX : proper_analytic_action_data (fun o γ => X γ o)) (pos : κ → ν) (hpos : Function.Injective pos) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    p_adic_norm_formula (res_weighted_sum w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
  classical
  let r : (∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ)) →+ (∀ α : κ, uniform_ball w.D (algebraic_closure_Q_in_C (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : uniform_ball w.D (algebraic_closure_Q_in_C (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : proper_analytic_action_data fun o (α : κ) => X (pos α) o := hX.comp (surjective_add_hom_is_measurable r hr)
  have hI : mutually_independent fun α => X (pos α) := (indep_pi_iff.mp hU).2
  have hC : mutually_independent fun α => compose_projection_inclusion p (X (pos α)) :=
    composition_preserves_property_additive_combinatorics_sieve hI (fun _ x => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) x))
  have hKP : ∃ a : algebraic_closure_zmod p.1.P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod p.1.P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hsq : p_adic_norm_formula (res_weighted_sum w p X pos t) ^ 2 = ∑ α, (t α : ℝ) * t α * H (compose_projection_inclusion p (X (pos α))) := by
    rw [← norm_sq_eq_sq_norm]
    exact lift_pairing_formula_lift_interpolation_and_zmod_reduction (w.A.res p.1.P) hKP hC hC.1 t t
  have kernel_nonzero : RingHom.ker p.1.ι ≠ ⊥ := by
    intro h0
    have hm := prime_in_ker p.1.ι
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero (R := 𝓞 L)).2 p.1.P.2.ne_zero hm
  have : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ kernel_nonzero
  let _ : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set q : ℝ := Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) with hq
  have hH : ∀ α, H (compose_projection_inclusion p (X (pos α))) ≤ q := by
    intro α
    let Y : saturation_set → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o => Ideal.Quotient.mk _ (inv_apply_2 (w.ext_galois_basis 1) (X (pos α) o))
    have hY : Loc Y := (hI.1 α).comp (fun x => Ideal.Quotient.mk (RingHom.ker p.1.ι) (inv_apply_2 (w.ext_galois_basis 1) x))
    have h_sum_elim_eq : measurable_wrt (compose_projection_inclusion p (X (pos α))) Y := by
      intro o o' e
      have e' := Ideal.Quotient.eq.mp e
      exact (RingHom.sub_mem_ker_iff p.1.ι).mp e'
    rw [hq, Nat.card_eq_fintype_card]
    exact (entropy_deterministic_map hY h_sum_elim_eq).trans (additive_combinatorics_sieve.entropy_upper_bound_log_card hY)
  rw [hsq, show (Fintype.card κ : ℝ) * q = ∑ _α : κ, q by simp]
  refine Finset.sum_le_sum fun α _ => ?_
  have h0 : 0 ≤ H (compose_projection_inclusion p (X (pos α))) := entropy_nonneg_of_random_variable _
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t α := (t α).2
  have main_hypothesis_bundle_instance : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
  have h_norm_sq_nonneg : (t α : ℝ) * t α ≤ 1 := by nlinarith
  calc (t α : ℝ) * t α * H (compose_projection_inclusion p (X (pos α))) ≤ 1 * H (compose_projection_inclusion p (X (pos α))) :=
        mul_le_mul_of_nonneg_right h_norm_sq_nonneg h0
    _ ≤ q := by rw [one_mul]; exact hH α

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.cardinality_log_quotient_bounds
