import Proofs.transcendence_bounded_freeness_7
import Proofs.approximation_height_chain
import Proofs.derivation_height_bounds_3
set_option autoImplicit false

namespace transcendence_bounded_freeness.computable_with_exp_bound
open reduction_valuation_roth E291425 IntermediateField Filter ENNReal

noncomputable section

theorem derivation_vanishes_on_algebraic_derivation_vanishing {L : Type} [Field L] [CharZero L] (d : Derivation ℚ L L) {a : L} (ha : IsAlgebraic ℚ a) :
    d a = 0 := by
  have hi := ha.isIntegral
  have h := d.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero] at h
  have hs : (minpoly ℚ a).Separable := (minpoly.irreducible hi).separable
  exact (smul_eq_zero.1 h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ a))

def extend_derivation_to_algebra {L : Type} [Field L] [CharZero L] [Algebra dual_algebraic_closure_Q L]
    (hq : ∀ c : dual_algebraic_closure_Q, IsAlgebraic ℚ (algebraMap dual_algebraic_closure_Q L c)) (d : Derivation ℚ L L) : Derivation dual_algebraic_closure_Q L L :=
  Derivation.mk' ⟨⟨d, fun x y => d.map_add x y⟩, fun c x => by
    show d (c • x) = c • d x
    rw [Algebra.smul_def, d.leibniz, derivation_vanishes_on_algebraic_derivation_vanishing d (hq c), smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]⟩
    fun a b => d.leibniz a b

theorem exists_subfield_with_predicate (σ : ultrafilter_limit_structure_reduction_valuation_roth) : ∃ R : Subfield σ.Q, ∀ a, a ∈ R ↔ poly_roots_set a := by
  refine ⟨{ carrier := {a | poly_roots_set a}
            mul_mem' := fun {a b} (ha : poly_roots_set a) (hb : poly_roots_set b) => show poly_roots_set (a * b) by
              filter_upwards [ha, hb, σ.ultraproduct_rep_mul a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p * q, by rw [h, hp, hq, Rat.cast_mul]⟩
            one_mem' := show poly_roots_set (1 : σ.Q) by
              filter_upwards [σ.rep_one_eventually] with i h
              exact ⟨1, by rw [h, Rat.cast_one]⟩
            add_mem' := fun {a b} (ha : poly_roots_set a) (hb : poly_roots_set b) => show poly_roots_set (a + b) by
              filter_upwards [ha, hb, σ.rep_add a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p + q, by rw [h, hp, hq, Rat.cast_add]⟩
            zero_mem' := show poly_roots_set (0 : σ.Q) by
              filter_upwards [σ.rep_zero_eventually] with i h
              exact ⟨0, by rw [h, Rat.cast_zero]⟩
            neg_mem' := fun {a} (ha : poly_roots_set a) => show poly_roots_set (-a) by
              filter_upwards [ha, σ.rep_coe_eventually_eq (f := -σ.rep a) (by rw [Germ.coe_neg, ultrafilter_limit_structure_reduction_valuation_roth.rep_coe_eq_ultraproduct_valuation_measure])] with i ⟨p, hp⟩ h
              exact ⟨-p, by rw [h, Pi.neg_apply, hp, Rat.cast_neg]⟩
            inv_mem' := fun a (ha : poly_roots_set a) => show poly_roots_set a⁻¹ by
              filter_upwards [ha, σ.rep_inv a] with i ⟨p, hp⟩ h
              exact ⟨p⁻¹, by rw [h, hp, Rat.cast_inv]⟩ }, fun _ => Iff.rfl⟩

theorem derivation_vanishing_claim : lam_phi_x_submodule := by
  intro σ T hT L _ _ _ e n D y U hc hy hU
  letI : Algebra dual_algebraic_closure_Q L := (IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] L).toRingHom.toAlgebra
  have hq : ∀ c : dual_algebraic_closure_Q, IsAlgebraic ℚ (algebraMap dual_algebraic_closure_Q L c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic c).algHom (IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] L)
  let D' : Fin n → Derivation dual_algebraic_closure_Q L L := fun a => extend_derivation_to_algebra hq (D a)
  let u' : U → Fin n → L := fun β => β.1
  have hy' : ∀ a b, D' a (y b) = if a = b then 1 else 0 := hc.dual
  have hu : ∀ β, normalized_jacobian_ratio D' (u' β) ≠ 0 := fun β => (hU β.1 β.2).1
  have alg : ∀ β i, IsAlgebraic (adjoin dual_algebraic_closure_Q (Set.range y)) (u' β i) := fun β i => by
    have h1 := hc.tb.isAlgebraic_field.isAlgebraic (u' β i)
    have hle : (adjoin ℚ (Set.range y)).toSubalgebra ≤ ((adjoin dual_algebraic_closure_Q (Set.range y)).restrictScalars ℚ).toSubalgebra :=
      fun x hx => (adjoin_le_iff.2 (subset_adjoin dual_algebraic_closure_Q (Set.range y)) :
        adjoin ℚ (Set.range y) ≤ (adjoin dual_algebraic_closure_Q (Set.range y)).restrictScalars ℚ) hx
    exact IsAlgebraic.tower_top_of_subalgebra_le hle h1
  obtain ⟨R, hR⟩ := exists_subfield_with_predicate σ
  let z : bounded_height_framework_2.V.pointed_stalk_hom L σ.Q := ⟨⊤, e.comp (Subring.subtype ⊤)⟩
  have evaluate_over_D : ∀ g : L, z.val g = e g := fun g => dif_pos trivial
  have hp2 : ∀ s, σ.norm_tuple ![1, e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)] ≠ ⊤ := by
    rintro (b | p)
    · exact (hT _ (hy b)).2
    · exact (hT _ ((hU p.1.1 p.1.2).2 p.2)).2
  have hp1 : ∀ o, e (eval_option_indexed y u' o) ∈ R := by
    rintro (_ | b | p)
    · show e 1 ∈ R
      rw [map_one]; exact R.one_mem
    · exact (hR _).2 (hT _ (hy b)).1
    · exact (hR _).2 (hT _ ((hU p.1.1 p.1.2).2 p.2)).1
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure (Set.range (eval_option_indexed y u')) ≤ R.comap e :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => hp1 o)
  let K0 : number_field_data := number_field_data.gen (fun _ : Fin 0 => (0 : dual_algebraic_closure_Q))
  have valuation_subring_integral : height_chain_conjectures.chain_and_tails_property σ (fun _ => K0) := fun C => by
    have := σ.upper_density_comparison (f := fun _ : σ.I => (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) *
        (1 + Real.log |(NumberField.discr K0.F : ℝ)|)) (g := fun _ => 0) (p := 1) (q := 0)
      (C := (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr K0.F : ℝ)|))
      zero_le_one le_rfl (.of_forall fun _ => le_of_eq (by ring))
    rw [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
    exact this
  have kernel_nonzero : σ.norm_tuple (fun o => z.val (eval_option_indexed y u' o)) ≠ ⊤ := by
    have e1 : (fun o => z.val (eval_option_indexed y u' o)) =
        fun o : Option _ => o.elim 1 (fun s => e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)) := by
      funext o
      rw [evaluate_over_D]
      rcases o with _ | s
      · exact map_one e
      · rfl
    rw [e1]
    exact σ.option_measure_finite _ hp2
  have key : σ.bounded_approximation_def (fun β : U => z.val (normalized_jacobian_ratio D' (u' β))) (fun β i => z.val (u' β i)) 0 :=
    σ.approximation_limit_collapse kernel_nonzero fun ε hε => by
      obtain ⟨G, hG, h⟩ := height_chain_conjectures.transcendence_prop_statement.main_approximation_theorem_height_chain_conjectures height_chain_conjectures.transcendence_prop_statement.height_bound_conjecture_unconditional D' y hy' u' hu alg ε hε
      exact h σ z (fun _ => K0) valuation_subring_integral (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
        have h_g_le_n_2 : e g ∈ R := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (hG g hg)
        rw [evaluate_over_D]
        exact ((hR _).1 h_g_le_n_2).mono fun i ⟨q, hq⟩ => hq ▸ SubfieldClass.ratCast_mem K0.F q)
  have graded_eigenvector_fixed : σ.bounded_approximation_def (fun β : U => e (normalized_jacobian_ratio D' (u' β))) (fun β i => e (u' β i)) 0 := by
    simpa only [evaluate_over_D] using key
  exact graded_eigenvector_fixed

end

end transcendence_bounded_freeness.computable_with_exp_bound
