import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace place_extension_injectivity

variable {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q]

theorem ext_inf_injective (T : Ext E) : Function.Injective T.inf := by
  intro v w h
  apply InfinitePlace.ext
  intro a
  rw [← T.inf_eq v a, ← T.inf_eq w a, h]

theorem ext_fin_injective (T : Ext E) : Function.Injective T.fin := by
  intro v w h
  apply Subtype.ext
  apply AbsoluteValue.ext
  intro a
  have h1 := T.finite_homogeneous_polynomial_vanishing v a
  have h2 := T.finite_homogeneous_polynomial_vanishing w a
  rw [h] at h1
  exact h1.symm.trans h2

theorem ext_inf_ne_fin (T : Ext E) (v : InfinitePlace E) (w : FinitePlace E) : T.inf v ≠ T.fin w := by
  intro h
  have h1 := T.inf_eq v ((2 : ℕ) : E)
  have h2 := T.finite_homogeneous_polynomial_vanishing w ((2 : ℕ) : E)
  rw [h, h2, InfinitePlace.map_natCast] at h1
  have hna : IsNonarchimedean (fun x : E => w x) := fun a b => FinitePlace.add_le w a b
  have h3 : w ((2 : ℕ) : E) ≤ 1 :=
    hna.apply_natCast_le_one (n := 2) (by simp) (map_one w)
  rw [h1] at h3
  norm_num at h3

theorem sub_fin_succ : IsScalarTower ℚ E dual_algebraic_closure_Q :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem E_is_algebraic_over_Q : Algebra.IsAlgebraic E dual_algebraic_closure_Q := by
  have := sub_fin_succ (E := E)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) E

end place_extension_injectivity

open place_extension_injectivity in
theorem place_extension_injectivity : extended_scheme_hyperelliptic_implication_prop := by
  intro E _ _ _
  have := sub_fin_succ (E := E)
  have := E_is_algebraic_over_Q (E := E)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T φ ψ
    refine ⟨fun u => if h : ∃ v, T.inf v = u then φ h.choose
      else if h' : ∃ v, T.fin v = u then ψ h'.choose else 0, ?_, ?_⟩
    · intro v
      have h : ∃ w, T.inf w = T.inf v := ⟨v, rfl⟩
      simp only [dif_pos h]
      rw [ext_inf_injective T h.choose_spec]
    · intro v
      have hn : ¬ ∃ w, T.inf w = T.fin v := fun ⟨w, hw⟩ => ext_inf_ne_fin T w v hw
      have h : ∃ w, T.fin w = T.fin v := ⟨v, rfl⟩
      simp only [dif_neg hn, dif_pos h]
      rw [ext_fin_injective T h.choose_spec]
  · intro Z
    have : IsAlgClosure E dual_algebraic_closure_Q := ⟨inferInstance, inferInstance⟩
    let L := IntermediateField.adjoin E (Z : Set dual_algebraic_closure_Q)
    have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral)
    have : NumberField L := NumberField.of_module_finite E L
    refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rintro a ⟨c, rfl⟩
      exact ⟨algebraMap E L c, (IsScalarTower.algebraMap_apply E L dual_algebraic_closure_Q c).symm⟩
    · intro a ha
      exact ⟨⟨a, IntermediateField.subset_adjoin E _ ha⟩, rfl⟩
  · intro a ha
    have : IsAlgClosure E dual_algebraic_closure_Q := ⟨inferInstance, inferInstance⟩
    have hfix := InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField E dual_algebraic_closure_Q)
    rw [IntermediateField.fixingSubgroup_bot] at hfix
    have hmem : a ∈ IntermediateField.fixedField (⊤ : Subgroup (dual_algebraic_closure_Q ≃ₐ[E] dual_algebraic_closure_Q)) :=
      (IntermediateField.mem_fixedField_iff _ _).mpr fun γ _ => ha γ
    rw [hfix, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc⟩
  · unfold safe_pair_index
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero E
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  · intro n hn
    have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpos : ∀ v : FinitePlace E, 0 < v n := fun v => FinitePlace.pos_iff.mpr hn'
    have bilinear_form_sub_left := FinitePlace.hasFiniteMulSupport hn'
    constructor
    · apply Set.Finite.subset bilinear_form_sub_left
      intro v frame_derivative_formula
      simp only [Function.mem_support, Function.mem_mulSupport] at frame_derivative_formula ⊢
      intro h1
      apply frame_derivative_formula
      rw [h1, Real.log_one]
    · rw [← Real.log_finprod hpos, FinitePlace.prod_eq_inv_abs_norm hn']
      have hnorm : Algebra.norm ℚ (n : E) = (n : ℚ) ^ finrank ℚ E := by
        rw [show (n : E) = algebraMap ℚ E n by simp, Algebra.norm_algebraMap]
      rw [hnorm]
      push_cast
      rw [Real.log_inv, abs_of_nonneg (by positivity), Real.log_pow]

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
