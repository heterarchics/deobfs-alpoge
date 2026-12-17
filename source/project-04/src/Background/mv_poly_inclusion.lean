import Mathlib
import Background.blowup_factorization
import Background.affine_space_coordinates
import Background.affine_space_sum_pullback
import Background.affine_scheme_morphism_eval
import Background.affine_spec_poly_iso
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def mv_polynomial_inclusion (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (ULift.{u} (Fin M)) k →+* MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k :=
  (MvPolynomial.rename
      (fun a : ULift.{u} (Fin M) =>
        (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n)))).toRingHom

theorem mv_polynomial_inclusion_preserves_constants (k : Type u) [Field k] (M n : ℕ) (c : k) :
    mv_polynomial_inclusion k M n (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [mv_polynomial_inclusion]

theorem mv_polynomial_inclusion_maps_variable (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    mv_polynomial_inclusion k M n (MvPolynomial.X (ULift.up a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [mv_polynomial_inclusion]

private theorem pderiv_new_var_of_included_var_is_zero (k : Type u) [Field k] (M n : ℕ) (i : Fin n) (a : Fin M) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) = 0 := by
  classical
  simp [MvPolynomial.pderiv_X]

theorem pderiv_new_var_of_included_poly_is_zero (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (mv_polynomial_inclusion k M n p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i c
    simp [mv_polynomial_inclusion_preserves_constants]
  · rename_i q r hq hr
    simp [hq, hr]
  · rename_i q a hq
    obtain ⟨a⟩ := a
    rw [map_mul, mv_polynomial_inclusion_maps_variable, MvPolynomial.pderiv_mul, hq, pderiv_new_var_of_included_var_is_zero]
    simp

private theorem spec_top_iso_compat (k : Type u) [Field k] (M n : ℕ)
    (y : Γ(Spec (CommRingCat.of k), ⊤)) :
    (affine_space_reindex_inl k M n).appTop ((affine_space_projection k (ULift.{u} (Fin M))).appTop y) =
      (affine_space_projection k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
  have h2 : ((affine_space_reindex_inl k M n) ≫ affine_space_projection k (ULift.{u} (Fin M))).appTop y
      = (affine_space_projection k (ULift.{u} (Fin M ⊕ Fin n))).appTop y := by
    rw [reindex_inl_comp_forget]
  exact h2

private theorem spec_top_iso_compat_constant (k : Type u) [Field k] (M n : ℕ) (c : k) :
    (affine_space_reindex_inl k M n).appTop (poly_ring_equiv_global_sections k (ULift.{u} (Fin M)) (MvPolynomial.C c)) =
      poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n)) (MvPolynomial.C c) := by
  rw [poly_to_coord_C, poly_to_coord_C, spec_top_iso_compat]

private theorem spec_top_iso_compat_variable (k : Type u) [Field k] (M n : ℕ)
    (a : ULift.{u} (Fin M)) :
    (affine_space_reindex_inl k M n).appTop (poly_ring_equiv_global_sections k (ULift.{u} (Fin M)) (MvPolynomial.X a)) =
      poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inl a.down) : ULift.{u} (Fin M ⊕ Fin n))) := by
  obtain ⟨a⟩ := a
  simp

theorem spec_top_iso_symm_eq_inclusion (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (ULift.{u} (Fin M)) k) :
    (poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))).symm
        ((affine_space_reindex_inl k M n).appTop (poly_ring_equiv_global_sections k (ULift.{u} (Fin M)) p)) =
      mv_polynomial_inclusion k M n p := by
  have key :
      ((poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp
          ((((affine_space_reindex_inl k M n).appTop).hom).comp
            ((poly_ring_equiv_global_sections k (ULift.{u} (Fin M))).toRingHom))
        = mv_polynomial_inclusion k M n := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show (poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((affine_space_reindex_inl k M n).appTop
            (poly_ring_equiv_global_sections k (ULift.{u} (Fin M)) (MvPolynomial.C c)))
          = mv_polynomial_inclusion k M n (MvPolynomial.C c)
      rw [spec_top_iso_compat_constant, RingEquiv.symm_apply_apply, mv_polynomial_inclusion_preserves_constants]
    · intro a
      show (poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))).symm
          ((affine_space_reindex_inl k M n).appTop
            (poly_ring_equiv_global_sections k (ULift.{u} (Fin M)) (MvPolynomial.X a)))
          = mv_polynomial_inclusion k M n (MvPolynomial.X a)
      rw [spec_top_iso_compat_variable, RingEquiv.symm_apply_apply]
      simp [mv_polynomial_inclusion]
  exact RingHom.congr_fun key p

theorem split_eval2_hom_decomposition (k : Type u) [Field k] (M n : ℕ) :
    ((poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))).symm.toRingHom).comp (affine_coord_eval_hom k M n) =
      MvPolynomial.eval₂Hom
        ((mv_polynomial_inclusion k M n).comp ((poly_ring_equiv_global_sections k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    have h := spec_top_iso_symm_eq_inclusion k M n
      ((poly_ring_equiv_global_sections k (ULift.{u} (Fin M))).symm t)
    simp only [RingEquiv.apply_symm_apply] at h
    simpa using h
  · intro i
    simp

theorem split_eval2_element_decomposition (k : Type u) [Field k] (M n : ℕ)
    (p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    (poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))).symm (affine_coord_eval_hom k M n p) =
      MvPolynomial.eval₂
        ((mv_polynomial_inclusion k M n).comp ((poly_ring_equiv_global_sections k (ULift.{u} (Fin M))).symm.toRingHom))
        (fun i : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))) p :=
  RingHom.congr_fun (split_eval2_hom_decomposition k M n) p

private theorem pderiv_commutes_with_eval2_on_splitting (k : Type u) [Field k] (M n : ℕ)
    (f : Γ(affine_space k (ULift.{u} (Fin M)), ⊤) →+*
      MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) (i : Fin n)
    (hf : ∀ t, MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) (f t) = 0)
    (p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.eval₂ f
          (fun j : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) p) =
      MvPolynomial.eval₂ f
        (fun j : Fin n =>
          MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)))
        (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on
  · rename_i t
    rw [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero]
    exact hf t
  · rename_i q r hq hr
    simp [MvPolynomial.eval₂_add, hq, hr]
  · rename_i q j hq
    have hX : MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        (MvPolynomial.X (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n)) :
          MvPolynomial (ULift.{u} (Fin M ⊕ Fin n)) k) =
        MvPolynomial.eval₂ f
          (fun l : Fin n =>
            MvPolynomial.X (ULift.up (Sum.inr l) : ULift.{u} (Fin M ⊕ Fin n)))
          (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      by_cases h : i = j
      · subst h
        simp
      · simp [MvPolynomial.pderiv_X, h]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.pderiv_mul,
      MvPolynomial.eval₂_add, hq, hX]

theorem pderiv_commutes_with_splitting_map (k : Type u) [Field k] (M n : ℕ) (i : Fin n)
    (p : MvPolynomial (Fin n) Γ(affine_space k (ULift.{u} (Fin M)), ⊤)) :
    MvPolynomial.pderiv (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n))
        ((poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))).symm (affine_coord_eval_hom k M n p)) =
      (poly_ring_equiv_global_sections k (ULift.{u} (Fin M ⊕ Fin n))).symm
        (affine_coord_eval_hom k M n (MvPolynomial.pderiv i p)) := by
  rw [split_eval2_element_decomposition, split_eval2_element_decomposition]
  refine pderiv_commutes_with_eval2_on_splitting k M n
    ((mv_polynomial_inclusion k M n).comp ((poly_ring_equiv_global_sections k (ULift.{u} (Fin M))).symm.toRingHom)) i ?_ p
  intro t
  rw [RingHom.comp_apply]
  exact pderiv_new_var_of_included_poly_is_zero k M n i _

end ideal_sheaf_smooth_resolution

end
