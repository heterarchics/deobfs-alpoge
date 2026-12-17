import Proofs.derivation_quadratic_form
set_option autoImplicit false

open MvPolynomial
namespace derivation_frame_existence
theorem opaque_implication_chain_4 : subst_operational_identities → derivation_form_gl_invariance := by
  intro pointwise_subset_of_family_eq n d r p c θ k A _ _ _ _ δ F g m hF s
  funext φ
  have f : periodicity_data d (map (φ : A →+* ℂ) F) := ⟨hF.map _, ((pointwise_subset_of_family_eq n A F).2.2.2.2.2.1 ℂ _).2.2.2.2 s⟩
  have f' : periodicity_data d (subst (g.map (φ : A →+* ℂ)).val (map (φ : A →+* ℂ) F)) := ⟨(pointwise_subset_of_family_eq n ℂ _).2.2.1 _ d f.1, (pointwise_subset_of_family_eq n ℂ _).2.2.2.2.1 _ f.2⟩
  have e (P : MvPolynomial (Fin n) A) : map (φ : A →+* ℂ) (subst g.val P) = subst (g.map (φ : A →+* ℂ)).val (map (φ : A →+* ℂ) P) := ((pointwise_subset_of_family_eq n A P).2.2.2.2.2.1 ℂ _).1 _
  have h (P : MvPolynomial (Fin n) A) (a) := (pointwise_subset_of_family_eq n A P).2.2.2.2.2.2.2.2.2 k (δ a)
  have z (a) : θ (map (φ : A →+* ℂ) (subst g.val F)) (map (φ : A →+* ℂ) (extend_derivation_to_poly (δ a) (subst g.val F))) =
      θ (subst (g.map (φ : A →+* ℂ)).val (map (φ : A →+* ℂ) F)) (subst (g.map (φ : A →+* ℂ)).val (map (φ : A →+* ℂ) (extend_derivation_to_poly (δ a) F))) := by
    have q := (h F a).2.2.2 g
    have o := (((h _ a).2.1 d ((pointwise_subset_of_family_eq n A F).2.2.1 g.val d hF)).sub ((pointwise_subset_of_family_eq n A _).2.2.1 g.val d ((h F a).2.1 d hF))).map (φ : A →+* ℂ)
    rw [q, add_sub_cancel_left] at o
    rw [q, map_add, map_add, e F, e, (m.ker _ _ f' o).2, add_zero]
    rw [((pointwise_subset_of_family_eq n A _).2.2.2.2.2.1 ℂ _).2.1, e]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
  refine congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => M.det.re) (Matrix.ext fun a b => ?_)
  rw [Matrix.gram_apply, Matrix.gram_apply, z, z]
  exact m.invariant _ _ _ _ f (((h F a).2.1 d hF).map _) (((h F b).2.1 d hF).map _)
end derivation_frame_existence
