import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace cofinal_bound_existence

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def conj {R : Type} [Field R] (σ : R ≃+* R) (a : Derivation ℤ R R) : Derivation ℤ R R :=
  Derivation.mk'
    { toFun := fun f => σ (a (σ.symm f))
      map_add' := fun f g => by simp
      map_smul' := fun n f => by simp }
    (fun f g => by simp [Derivation.leibniz, smul_eq_mul])

theorem conj_apply_conjugate_derivation_transform {R : Type} [Field R] (σ : R ≃+* R) (a : Derivation ℤ R R) (f : R) :
    conj σ a f = σ (a (σ.symm f)) := rfl

theorem derivation_vanishing_on_algebraic_set_is_zero [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) {t : Ω} (hb : transcendental_extension_setup L t) (D : Derivation ℤ Ω Ω)
    (hL : ∀ c : L, D (algebraMap L Ω c) = 0) (ht : D t = 0) : D = 0 := by
  let K : IntermediateField L Ω :=
    { carrier := {c | D c = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        simp [Derivation.leibniz, ha, hb]
      one_mem' := by simp
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by simp [ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := hL
      inv_mem' := fun a (ha : D a = 0) => by
        show D a⁻¹ = 0
        by_cases h0 : a = 0
        · simp [h0]
        · have h1 := D.leibniz a a⁻¹
          rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero, ha, smul_zero, add_zero, smul_eq_mul] at h1
          exact (mul_eq_zero.1 h1.symm).resolve_left h0 }
  have hle : L⟮t⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.2 ht
  have : CharZero Ω := alg_closed_char_zero_with_transcendental_ext.char_zero_k F
  have : Algebra.IsAlgebraic L⟮t⟯ Ω := hb.alg
  obtain ⟨A, -, hA⟩ := k.def_X.unique_derivation_ext L⟮t⟯ Ω 0
  have h1 := hA D fun c => by simpa using (show D c.1 = 0 from hle c.2)
  have h2 := hA 0 fun c => by simp
  exact h1.trans h2.symm

theorem galois_aut_fixes_base {t : Ω} (N : finite_intermediate_fields L t) (γ : Ω ≃ₐ[N.1] Ω) {c : Ω} (hc : c ∈ L⟮t⟯) : γ c = c :=
  γ.commutes ⟨c, N.1.algebraMap_mem ⟨c, hc⟩⟩

theorem conj_derivation_eq_self [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) {t : Ω} (hb : transcendental_extension_setup L t) (d : Derivation ℤ Ω Ω) (hd : d t = 1)
    (hL : ∀ c : L, d (algebraMap L Ω c) = 0) (γ : Ω ≃+* Ω) (hγ : ∀ c ∈ L⟮t⟯, γ c = c) : conj γ d = d := by
  have hs : ∀ c ∈ L⟮t⟯, γ.symm c = c := fun c hc => by
    conv_lhs => rw [← hγ c hc]
    exact γ.symm_apply_apply c
  have h0 := derivation_vanishing_on_algebraic_set_is_zero (F := F) k hb (conj γ d - d) (fun c => by
      have hc := IntermediateField.algebraMap_mem L⟮t⟯ c
      simp [conj_apply_conjugate_derivation_transform, hs _ hc, hL])
    (by
      have hc := IntermediateField.mem_adjoin_simple_self L t
      simp [conj_apply_conjugate_derivation_transform, hs _ hc, hd])
  exact sub_eq_zero.1 h0

theorem derivation_commutes_with_automorphism_conjugated_derivation_automorphism [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) {t : Ω} (hb : transcendental_extension_setup L t) (X : Frame Ω F) (a : Derivation ℤ F F)
    (d : Derivation ℤ Ω Ω) (hd : d t = 1) (hL : ∀ c : L, d (algebraMap L Ω c) = 0) (hda : good_element_condition_growth_sequence_moments d a)
    (σ : F ≃+* F) (γ : Ω ≃+* Ω) (hγ : ∀ c ∈ L⟮t⟯, γ c = c)
    (hσ : ∀ c, σ (algebraMap Ω F c) = algebraMap Ω F (γ c)) (hx : σ X.x = X.x) (hax : σ (a X.x) = a X.x)
    (f : F) : a (σ f) = σ (a f) := by
  have h_d_card_le := conj_derivation_eq_self (F := F) k hb d hd hL γ hγ
  have hsx : σ.symm X.x = X.x := by
    conv_lhs => rw [← hx]
    exact σ.symm_apply_apply _
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ c, σ.symm (algebraMap Ω F c) = algebraMap Ω F (γ.symm c) := fun c => by
    apply σ.injective
    rw [σ.apply_symm_apply, hσ, γ.apply_symm_apply]
  have hlift : good_element_condition_growth_sequence_moments d (conj σ a) := fun c => by
    rw [conj_apply_conjugate_derivation_transform, eval2_homogeneous_scaling_compatible_embedding_lifting, hda, hσ, ← conj_apply_conjugate_derivation_transform, h_d_card_le]
  have complex_sign_to_zmod2 : conj σ a X.x = a X.x := by rw [conj_apply_conjugate_derivation_transform, hsx, hax]
  obtain ⟨_, -, huniq⟩ := (k.pairing Ω F X).1 d (a X.x)
  have he : conj σ a = a := (huniq _ ⟨hlift, complex_sign_to_zmod2⟩).trans (huniq _ ⟨hda, rfl⟩).symm
  calc a (σ f) = conj σ a (σ f) := by rw [he]
    _ = σ (a f) := by rw [conj_apply_conjugate_derivation_transform, σ.symm_apply_apply]

end cofinal_bound_existence

open cofinal_bound_existence in
theorem extended_scheme_structure_implies_cofinal_bound_main : extended_scheme_implies_cofinal_bound_existence := by
  intro k L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE N₀
  obtain ⟨C, hC⟩ := k.family L Ω F t hb E.X
  obtain ⟨d, hd, tower_degree_lower_bound, hda⟩ := hE.lift
  choose Nf nf_exists using C.cont
  let S : Finset F := insert (E.a E.X.x) (Finset.univ.image E.h ∪ E.l)
  let A : Finset Ω := Finset.univ.image E.κ ∪ Finset.univ.image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2
  obtain ⟨N, h0, hs, hA, -⟩ := bracketing_existence_bound (k.local_existence_main hb) (insert none (S.image some))
    (fun o => o.elim C.N Nf) N₀ A
  have h_c0_le_n : C.N.1 ≤ N.1 := hs none (Finset.mem_insert_self _ _)
  have hfN : ∀ f ∈ S, (Nf f).1 ≤ N.1 := fun f hf =>
    hs (some f) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf))
  have hfix : ∀ (γ : Ω ≃ₐ[N.1] Ω), ∀ f ∈ S, C.ρ (quadratic_integral_bound h_c0_le_n γ) f = f := fun γ f hf =>
    nf_exists f _ fun a ha => γ.commutes ⟨a, hfN f hf ha⟩
  let j : (Ω ≃ₐ[N.1] Ω) → FieldIsomorphism Ω F F := fun γ =>
    ⟨C.ρ (quadratic_integral_bound h_c0_le_n γ), γ.toRingEquiv, fun c => C.aeval_intertwining _ c⟩
  refine ⟨N, j, h0, ⟨fun γ c => rfl, fun γ => ?_, fun f => ?_, fun f => ⟨Nf f, fun γ γ' hγ => ?_⟩⟩⟩
  · have hγ : ∀ c ∈ L⟮t⟯, γ c = c := fun c hc => galois_aut_fixes_base N γ hc
    have hx : C.ρ (quadratic_integral_bound h_c0_le_n γ) E.X.x = E.X.x := hC ▸ C.fix _
    have hax := hfix γ _ (Finset.mem_insert_self _ _)
    refine ⟨fun c => hγ _ (IntermediateField.algebraMap_mem _ c), hγ _ (IntermediateField.mem_adjoin_simple_self L t),
      hx, fun f => derivation_commutes_with_automorphism_conjugated_derivation_automorphism k hb E.X E.a d hd tower_degree_lower_bound hda _ γ.toRingEquiv hγ (fun c => C.aeval_intertwining _ c) hx hax f,
      fun i => hfix γ _ ?_, fun i => γ.commutes ⟨_, hA _ ?_⟩, fun a i => γ.commutes ⟨_, hA _ ?_⟩,
      fun q hq => hfix γ q ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, i), Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)
  · have : quadratic_integral_bound h_c0_le_n (1 : Ω ≃ₐ[N.1] Ω) = 1 := AlgEquiv.ext fun _ => rfl
    show C.ρ (quadratic_integral_bound h_c0_le_n 1) f = f
    rw [this, map_one]
    rfl
  · have hg' : C.ρ ((quadratic_integral_bound h_c0_le_n γ')⁻¹ * quadratic_integral_bound h_c0_le_n γ) f = f := nf_exists f _ fun a ha => by
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, coercion_compat_galois_action, hγ a ha]
      exact (quadratic_integral_bound h_c0_le_n γ').symm_apply_apply a
    show C.ρ (quadratic_integral_bound h_c0_le_n γ) f = C.ρ (quadratic_integral_bound h_c0_le_n γ') f
    rw [← mul_inv_cancel_left (quadratic_integral_bound h_c0_le_n γ') (quadratic_integral_bound h_c0_le_n γ), map_mul, RingAut.mul_apply, hg']

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
