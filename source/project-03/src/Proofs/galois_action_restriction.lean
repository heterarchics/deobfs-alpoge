import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

section section_delta

open Polynomial
open scoped Pointwise

theorem ring_hom_coefficient_agreement {B F : Type*} [CommRing B] [CommRing F] [IsDomain F]
    (e e' : B →+* F) (O : Finset B) (x : B) (hx : x ∈ O)
    (h : ∀ n, e ((∏ y ∈ O, (X - C y)).coeff n) = e' ((∏ y ∈ O, (X - C y)).coeff n)) :
    ∃ y ∈ O, e' x = e y := by
  have hm : (∏ y ∈ O, (X - C y)).map e = (∏ y ∈ O, (X - C y)).map e' := by
    ext n
    simp only [Polynomial.coeff_map]
    exact h n
  have h0 : ((∏ y ∈ O, (X - C y)).map e').eval (e' x) = 0 := by
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  rw [← hm, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨y, hy, hy0⟩ := h0
  refine ⟨y, hy, ?_⟩
  simpa [sub_eq_zero] using hy0

theorem injective_endomorphism_fixes_coefficients {B : Type*} [CommRing B] (g : B →+* B) (hg : Injective g)
    (O : Finset B) (hO : ∀ y ∈ O, g y ∈ O) (n : ℕ) :
    g ((∏ y ∈ O, (X - C y)).coeff n) = (∏ y ∈ O, (X - C y)).coeff n := by
  classical
  have h_zero_locus_prop : O.image g = O :=
    Finset.eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact hO y hy)
      (by rw [Finset.card_image_of_injective O hg])
  rw [← Polynomial.coeff_map, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [← Finset.prod_image (f := fun y => X - C y) hg.injOn, h_zero_locus_prop]

def restrict_automorphism_to_subring {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (S : Subring Ω)
    (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) : S →+* S :=
  (σ.toRingEquiv.toRingHom.comp S.subtype).codRestrict S (fun x => h σ x x.2)

theorem restricted_automorphism_coeq {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) (x : S) :
    (restrict_automorphism_to_subring S h σ x : Ω) = σ x := rfl

theorem galois_action_comp {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ τ : Ω ≃ₐ[L] Ω) :
    (restrict_automorphism_to_subring S h σ).comp (restrict_automorphism_to_subring S h τ) =
      restrict_automorphism_to_subring S h (σ * τ) := by
  ext x
  rfl

theorem galois_action_id {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) :
    restrict_automorphism_to_subring S h 1 = RingHom.id S := by
  ext x
  rfl

theorem galois_action_injective_neron_group_law_main_theorems {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (σ : Ω ≃ₐ[L] Ω) :
    Injective (restrict_automorphism_to_subring S h σ) := fun _ _ hab =>
  Subtype.ext (σ.injective (congrArg Subtype.val hab))

theorem galois_eval_preimage_open {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    [Algebra.IsIntegral L Ω] (x : Ω) (Z : Set Ω) : IsOpen {σ : Ω ≃ₐ[L] Ω | σ x ∈ Z} := by
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨σ • (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x : Set (Ω ≃ₐ[L] Ω)), ?_,
    (stabilizer_isOpen_of_isIntegral x).leftCoset σ, ⟨1, one_mem _, mul_one σ⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have h_sum_elim : τ x = x := hτ
  show (σ * τ) x ∈ Z
  rw [AlgEquiv.mul_apply, h_sum_elim]
  exact hσ

theorem galois_approximation_neron_group_law_main_theorems {L Ω F : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω]
    [Field F] (S : Subring Ω) (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F)
    (he : ∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) (t : Finset S) :
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ a ∈ t, e' a = e (restrict_automorphism_to_subring S h σ a) := by
  classical
  set ρ := restrict_automorphism_to_subring S h with hρ
  let x : MvPolynomial S S := ∑ a ∈ t, MvPolynomial.X a * MvPolynomial.C a
  let Ψ : (t → S) → MvPolynomial S S := fun w =>
    ∑ b : t, MvPolynomial.X (b : S) * MvPolynomial.C (w b)
  have alg_map_coeq : ∀ σ, MvPolynomial.map (ρ σ) x = Ψ (fun b => ρ σ b) := by
    intro σ
    simp only [x, Ψ, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    exact (Finset.sum_coe_sort t (fun a => MvPolynomial.X a * MvPolynomial.C (ρ σ a))).symm
  let orbit_action : Set (MvPolynomial S S) := Set.range fun σ => MvPolynomial.map (ρ σ) x
  have hfin : orbit_action.Finite := by
    let W : Set (t → S) := {w | ∀ a : t, (w a : Ω) ∈ (minpoly L ((a : S) : Ω)).rootSet Ω}
    have hpi : (Set.univ.pi fun a : t => (minpoly L ((a : S) : Ω)).rootSet Ω).Finite :=
      Set.Finite.pi (fun a => Polynomial.rootSet_finite _ _)
    have hinj : Injective fun (w : t → S) (a : t) => (w a : Ω) := fun w w' hw =>
      funext fun a => Subtype.ext (congrFun hw a)
    have hW : W.Finite :=
      (hpi.preimage hinj.injOn).subset (fun w hw a _ => hw a)
    refine (hW.image Ψ).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨fun b => ρ σ b, fun a => ?_, (alg_map_coeq σ).symm⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    rw [hρ, restricted_automorphism_coeq, ← AlgEquiv.coe_toAlgHom,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let O := hfin.toFinset
  have h_x_ne_zero : x ∈ O := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨1, by simp only [hρ, galois_action_id, MvPolynomial.map_id]⟩
  have hO : ∀ σ, ∀ y ∈ O, MvPolynomial.map (ρ σ) y ∈ O := by
    intro σ y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    obtain ⟨τ, rfl⟩ := hy
    exact ⟨σ * τ, by simp only [hρ, MvPolynomial.map_map, galois_action_comp]⟩
  obtain ⟨y, hy, hxy⟩ := ring_hom_coefficient_agreement (MvPolynomial.map e) (MvPolynomial.map e') O x h_x_ne_zero
    (by
      intro n
      ext m
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      set d := ((∏ y ∈ O, (X - C y)).coeff n).coeff m
      have hfix : ∀ σ : Ω ≃ₐ[L] Ω, σ (d : Ω) = d := by
        intro σ
        have := congrArg (fun p : MvPolynomial S S => p.coeff m)
          (injective_endomorphism_fixes_coefficients (MvPolynomial.map (ρ σ))
          (MvPolynomial.map_injective _ (galois_action_injective_neron_group_law_main_theorems S h σ)) O (hO σ) n)
        simp only [MvPolynomial.coeff_map] at this
        exact congrArg Subtype.val this
      obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (d : Ω)).2 hfix
      exact he d c hc.symm)
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨σ, rfl⟩ := hy
  refine ⟨σ, fun a ha => ?_⟩
  have := congrArg (MvPolynomial.eval fun b => if b = a then (1 : F) else 0) hxy
  simpa [x, map_sum, MvPolynomial.map_X, MvPolynomial.map_C, ha] using this

end section_delta

theorem galois_extension_uniqueness_neron_group_law_main_theorems_3 : twist_data := by
  intro L Ω F _ _ _ _ _ S h e e' he
  classical
  let algebraic_height_bounds_3 : S → Set (Ω ≃ₐ[L] Ω) := fun a => {σ | e' a = e (restrict_automorphism_to_subring S h σ a)}
  have hC : ∀ a, IsClosed (algebraic_height_bounds_3 a) := by
    intro a
    have q_exists : algebraic_height_bounds_3 a = {σ : Ω ≃ₐ[L] Ω | σ (a : Ω) ∈ {y | ∃ hy : y ∈ S, e' a = e ⟨y, hy⟩}} := by
      ext σ
      exact ⟨fun hσ => ⟨_, hσ⟩, fun ⟨_, hσ⟩ => hσ⟩
    rw [q_exists, ← isOpen_compl_iff]
    exact galois_eval_preimage_open (L := L) (a : Ω) {y | ∃ hy : y ∈ S, e' a = e ⟨y, hy⟩}ᶜ
  by_contra kernel_nonzero
  have hdis : Disjoint (Set.univ : Set (Ω ≃ₐ[L] Ω)) (⋂ a, algebraic_height_bounds_3 a) := by
    rw [Set.disjoint_left]
    intro σ _ hσ
    exact kernel_nonzero ⟨σ, fun x => Set.mem_iInter.1 hσ x⟩
  obtain ⟨u, hu⟩ := isCompact_univ.elim_finite_subfamily_closed algebraic_height_bounds_3 hC hdis
  obtain ⟨σ, hσ⟩ := galois_approximation_neron_group_law_main_theorems S h e e' he u
  exact Set.disjoint_left.1 hu (Set.mem_univ σ) (Set.mem_iInter₂.2 fun a ha => hσ a ha)

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
