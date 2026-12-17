import Proofs.ideal_radical_properties
import Proofs.gl_substitution_transfer

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ideal_saturation_main_theorems.W.trivial_type_class

variable {N n : ℕ} {A : Type} [CommRing A] {I : Ideal (exponential_map_posdef N A)}

theorem existence_of_witness_ideal_theory_field_points {a b e : ℕ} {γ : atom_collection N n a A} (h : exists_good_kahler_form n a b e I γ) (k : Type) [Field k] (φ : A →+* k)
    (x : Fin N → k) (h0 : x ≠ 0) (hx : ∀ f ∈ I, eval₂ φ x f = 0) : ∃ w, matrix_submodule_retraction (n := n) I φ x w := by
  obtain ⟨w, -, h1, h2, -⟩ := h.2 k φ x h0 hx
  exact ⟨w, h1, h2⟩

theorem trivial_ideal_case (h : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w, matrix_submodule_retraction (n := n) I φ x w) : exists_good_kahler_form n 0 0 0 I fun _ _ => 1 := by
  refine ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun k _ φ x h0 hx => ?_⟩
  obtain ⟨w, h1, h2⟩ := h k φ x h0 hx
  exact ⟨w, 1, h1, h2, one_ne_zero, fun _ _ => by simp⟩

theorem hom {d : ℕ} (h : ∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) (f : exponential_map_posdef N A) (hf : f ∈ I)
    (m : ℕ) : homogeneousComponent m f ∈ I := by
  classical
  refine (h _).2 fun l => ?_
  obtain ⟨e, he⟩ := (h f).1 hf l
  refine ⟨e, ?_⟩
  let _ := MvPolynomial.gradedAlgebra (σ := Fin N) (R := A)
  have h1 := Ideal.homogeneous_span (homogeneousSubmodule (Fin N) A) {g | g ∈ I ∧ g.IsHomogeneous d}
    (fun g hg => ⟨d, hg.2⟩) (m + e) he
  erw [decomposition.decompose'_apply] at h1
  rwa [mul_comm, etale_subring_valuation.homogeneous_component_rename_mul_pow f _ (by simpa using (isHomogeneous_X A l).pow e) (Nat.le_add_left e m), Nat.add_sub_cancel,
    mul_comm] at h1

theorem up {d D : ℕ} (hD : d ≤ D) (h : ∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) (f : exponential_map_posdef N A) :
    f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous D}) f := by
  refine ⟨fun hf l => ?_, fun hf => (h f).2 fun l => ?_⟩
  · obtain ⟨e, he⟩ := (h f).1 hf l
    refine ⟨D - d + e, ?_⟩
    rw [pow_add, mul_assoc]
    refine Submodule.span_induction (p := fun g _ => X l ^ (D - d) * g ∈ Ideal.span {g | g ∈ I ∧ g.IsHomogeneous D})
      (fun g hg => Ideal.subset_span ⟨I.mul_mem_left _ hg.1, ?_⟩) (by simp) (fun g g' _ _ h1 h2 => ?_)
      (fun c g _ h1 => ?_) he
    · have h1 := ((isHomogeneous_X A l).pow (D - d)).mul hg.2
      rwa [one_mul, Nat.sub_add_cancel hD] at h1
    · rw [mul_add]; exact add_mem h1 h2
    · rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ h1
  · obtain ⟨e, he⟩ := hf l
    obtain ⟨e', coroot_commutes_with_other_e⟩ := (h _).1 (Ideal.span_le.2 (fun g hg => hg.1) he) l
    exact ⟨e' + e, by rwa [pow_add, mul_assoc]⟩

theorem prime_ideal_preserved_under_group_action (hS : derivation_frame_existence.subst_operational_identities) (lower_half_digit : gl_action_axioms) (g : GL (Fin N) A) {k : Type} [Field k] (φ : A →+* k)
    (h : ∃ P : Ideal (exponential_map_posdef N k), P.IsPrime ∧ (∀ f, f ∈ P ↔ truncation_cone_approximation (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0) :
    ∃ P : Ideal (exponential_map_posdef N k), P.IsPrime ∧ (∀ f, f ∈ P ↔ truncation_cone_approximation ((move g I).map (map φ)) f) ∧
      ∀ f ∈ P, f.IsHomogeneous 1 → f = 0 := by
  obtain ⟨P, h1, h2, h3⟩ := h
  obtain rfl : P = saturation_2 (I.map (map φ)) := Ideal.ext h2
  rw [(lower_half_digit N A I g).2.2.2.2.2.1 k φ]
  generalize Matrix.GeneralLinearGroup.map φ g = g'
  generalize I.map (map φ) = M at *
  have hm : ∀ f, f ∈ saturation_2 (move g' M) ↔ derivation_frame_existence.subst (g'⁻¹).val f ∈ saturation_2 M := fun f => by
    rw [(lower_half_digit N k M g').2.2.2.1, ← (lower_half_digit N k (saturation_2 M) g').2.1, (etale_subring_valuation.subst_gl_inverse hS g' f).1]
  refine ⟨saturation_2 (move g' M), ⟨fun e => h1.ne_top ?_, fun {f f'} hf => ?_⟩, fun _ => Iff.rfl, fun f hf hh => ?_⟩
  · rw [Ideal.eq_top_iff_one] at e ⊢
    simpa [derivation_frame_existence.subst] using (hm 1).1 e
  · rw [hm, hm]
    exact h1.mem_or_mem (by simpa [derivation_frame_existence.subst] using (hm _).1 hf)
  · rw [← (etale_subring_valuation.subst_gl_inverse hS g' f).1, h3 _ ((hm f).1 hf) ((hS N k f).2.2.1 _ 1 hh)]
    simp [derivation_frame_existence.subst]

theorem mul_mem_pow_subgroup {B k : Type} [CommRing B] [CommRing k] (ψ : A →+* B) (φ : B →+* k) :
    (I.map (map ψ)).map (map φ) = I.map (map (φ.comp ψ)) := by
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun f => map_map ψ φ f

theorem build_monic_poly {R : Type} [CommRing R] (P : Ideal (exponential_map_posdef N R)) [P.IsPrime] : ∃ (L : Type) (_ : Field L) (ψ : R →+* L)
    (x : Fin N → L), ∀ f, eval₂ ψ x f = 0 ↔ f ∈ P := by
  let η : exponential_map_posdef N R →+* FractionRing (exponential_map_posdef N R ⧸ P) := (algebraMap (exponential_map_posdef N R ⧸ P) _).comp (Ideal.Quotient.mk P)
  refine ⟨_, inferInstance, η.comp C, fun i => η (X i), fun f => ?_⟩
  have e : eval₂ (η.comp C) (fun i => η (X i)) f = η f :=
    (eval₂_comp_left η C X f).symm.trans (congrArg η (eval₂_eta f))
  rw [e, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ (IsFractionRing.injective (exponential_map_posdef N R ⧸ P) _)

theorem evaluation_2 [Nontrivial A] (h : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (exponential_map_posdef N k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ truncation_cone_approximation (I.map (map φ)) f)) : ∃ (L : Type) (_ : Field L) (ψ : A →+* L) (x : Fin N → L), is_pull_family I ψ x := by
  obtain ⟨𝔪, h_ne_top_2⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field 𝔪
  obtain ⟨P, h1, h2⟩ := h (A ⧸ 𝔪) (Ideal.Quotient.mk 𝔪)
  obtain ⟨L, _, ψ, x, hx⟩ := build_monic_poly P
  refine ⟨L, inferInstance, ψ.comp (Ideal.Quotient.mk 𝔪), x, fun h0 => h1.ne_top ?_, fun f hf => ?_⟩
  · refine (Ideal.eq_top_iff_one _).2 ((h2 1).2 fun l => ?_)
    obtain ⟨e, he⟩ := (h2 (X l)).1 ((hx _).1 (by rw [eval₂_X, h0]; rfl)) l
    exact ⟨e + 1, by rwa [mul_one, pow_succ]⟩
  · rw [← eval₂_map]
    exact (hx _).2 ((h2 _).2 (index_type_main.ideal_leq_radical _ (Ideal.mem_map_of_mem _ hf)))

theorem le {k : Type} [Field k] {w : Fin (n + 1) → Fin N → k} (h : LinearIndependent k w) : n + 1 ≤ N := by
  simpa using h.fintype_card_le_finrank

end ideal_saturation_main_theorems.W.trivial_type_class
