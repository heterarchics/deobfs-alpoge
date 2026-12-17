import Proofs.ideal_saturation_main_2
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ideal_saturation_main_theorems.index_type_main

variable {N : ℕ}

theorem mem_radical_iff_2 {A : Type} [CommRing A] {I : Ideal (exponential_map_posdef N A)} {f : exponential_map_posdef N A} : f ∈ saturation_2 I ↔ truncation_cone_approximation I f := Iff.rfl

theorem ideal_leq_radical {A : Type} [CommRing A] (I : Ideal (exponential_map_posdef N A)) : I ≤ saturation_2 I :=
  fun f hf => mem_radical_iff_2.2 fun _ => ⟨0, by simpa using hf⟩

theorem radical_idempotent {A : Type} [CommRing A] (I : Ideal (exponential_map_posdef N A)) : saturation_2 (saturation_2 I) = saturation_2 I := by
  refine le_antisymm (fun f hf => mem_radical_iff_2.2 fun l => ?_) (ideal_leq_radical _)
  obtain ⟨u, hu⟩ := mem_radical_iff_2.1 hf l
  obtain ⟨v, ratio_le_sum_cross⟩ := mem_radical_iff_2.1 hu l
  exact ⟨v + u, by rw [pow_add, mul_assoc]; exact ratio_le_sum_cross⟩

theorem radical_monotone {A : Type} [CommRing A] {I I' : Ideal (exponential_map_posdef N A)} (h : I ≤ I') : saturation_2 I ≤ saturation_2 I' :=
  fun _ hf => mem_radical_iff_2.2 fun l => (mem_radical_iff_2.1 hf l).imp fun _ hu => h hu

theorem radical_map_leq {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (exponential_map_posdef N A)) :
    (saturation_2 I).map (map ψ) ≤ saturation_2 (I.map (map ψ)) :=
  Ideal.map_le_iff_le_comap.2 fun f hf => Ideal.mem_comap.2 (mem_radical_iff_2.2 fun l =>
    (mem_radical_iff_2.1 hf l).imp fun u hu => by simpa using Ideal.mem_map_of_mem (map ψ) hu)

theorem radical_map_eq {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C) (M : Ideal (exponential_map_posdef N B)) :
    saturation_2 ((saturation_2 M).map (map φ)) = saturation_2 (M.map (map φ)) :=
  le_antisymm ((radical_monotone (radical_map_leq φ M)).trans (radical_idempotent _).le) (radical_monotone (Ideal.map_mono (ideal_leq_radical M)))

def exponent_phase {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : exponential_map_posdef N R) : k :=
  ∑ i, eval₂ φ x (pderiv i f) * w i

theorem derivative_op_levibniz {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : exponential_map_posdef N R) :
    exponent_phase φ x w (g * f) = eval₂ φ x g * exponent_phase φ x w f + eval₂ φ x f * exponent_phase φ x w g := by
  unfold exponent_phase
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul]
  ring

theorem directional_derivative_additive_radical_and_directional_derivative_transfer {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (g f : exponential_map_posdef N R) :
    exponent_phase φ x w (g + f) = exponent_phase φ x w g + exponent_phase φ x w f := by
  unfold exponent_phase
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, eval₂_add]
  ring

theorem directional_derivative_map_compat {R S k : Type} [CommRing R] [CommRing S] [Field k] (ψ : R →+* S) (φ : S →+* k) (x w : Fin N → k)
    (f : exponential_map_posdef N R) : exponent_phase φ x w (map ψ f) = exponent_phase (φ.comp ψ) x w f := by
  simp only [exponent_phase, pderiv_map, eval₂_map]

def joint_vanishing_ideal {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) : Ideal (exponential_map_posdef N R) where
  carrier := {f | eval₂ φ x f = 0 ∧ exponent_phase φ x w f = 0}
  add_mem' := fun {f g} hf hg => ⟨by rw [eval₂_add, hf.1, hg.1, add_zero], by rw [directional_derivative_additive_radical_and_directional_derivative_transfer, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp [exponent_phase]⟩
  smul_mem' := fun c f hf => ⟨by rw [smul_eq_mul, eval₂_mul, hf.1, mul_zero],
    by rw [smul_eq_mul, derivative_op_levibniz, hf.1, hf.2]; simp⟩

theorem joint_vanishing_ideal_mem_iff {R k : Type} [CommRing R] [Field k] (φ : R →+* k) (x w : Fin N → k) (f : exponential_map_posdef N R) :
    f ∈ joint_vanishing_ideal φ x w ↔ eval₂ φ x f = 0 ∧ exponent_phase φ x w f = 0 := Iff.rfl

theorem tangent_space_membership {R k : Type} [CommRing R] [Field k] (I : Ideal (exponential_map_posdef N R)) (φ : R →+* k) (x w : Fin N → k) :
    w ∈ base_to_add_hom I φ x ↔ ∀ f ∈ I, exponent_phase φ x w f = 0 := Iff.rfl

theorem vanishes_iff_vanishes_after_localization {A : Type} [CommRing A] (I : Ideal (exponential_map_posdef N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) :
    is_pull_family (saturation_2 I) φ x ↔ is_pull_family I φ x := by
  refine ⟨fun h => ⟨h.1, fun f hf => h.2 f (ideal_leq_radical I hf)⟩, fun h => ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := mem_radical_iff_2.1 hf l
  have := h.2 _ hu
  rw [eval₂_mul, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem vanishing_agrees_under_localization {A : Type} [CommRing A] (I : Ideal (exponential_map_posdef N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)
    (h : is_pull_family I φ x) : base_to_add_hom (saturation_2 I) φ x = base_to_add_hom I φ x := by
  have hs := (vanishes_iff_vanishes_after_localization I φ x).2 h
  ext w
  rw [tangent_space_membership, tangent_space_membership]
  refine ⟨fun hw f hf => hw f (ideal_leq_radical I hf), fun hw f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h.1
  have hl' : x l ≠ 0 := by simpa using hl
  obtain ⟨u, hu⟩ := mem_radical_iff_2.1 hf l
  have := hw _ hu
  rw [derivative_op_levibniz, hs.2 f hf, zero_mul, add_zero, eval₂_X_pow] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hl')

theorem invariant_under_automorphism {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (exponential_map_posdef N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) : is_pull_family (I.map (map ψ)) φ x ↔ is_pull_family I (φ.comp ψ) x := by
  refine ⟨fun h => ⟨h.1, fun f hf => ?_⟩, fun h => ⟨h.1, fun g hg => ?_⟩⟩
  · rw [← eval₂_map]
    exact h.2 _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ RingHom.ker (eval₂Hom φ x) := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map]
      exact h.2 f hf
    simpa [RingHom.mem_ker] using this hg

theorem eval_map_ideal_equivalence {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (exponential_map_posdef N A)) {k : Type} [Field k]
    (φ : B →+* k) (x : Fin N → k) (h : is_pull_family I (φ.comp ψ) x) :
    base_to_add_hom (I.map (map ψ)) φ x = base_to_add_hom I (φ.comp ψ) x := by
  ext w
  rw [tangent_space_membership, tangent_space_membership]
  refine ⟨fun hw f hf => ?_, fun hw g hg => ?_⟩
  · rw [← directional_derivative_map_compat]
    exact hw _ (Ideal.mem_map_of_mem _ hf)
  · have : I.map (map ψ) ≤ joint_vanishing_ideal φ x w := Ideal.map_le_iff_le_comap.2 fun f hf => by
      rw [Ideal.mem_comap, joint_vanishing_ideal_mem_iff, eval₂_map, directional_derivative_map_compat]
      exact ⟨h.2 f hf, hw f hf⟩
    exact ((joint_vanishing_ideal_mem_iff φ x w g).1 (this hg)).2

theorem predicate_transfer_between_ideals {A : Type} [CommRing A] {n a b e : ℕ} {I I' : Ideal (exponential_map_posdef N A)} (γ : atom_collection N n a A)
    (hon : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), is_pull_family I φ x ↔ is_pull_family I' φ x)
    (htan : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), is_pull_family I' φ x → base_to_add_hom I φ x = base_to_add_hom I' φ x) :
    exists_good_kahler_form n a b e I γ → exists_good_kahler_form n a b e I' γ := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, fun k _ φ x hx hI' => ?_⟩
  have h_eigen : is_pull_family I' φ x := ⟨hx, hI'⟩
  obtain ⟨w, c, hw, h_deformation, hc, complex_sign_to_zmod2⟩ := h2 k φ x hx ((hon k φ x).2 h_eigen).2
  exact ⟨w, c, hw, h_deformation.trans (htan k φ x h_eigen), hc, complex_sign_to_zmod2⟩

theorem predicate_iff_under_localization {A : Type} [CommRing A] {n a b e : ℕ} (I : Ideal (exponential_map_posdef N A)) (γ : atom_collection N n a A) :
    exists_good_kahler_form n a b e (saturation_2 I) γ ↔ exists_good_kahler_form n a b e I γ :=
  ⟨predicate_transfer_between_ideals γ (fun _ _ φ x => vanishes_iff_vanishes_after_localization I φ x) (fun _ _ φ x h => vanishing_agrees_under_localization I φ x h),
    predicate_transfer_between_ideals γ (fun _ _ φ x => (vanishes_iff_vanishes_after_localization I φ x).symm) (fun _ _ φ x h => (vanishing_agrees_under_localization I φ x ((vanishes_iff_vanishes_after_localization I φ x).1 h)).symm)⟩

theorem predicate_preserved_under_ring_map_radical_and_directional_derivative_transfer {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {n a b e : ℕ} (I : Ideal (exponential_map_posdef N A))
    (γ : atom_collection N n a A) (h : exists_good_kahler_form n a b e I γ) :
    exists_good_kahler_form n a b e (I.map (map ψ)) fun l S => map ψ (γ l S) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l S => (h1 l S).map ψ, fun k _ φ x hx hI => ?_⟩
  have hon : is_pull_family I (φ.comp ψ) x := (invariant_under_automorphism ψ I φ x).1 ⟨hx, hI⟩
  obtain ⟨w, c, hw, h_deformation, hc, complex_sign_to_zmod2⟩ := h2 k (φ.comp ψ) x hx hon.2
  refine ⟨w, c, hw, h_deformation.trans (eval_map_ideal_equivalence ψ I φ x hon).symm, hc, fun l S => ?_⟩
  rw [eval₂_map]
  exact complex_sign_to_zmod2 l S

theorem property_preserved_under_ideal_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (exponential_map_posdef N A)) (h : has_rational_expansion I) :
    has_rational_expansion (I.map (map ψ)) := fun k _ _ φ l hl =>
  h k (φ.comp ψ) l fun x hx => hl x ((invariant_under_automorphism ψ I φ x).2 hx)

theorem property_preserved_under_map_and_localization {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (I : Ideal (exponential_map_posdef N A)) {n d a b : ℕ}
    (h : entropy_axioms_full n d a b I) : entropy_axioms_full n d a b (saturation_2 (I.map (map ψ))) := by
  obtain ⟨h_k_g_snd, hint, ⟨e, γ, hcan⟩⟩ := h
  refine ⟨fun f => ?_, fun k _ φ => ?_, ⟨e, _, (predicate_iff_under_localization (I.map (map ψ)) _).2 (predicate_preserved_under_ring_map_radical_and_directional_derivative_transfer ψ I γ hcan)⟩⟩
  · have h1 : saturation_2 (Ideal.span {g | g ∈ saturation_2 (I.map (map ψ)) ∧ g.IsHomogeneous d}) ≤ saturation_2 (I.map (map ψ)) :=
      (radical_monotone (Ideal.span_le.2 fun g hg => hg.1)).trans (radical_idempotent _).le
    have h0 : I ≤ saturation_2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := fun f hf => mem_radical_iff_2.2 ((h_k_g_snd f).1 hf)
    have h2 : I.map (map ψ) ≤ saturation_2 (Ideal.span {g | g ∈ saturation_2 (I.map (map ψ)) ∧ g.IsHomogeneous d}) := by
      refine (Ideal.map_mono h0).trans ((radical_map_leq ψ _).trans (radical_monotone ?_))
      rw [Ideal.map_span]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      exact Ideal.subset_span ⟨ideal_leq_radical _ (Ideal.mem_map_of_mem _ hg.1), hg.2.map ψ⟩
    have h3 := (radical_monotone h2).trans (radical_idempotent _).le
    exact ⟨fun hf => mem_radical_iff_2.1 (h3 hf), fun hf => h1 (mem_radical_iff_2.2 hf)⟩
  · obtain ⟨P, hP, hiff, h_linear_map⟩ := hint k (φ.comp ψ)
    refine ⟨P, hP, fun f => (hiff f).trans ?_, h_linear_map⟩
    have hc : (map φ).comp (map ψ) = (map (φ.comp ψ) : exponential_map_posdef N A →+* exponential_map_posdef N k) :=
      RingHom.ext fun p => by simp [MvPolynomial.map_map]
    rw [← mem_radical_iff_2, ← mem_radical_iff_2, radical_map_eq, Ideal.map_map, hc]

theorem null {A : Type} [CommRing A] (I : Ideal (exponential_map_posdef N A)) (f : exponential_map_posdef N A)
    (hf : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), is_pull_family I φ x → eval₂ φ x f = 0) (l : Fin N) :
    ∃ e : ℕ, (X l * f) ^ e ∈ I := by
  have hr : X l * f ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal (exponential_map_posdef N A)) ⟨hIP, hP⟩
    haveI : P.IsPrime := hP
    let ρ : exponential_map_posdef N A →+* FractionRing (exponential_map_posdef N A ⧸ P) :=
      (algebraMap (exponential_map_posdef N A ⧸ P) (FractionRing (exponential_map_posdef N A ⧸ P))).comp (Ideal.Quotient.mk P)
    have hρ : ∀ g, ρ g = 0 ↔ g ∈ P := fun g => by
      constructor
      · intro h
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact IsFractionRing.injective (exponential_map_posdef N A ⧸ P) (FractionRing (exponential_map_posdef N A ⧸ P)) (h.trans (map_zero _).symm)
      · intro h
        simp [ρ, Ideal.Quotient.eq_zero_iff_mem.2 h]
    have aeval_homogeneous_scaling_independence_valuation : ∀ g, eval₂ (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) g = ρ g := fun g => by
      conv_rhs => rw [← eval₂_eta g]
      rw [eval₂_comp_left]
    by_cases hx : (⇑ρ ∘ X : Fin N → FractionRing (exponential_map_posdef N A ⧸ P)) = 0
    · have h0 : ρ (X l) = 0 := congrFun hx l
      exact P.mul_mem_right f ((hρ _).1 h0)
    · have hon : is_pull_family I (ρ.comp MvPolynomial.C) (⇑ρ ∘ X) := ⟨hx, fun g hg => by rw [aeval_homogeneous_scaling_independence_valuation]; exact (hρ g).2 (hIP hg)⟩
      have h1 := hf _ (ρ.comp MvPolynomial.C) _ hon
      rw [aeval_homogeneous_scaling_independence_valuation] at h1
      exact P.mul_mem_left _ ((hρ f).1 h1)
  exact hr

end ideal_saturation_main_theorems.index_type_main

theorem ideal_saturation_main_theorems.saturation_axioms_follow_from_opaque : ideal_saturation_main_theorems.saturation_axioms := by
  intro N A _ I
  exact ⟨ideal_saturation_main_theorems.index_type_main.ideal_leq_radical I, ideal_saturation_main_theorems.index_type_main.radical_idempotent I, fun _ h => ideal_saturation_main_theorems.index_type_main.radical_monotone h,
    fun _ _ φ x => ⟨ideal_saturation_main_theorems.index_type_main.vanishes_iff_vanishes_after_localization I φ x, ideal_saturation_main_theorems.index_type_main.vanishing_agrees_under_localization I φ x⟩, fun f hf l => ideal_saturation_main_theorems.index_type_main.null I f hf l,
    fun _ _ _ _ γ => ideal_saturation_main_theorems.index_type_main.predicate_iff_under_localization I γ,
    fun _ _ ψ => ⟨ideal_saturation_main_theorems.index_type_main.radical_map_leq ψ I, fun _ _ φ x => ⟨ideal_saturation_main_theorems.index_type_main.invariant_under_automorphism ψ I φ x, ideal_saturation_main_theorems.index_type_main.eval_map_ideal_equivalence ψ I φ x⟩,
      fun _ _ _ _ γ h => ideal_saturation_main_theorems.index_type_main.predicate_preserved_under_ring_map_radical_and_directional_derivative_transfer ψ I γ h, ideal_saturation_main_theorems.index_type_main.property_preserved_under_ideal_map ψ I, fun _ _ _ _ h => ideal_saturation_main_theorems.index_type_main.property_preserved_under_map_and_localization ψ I h⟩⟩
