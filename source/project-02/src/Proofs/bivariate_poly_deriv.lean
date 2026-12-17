import Proofs.flat_derivation_extension

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

namespace mv_polynomial_construction_and_singular_locus

open MvPolynomial

def mv_poly_from_coefficients {R : Type*} [CommRing R] (a b : ℕ) (c : ℕ × ℕ → R) : MvPolynomial (Fin 2) R :=
  X 1 ^ a + ∑ p ∈ restrict_2 a b, C (c p) * X 0 ^ p.1 * X 1 ^ p.2

theorem mv_poly_eq_alt_construction {Ω : Type} [Field Ω] (a b : ℕ) (c : ℕ × ℕ → Ω) :
    half_module a b c = mv_poly_from_coefficients a b c := rfl

theorem mv_poly_map_coefficients {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ)
    (c : ℕ × ℕ → R) : map φ (mv_poly_from_coefficients a b c) = mv_poly_from_coefficients a b (fun p => φ (c p)) := by
  simp [mv_poly_from_coefficients, map_sum]

theorem mv_poly_coefficients_agree {R : Type*} [CommRing R] (a b : ℕ) {c c' : ℕ × ℕ → R}
    (h : ∀ p ∈ restrict_2 a b, c p = c' p) : mv_poly_from_coefficients a b c = mv_poly_from_coefficients a b c' := by
  unfold mv_poly_from_coefficients
  rw [Finset.sum_congr rfl fun p hp => by rw [h p hp]]

theorem eval_commutes_with_ring_hom_hensel_setup_definitions {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : σ → R)
    (P : MvPolynomial σ R) : φ (eval q P) = eval (fun i => φ (q i)) (map φ P) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

def pderiv_or_self {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    Option (Fin 2) → MvPolynomial (Fin 2) R
  | none => P
  | some i => pderiv i P

theorem pderiv_or_self_commutes_with_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) (o : Option (Fin 2)) :
    map φ (pderiv_or_self P o) = pderiv_or_self (map φ P) o := by
  cases o <;> simp [pderiv_or_self, pderiv_map]

theorem common_zero_iff_all_derivatives_vanish {Ω : Type} [Field Ω] (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) :
    singular_point f p ↔ ∀ o, eval p (pderiv_or_self f o) = 0 := by
  simp [singular_point, Option.forall, pderiv_or_self]


theorem singular_locus_finite (hPG : irreducibility_criterion_prop) {k F : Type} [Field k] [Field F] [Algebra k F]
    [alg_closed_char_zero_with_transcendental_ext k F] {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : valuation_subring_data_reduced_basis_valuation k F} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) (h : quadratic_extension_data F a b c x y P) :
    {p : Fin 2 → k | singular_point (half_module a b c) p}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((a - 1) * (b - 1) + 1)
  have := hPG k F a b c x y P ha hb hab h t fun p hp => ht hp
  omega

theorem singular_point_is_algebraic (hSub : intermediate_field_finite_generation_and_fixed_point_property) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    (E : IntermediateField ℂ Ω) (f : MvPolynomial (Fin 2) Ω)
    (hf : ∀ σ : Ω →+* Ω, (∀ e ∈ E, σ e = e) → map σ f = f)
    (hfin : {p | singular_point f p}.Finite) {p : Fin 2 → Ω} (hp : singular_point f p) (i : Fin 2) :
    IsAlgebraic E (p i) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  set A := algebraicClosure E Ω
  have hfix : ∀ σ : Ω ≃ₐ[A] Ω, ∀ e ∈ E, σ e = e := fun σ e he =>
    σ.commutes ⟨e, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨e, he⟩ : E))⟩
  set S := hfin.toFinset
  have hmaps : ∀ σ : Ω ≃ₐ[A] Ω, ∀ s ∈ S, (fun j => σ (s j)) ∈ S := by
    intro σ s hs
    rw [Set.Finite.mem_toFinset] at hs ⊢
    refine (common_zero_iff_all_derivatives_vanish _ _).2 fun o => ?_
    have h1 := eval_commutes_with_ring_hom_hensel_setup_definitions (σ : Ω →+* Ω) s (pderiv_or_self f o)
    rw [(common_zero_iff_all_derivatives_vanish _ _).1 hs o, map_zero, pderiv_or_self_commutes_with_map, hf _ (hfix σ)] at h1
    simpa using h1.symm
  set Q : Polynomial Ω := ∏ s ∈ S, (Polynomial.X - Polynomial.C (s i))
  have q_galois_invariant : ∀ σ : Ω ≃ₐ[A] Ω, Q.map (σ : Ω →+* Ω) = Q := by
    intro σ
    have hinj : Function.Injective fun s : Fin 2 → Ω => fun j => σ (s j) := fun s t h =>
      funext fun j => σ.injective (congrFun h j)
    have himage : S.image (fun s : Fin 2 → Ω => fun j => σ (s j)) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hmaps σ))
        (Finset.card_image_of_injective _ hinj).ge
    simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himage]
    rw [Finset.prod_image fun s _ t _ h => hinj h]
    rfl
  have hcoeff : ∀ n, Q.coeff n ∈ A := fun n =>
    (hSub E Ω A A).2 inferInstance _ fun σ => by
      have := congrArg (fun P => Polynomial.coeff P n) (q_galois_invariant σ)
      simpa [Polynomial.coeff_map] using this
  obtain ⟨Q', hQ'⟩ : Q ∈ Polynomial.lifts (algebraMap A Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  rw [Polynomial.coe_mapRingHom] at hQ'
  have h_log_height_nonneg_2 : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (s i)).ne_zero
  have hpS : p ∈ S := (Set.Finite.mem_toFinset _).2 hp
  have hA : IsAlgebraic A (p i) := by
    refine ⟨Q', fun h => h_log_height_nonneg_2 (by rw [← hQ', h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpS (by simp)
  exact hA.restrictScalars (R := E)

theorem is_algebraic_of_algebraic_adjoin {Ω : Type} [Field Ω] [Algebra ℂ Ω] (E : IntermediateField ℂ Ω)
    (T : Set Ω) (hT : ∀ t ∈ T, IsAlgebraic E t)
    (hL : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ T) Ω) : Algebra.IsAlgebraic E Ω := by
  set A := algebraicClosure E Ω
  set L := IntermediateField.adjoin ℂ T
  have h_witness_85 : ∀ l ∈ L, l ∈ A := by
    have : L ≤ A.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.2 fun t ht => mem_algebraicClosure_iff.2 (hT t ht)
    exact fun l hl => this hl
  let ι : L →+* A :=
    { toFun := fun l => ⟨l, h_witness_85 l.1 l.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  refine ⟨fun ω => ?_⟩
  obtain ⟨q, zero_character_bounded_denominator, h_is_algebraic_9⟩ := hL.isAlgebraic ω
  have hA : IsAlgebraic A ω := by
    refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).2 zero_character_bounded_denominator, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact h_is_algebraic_9
  exact hA.restrictScalars (R := E)

abbrev variable_type_a (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) : Type := ↥(restrict_2 a b) ⊕ (↥Z × Fin 2)

abbrev derivative_eval_index_type (Z : Finset (Fin 2 → ℂ)) : Type := ↥Z × Option (Fin 2)

def elem_poly (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (p : ℕ × ℕ) : MvPolynomial (variable_type_a a b Z) ℂ :=
  if h : p ∈ restrict_2 a b then X (Sum.inl ⟨p, h⟩) else 0

def eqn_poly (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (l : derivative_eval_index_type Z) : MvPolynomial (variable_type_a a b Z) ℂ :=
  eval (fun i => X (Sum.inr (l.1, i))) (pderiv_or_self (mv_poly_from_coefficients a b (elem_poly a b Z)) l.2)

def coefficient_assignment (a b : ℕ) (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)) : variable_type_a a b Z → ℂ :=
  Sum.elim (fun p => c p.1) (fun gamma_in_level3_implies => gamma_in_level3_implies.1.1 gamma_in_level3_implies.2)

theorem derivative_eval_commutes_with_ring_hom {a b : ℕ} {Z : Finset (Fin 2 → ℂ)} {S : Type*} [CommRing S]
    (φ : MvPolynomial (variable_type_a a b Z) ℂ →+* S) (l : derivative_eval_index_type Z) :
    φ (eqn_poly a b Z l) = eval (fun i => φ (X (Sum.inr (l.1, i))))
      (pderiv_or_self (mv_poly_from_coefficients a b fun p => φ (elem_poly a b Z p)) l.2) := by
  rw [eqn_poly, eval_commutes_with_ring_hom_hensel_setup_definitions, pderiv_or_self_commutes_with_map, mv_poly_map_coefficients]

theorem boundary_point_in_newton_polygon {a b : ℕ} (ha : 2 ≤ a) : (b, 0) ∈ restrict_2 a b := by
  simp [restrict_2]
  omega

end mv_polynomial_construction_and_singular_locus

open mv_polynomial_construction_and_singular_locus MvPolynomial in
theorem prop_large_implication_c_holds : prop_large_implication_c := by
  classical
  intro h_intro_123 h_intro_var_54 h_one_le_prod hPG hSub g a b ha hb hab hg
  obtain ⟨hcard, c₀, Z, hc₀, morphism_evaluation_at_points, h_eval_bound_2⟩ := h_intro_123 a b ha hb hab
  obtain ⟨Z', h_z_exists_3, h_witness_148⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (a - 1) * (b - 1) / 2 - g) (by omega)
  have hp₀ : ∀ l, eval (coefficient_assignment a b c₀ Z') (eqn_poly a b Z' l) = 0 := by
    rintro ⟨z, o⟩
    have h1 := (common_zero_iff_all_derivatives_vanish _ _).1 (h_eval_bound_2 z (h_z_exists_3 z.2)) o
    rw [derivative_eval_commutes_with_ring_hom, mv_poly_coefficients_agree a b (c' := c₀) fun p hp => by
      simp [elem_poly, hp, coefficient_assignment]]
    simp only [eval_X, coefficient_assignment, Sum.elim_inr]
    exact h1
  obtain ⟨Ω, _, _, _, x, s, hx, hgen, halg, pred_trace, h_root_card_bound⟩ :=
    h_intro_var_54 (variable_type_a a b Z') (derivative_eval_index_type Z') (eqn_poly a b Z') (coefficient_assignment a b c₀ Z') hp₀
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  set c : ℕ × ℕ → Ω := fun p => if h : p ∈ restrict_2 a b then x (Sum.inl ⟨p, h⟩) else 0
  have hc : ∀ p, aeval x (elem_poly a b Z' p) = c p := by
    intro p
    by_cases h : p ∈ restrict_2 a b <;> simp [elem_poly, c, h]
  set q : ↥Z' → Fin 2 → Ω := fun z i => x (Sum.inr (z, i))
  have h_extra_43 : ∀ z, singular_point (half_module a b c) (q z) := by
    intro z
    refine (common_zero_iff_all_derivatives_vanish _ _).2 fun o => ?_
    have h1 := derivative_eval_commutes_with_ring_hom (aeval x).toRingHom (z, o)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hc, hx] at h1
    exact h1.symm
  have hq : Function.Injective q := by
    intro z z' h
    refine Subtype.ext (funext fun i => ?_)
    have h1 := hgen (X (Sum.inr (z, i)) - X (Sum.inr (z', i))) (by
      simpa [sub_eq_zero, q] using congrFun h i)
    simpa [coefficient_assignment, sub_eq_zero] using h1
  have h_tensor_nonzero : c (b, 0) ≠ 0 := by
    intro h0
    have h1 := hgen (X (Sum.inl ⟨(b, 0), boundary_point_in_newton_polygon ha⟩)) (by simpa [c, boundary_point_in_newton_polygon ha] using h0)
    exact hc₀ (by simpa [coefficient_assignment] using h1)
  obtain ⟨F, _, _, _, j_invariant_formula_sigma_embedding_derivations, filtered_measure, P, hP⟩ := h_one_le_prod Ω a b c ha hb hab h_tensor_nonzero
  have gen_bound := hPG Ω F a b c j_invariant_formula_sigma_embedding_derivations filtered_measure P ha hb hab hP (Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨z, rfl⟩
    exact h_extra_43 z)
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_coe] at gen_bound
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_option] at h_root_card_bound
  set E := IntermediateField.adjoin ℂ (c '' restrict_2 a b)
  have h_ce_upper : ∀ p ∈ restrict_2 a b, c p ∈ E := fun p hp => IntermediateField.subset_adjoin _ _ ⟨p, hp, rfl⟩
  have hfin := singular_locus_finite hPG ha hb hab hP
  have hT : ∀ t ∈ Set.range x, IsAlgebraic E t := by
    rintro _ ⟨j | ⟨z, i⟩, rfl⟩
    · have h1 : x (Sum.inl j) = c j.1 := by simp [c, j.2]
      rw [h1]
      exact isAlgebraic_algebraMap (⟨c j.1, h_ce_upper j.1 j.2⟩ : E)
    · refine singular_point_is_algebraic hSub E (half_module a b c) (fun σ hσ => ?_) hfin (h_extra_43 z) i
      rw [mv_poly_eq_alt_construction, mv_poly_map_coefficients]
      exact mv_poly_coefficients_agree a b fun p hp => hσ _ (h_ce_upper p hp)
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, c, j_invariant_formula_sigma_embedding_derivations, filtered_measure,
    P, s, hP, ?_, pred_trace, ?_, is_algebraic_of_algebraic_adjoin E _ hT halg⟩
  · generalize (a - 1) * (b - 1) = N at *
    omega
  · generalize (a - 1) * (b - 1) = N at *
    omega

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
