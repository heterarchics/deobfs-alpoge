import Proofs.witt_vector_monomial_evaluation_2
import Proofs.hensel_lifting_witt

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section valuation_linear_combination_transcendence
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem aeval_comp_rename_x (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  · intro i; cases i <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

private theorem map_rename_eq_rename_map (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (φ ∘ c) (φ ∘ x) f := by
  rw [← aeval_comp_rename_x]; rfl

private theorem map_aeval_eq_aeval (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (polynomial_eval_via_hom c x Θ a) = polynomial_eval_via_hom (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [polynomial_eval_via_hom, Polynomial.hom_eval₂, aeval_comp_rename_x]

private theorem avoid_ideal_preserved_under_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem witt_system_preserved_under_map {Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (φ : S →+* S')
    {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : hensel_lifting_filtration.is_solution_def 𝓜 c T Θ v) :
    hensel_lifting_filtration.is_solution_def 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_rename_eq_rename_map]; exact h1.map φ, by rw [← map_aeval_eq_aeval, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_rename_eq_rename_map, ← map_aeval_eq_aeval, ← map_mul, h3 f]

end valuation_linear_combination_transcendence

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem verschiebung_frobenius_mul_identity (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem frobenius_iterate_coeff_zero_witt_vector_irreducible_factorization_3 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem witt_vector_unit_coeff_zero_cancellation [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, verschiebung_frobenius_mul_identity]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, frobenius_iterate_coeff_zero_witt_vector_irreducible_factorization_3, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

private theorem hensel_lemma_witt_vectors [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (witt_vector_unit_coeff_zero_cancellation hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

private theorem witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem charP_of_ring_map {A : Type} [CommRing A] [Nontrivial A] (f : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section auxiliary_vanishing_and_main_results
variable {C : Type} [CommRing C] (g : Polynomial C)

private def adjoin_root_map_to_fraction_ring : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem adjoin_root_map_to_fraction_ring_of (a : C) :
    adjoin_root_map_to_fraction_ring g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem adjoin_root_map_to_fraction_ring_injective (hg : g.Monic) : Function.Injective (adjoin_root_map_to_fraction_ring g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : adjoin_root_map_to_fraction_ring g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [adjoin_root_map_to_fraction_ring, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem adjoin_root_separable_is_reduced {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm

end auxiliary_vanishing_and_main_results

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))

private abbrev witt_poly_ring_level (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

private def constant_map : γ → witt_poly_ring_level p s η := fun g => C ((c g).coeff 0)

private def fin_to_mv_poly (p s : ℕ) [Fact p.Prime] : Fin s → witt_poly_ring_level p s η :=
  fun i => X (Sum.inl i, 0)

private def specialized_m_poly : witt_poly_ring_level p s η :=
  mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map η (s := s) c) (fin_to_mv_poly η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev away_localization_witt_vector_hensel_and_norm_balls : Type := Localization.Away (specialized_m_poly η 𝓜 c)

private def minimal_polynomial_lift : Polynomial (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c) :=
  𝓜.W.map ((algebraMap (witt_poly_ring_level p s η) (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c)).comp
    (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map η c) (fin_to_mv_poly η p s)))

private abbrev adjoin_root_type_witt_vector_hensel_and_norm_balls : Type := AdjoinRoot (minimal_polynomial_lift η 𝓜 c)

private def mv_poly_to_adjoin_root : witt_poly_ring_level p s η →+* adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c :=
  (AdjoinRoot.of (minimal_polynomial_lift η 𝓜 c)).comp (algebraMap (witt_poly_ring_level p s η) (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c))

private def witt_vector_map_of_c : γ → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c) :=
  fun g => WittVector.map ((mv_poly_to_adjoin_root η 𝓜 c).comp C) (c g)

private def witt_vector_of_X : Fin s → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c) :=
  fun i => WittVector.mk p fun j => mv_poly_to_adjoin_root η 𝓜 c (X (Sum.inl i, j))

private theorem eval_mapped_witness_formula_witt_vector_norm_frobenius {S : Type} [CommRing S] (μ : away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c →+* S) (x : S) :
    (minimal_polynomial_lift η 𝓜 c).eval₂ μ x =
      polynomial_eval_via_hom ((μ.comp (algebraMap (witt_poly_ring_level p s η) (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c))) ∘ constant_map η c)
        ((μ.comp (algebraMap (witt_poly_ring_level p s η) (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c))) ∘ fin_to_mv_poly η p s) x 𝓜.W := by
  unfold minimal_polynomial_lift polynomial_eval_via_hom
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, aeval_comp_rename_x]

private theorem w_poly_eval_zero :
    polynomial_eval_via_hom (mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η c) (mv_poly_to_adjoin_root η 𝓜 c ∘ fin_to_mv_poly η p s)
      (AdjoinRoot.root (minimal_polynomial_lift η 𝓜 c)) 𝓜.W = 0 := by
  have := eval_mapped_witness_formula_witt_vector_norm_frobenius η 𝓜 c (AdjoinRoot.of (minimal_polynomial_lift η 𝓜 c))
    (AdjoinRoot.root (minimal_polynomial_lift η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem image_of_special_elem_is_unit : IsUnit (mv_poly_to_adjoin_root η 𝓜 c (specialized_m_poly η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (specialized_m_poly η 𝓜 c)).map (AdjoinRoot.of _)

private theorem denominator_is_unit :
    IsUnit (mv_poly_to_adjoin_root η 𝓜 c (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map η (s := s) c) (fin_to_mv_poly η p s) 𝓜.dl)) := by
  have h : IsUnit (mv_poly_to_adjoin_root η 𝓜 c (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map η (s := s) c) (fin_to_mv_poly η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := image_of_special_elem_is_unit η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem variable_is_unit (j : η) : IsUnit (mv_poly_to_adjoin_root η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (mv_poly_to_adjoin_root η 𝓜 c (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map η (s := s) c) (fin_to_mv_poly η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := image_of_special_elem_is_unit η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem constants_avoid_ideal {I : Ideal (MvPolynomial γ ℤ)} (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) :
    ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η (s := s) c) :=
  avoid_ideal_preserved_under_map ((mv_poly_to_adjoin_root η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem derivative_is_unit {I : Ideal (MvPolynomial γ ℤ)} (hM : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) :
    IsUnit (polynomial_eval_via_hom (mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η c) (mv_poly_to_adjoin_root η 𝓜 c ∘ fin_to_mv_poly η p s)
      (AdjoinRoot.root (minimal_polynomial_lift η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η c) (mv_poly_to_adjoin_root η 𝓜 c ∘ fin_to_mv_poly η p s)
          𝓜.dl) := by
    rw [← map_rename_eq_rename_map]; exact denominator_is_unit η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * polynomial_eval_via_hom (mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η c)
    (mv_poly_to_adjoin_root η 𝓜 c ∘ fin_to_mv_poly η p s) (AdjoinRoot.root _) (𝓜.el f)) (constants_avoid_ideal η 𝓜 c hc) hd
    (w_poly_eval_zero η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem minimal_poly_separable {I : Ideal (MvPolynomial γ ℤ)} (hM : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) : (minimal_polynomial_lift η 𝓜 c).Separable := by
  have h := derivative_is_unit η 𝓜 c hM hc
  have e : polynomial_eval_via_hom (mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η c) (mv_poly_to_adjoin_root η 𝓜 c ∘ fin_to_mv_poly η p s)
      (AdjoinRoot.root (minimal_polynomial_lift η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (minimal_polynomial_lift η 𝓜 c)) := by
    have hd : Polynomial.derivative (minimal_polynomial_lift η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (witt_poly_ring_level p s η) (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c)).comp
          (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map η c) (fin_to_mv_poly η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, aeval_comp_rename_x]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (minimal_polynomial_lift η 𝓜 c))
  have h1 : AdjoinRoot.mk (minimal_polynomial_lift η 𝓜 c) (Polynomial.derivative (minimal_polynomial_lift η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem constantCoeff_witt_map_c :
    WittVector.constantCoeff ∘ witt_vector_map_of_c η 𝓜 c = mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η c := by
  funext g; simp [witt_vector_map_of_c, constant_map, WittVector.map_coeff]

private theorem constantCoeff_witt_map_X :
    WittVector.constantCoeff ∘ witt_vector_of_X η 𝓜 c = mv_poly_to_adjoin_root η 𝓜 c ∘ fin_to_mv_poly η p s := by
  funext i; simp [witt_vector_of_X, fin_to_mv_poly]

private theorem exists_witt_solution {I : Ideal (MvPolynomial γ ℤ)} (hM : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) [Nontrivial (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c)] :
    ∃ (Θ : WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c)) (v : Φ → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (minimal_polynomial_lift η 𝓜 c) ∧
      hensel_lifting_filtration.is_solution_def 𝓜 (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c) Θ v := by
  have : CharP (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c) p := charP_of_ring_map ((mv_poly_to_adjoin_root η 𝓜 c).comp C)
  have bounded_integral_power_and_root : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c)),
      (polynomial_eval_via_hom (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c) θ a).coeff 0 =
        polynomial_eval_via_hom (mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η c) (mv_poly_to_adjoin_root η 𝓜 c ∘ fin_to_mv_poly η p s) (θ.coeff
            0) a := by
    intro a θ
    have := map_aeval_eq_aeval WittVector.constantCoeff (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c) θ a
    rw [constantCoeff_witt_map_c, constantCoeff_witt_map_X] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c) f).coeff 0 =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (mv_poly_to_adjoin_root η 𝓜 c ∘ constant_map η c) (mv_poly_to_adjoin_root η 𝓜 c ∘ fin_to_mv_poly η p s) f := by
    intro f
    have := map_rename_eq_rename_map WittVector.constantCoeff (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c) f
    rw [constantCoeff_witt_map_c, constantCoeff_witt_map_X] at this
    exact this
  obtain ⟨Θ, hΘ, h_cast_nonneg_4⟩ := hensel_lifting_filtration.hensel_lemma_witt_main_result p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c) 1
    (𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (minimal_polynomial_lift η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := bounded_integral_power_and_root 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (minimal_polynomial_lift η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, w_poly_eval_zero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := bounded_integral_power_and_root (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (minimal_polynomial_lift η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (derivative_is_unit η 𝓜 c hM hc))
  have hdl : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c) 𝓜.dl) := by
    apply witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3
    rw [hat, ← map_rename_eq_rename_map]
    exact denominator_is_unit η 𝓜 c
  refine ⟨Θ,
      fun f => ↑hdl.unit⁻¹ * polynomial_eval_via_hom (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c) Θ (𝓜.el f),
    (h_cast_nonneg_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem existence_of_unit_family [Nontrivial (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c)] :
    ∃ u : η → (WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c)).coeff k = mv_poly_to_adjoin_root η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c) p := charP_of_ring_map ((mv_poly_to_adjoin_root η 𝓜 c).comp C)
  refine ⟨fun j => (witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3
    (x := WittVector.mk p fun k => mv_poly_to_adjoin_root η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact variable_is_unit η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem eval_map_commutes_with_ring_hom_number_field_approximation_and_witt_vectors {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S'] {dep : ι → ℕ}
    (f : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* S) (φ : S →+* S') (hf : algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S' = φ.comp f) (z : witt_vector_family p ι S)
    (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem map_commutes_with_sum_elim_units {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : witt_vector_family p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section good_hypothesis
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))

private theorem exists_field_embedding_nonzero {I : Ideal (MvPolynomial γ ℤ)} (hM : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) {z : adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c →+* F),
      Function.Injective (ψ.comp (mv_poly_to_adjoin_root η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : specialized_m_poly η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (specialized_m_poly η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have eval_sum_result : (1 : adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (minimal_polynomial_lift η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (minimal_polynomial_lift η 𝓜 c)), Subsingleton.elim (1 : away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c) 0]
    rw [← mul_one z, eval_sum_result, mul_zero]
  have : IsDomain (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := adjoin_root_map_to_fraction_ring_injective (minimal_polynomial_lift η 𝓜 c) (𝓜.monic.1.map _)
  have h_main_bound_2 := adjoin_root_separable_is_reduced
    (h := (minimal_polynomial_lift η 𝓜 c).map (algebraMap _ (FractionRing (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c))))
    (minimal_poly_separable η 𝓜 c hM hc).map
  have hz' : adjoin_root_map_to_fraction_ring (minimal_polynomial_lift η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, h_eventually_eq⟩ : ∃ Q : Ideal (AdjoinRoot ((minimal_polynomial_lift η 𝓜 c).map
      (algebraMap _ (FractionRing (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c))))), Q.IsPrime ∧
        adjoin_root_map_to_fraction_ring (minimal_polynomial_lift η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : adjoin_root_map_to_fraction_ring (minimal_polynomial_lift η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (h_main_bound_2.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((minimal_polynomial_lift η 𝓜 c).map (algebraMap _ (FractionRing (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (adjoin_root_map_to_fraction_ring (minimal_polynomial_lift η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (adjoin_root_map_to_fraction_ring (minimal_polynomial_lift η 𝓜 c))).comp (mv_poly_to_adjoin_root η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c) (FractionRing (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c))
          (algebraMap (witt_poly_ring_level p s η) (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c) a)) := fun a => by
      simp only [mv_poly_to_adjoin_root, RingHom.comp_apply]
      exact congrArg κ (adjoin_root_map_to_fraction_ring_of _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (specialized_m_poly η 𝓜 c)) (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c) (FractionRing (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply h_eventually_eq
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem eval_vanishes_under_embedding {n : ℕ} (P : number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] T Θ (v : witt_vector_family p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), jacobi_tree_truncation 𝓜 p c T Θ v →
      Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T) →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {witt_solution_exists : WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c)} {index_pair_four_zero_successor : Φ → WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c)}
    (hU : hensel_lifting_filtration.is_solution_def 𝓜 (witt_vector_map_of_c η 𝓜 c) (witt_vector_of_X η 𝓜 c) witt_solution_exists index_pair_four_zero_successor)
    (scaled_composite_construction : η → (WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (mv_poly_to_adjoin_root η 𝓜 c))) :
    ψ (eval₂ ((mv_poly_to_adjoin_root η 𝓜 c).comp C) (fun w => (Sum.elim index_pair_four_zero_successor (Sum.elim
      (fun j => (scaled_composite_construction j : WittVector p _)) fun j => ((scaled_composite_construction j)⁻¹ : (WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F := (ψ.comp ((mv_poly_to_adjoin_root η 𝓜 c).comp C)).toAlgebra
  let emb : tree_node_tree_pullback_submodule (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have h_next_component : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ Q' : number_field_height_closure.witt_polynomial_ring (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Fin s),
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (witt_vector_of_X η 𝓜 c i)) Q' =
        ψ (mv_poly_to_adjoin_root η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [eval_map_commutes_with_ring_hom_number_field_approximation_and_witt_vectors ((mv_poly_to_adjoin_root η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((mv_poly_to_adjoin_root η 𝓜 c).comp C) (fun w => (witt_vector_of_X η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((mv_poly_to_adjoin_root η 𝓜 c).comp C) ((mv_poly_to_adjoin_root η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((mv_poly_to_adjoin_root η 𝓜 c).comp C) (mv_poly_to_adjoin_root η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = mv_poly_to_adjoin_root η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = mv_poly_to_adjoin_root η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (witt_vector_of_X η 𝓜 c i))) := by
    intro a b h
    rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2] at h
    exact rename_injective emb h_next_component (hψ h)
  have existence_special_eigenvector := witt_system_preserved_under_map 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ witt_vector_map_of_c η 𝓜 c =
      fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F) (c g) := by
    funext g; ext j; simp [witt_vector_map_of_c, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at existence_special_eigenvector
  have h0 := hgen F (fun i => WittVector.map ψ (witt_vector_of_X η 𝓜 c i)) (WittVector.map ψ witt_solution_exists)
    (fun f => WittVector.map ψ (index_pair_four_zero_successor f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (scaled_composite_construction j)) existence_special_eigenvector hinj
  rw [← map_commutes_with_sum_elim_units, eval_map_commutes_with_ring_hom_number_field_approximation_and_witt_vectors ((mv_poly_to_adjoin_root η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end good_hypothesis

theorem main_result_witt_vector_approximation_2_2 : vanishing_transfer_across_rings := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u existence_special_eigenvector
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_ring_map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
  have h_witt_cond : hensel_lifting_filtration.is_solution_def 𝓜 cS T Θ v := existence_special_eigenvector
  let β₀ : witt_poly_ring_level p s η →+* S := eval₂Hom (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) fun nat_log_eval =>
    (Sum.elim T (fun j => (u j : WittVector p S)) nat_log_eval.1).coeff nat_log_eval.2
  have h_integral_point : β₀ ∘ constant_map η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, constant_map, cS, WittVector.map_coeff]
  have h_beta_bound_2 : β₀ ∘ fin_to_mv_poly η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, fin_to_mv_poly]
  have h_le_min : IsUnit (β₀ (specialized_m_poly η 𝓜 c)) := by
    change IsUnit (β₀ (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (constant_map η (s := s) c) (fin_to_mv_poly η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, map_rename_eq_rename_map, h_integral_point, h_beta_bound_2, ← map_rename_eq_rename_map, map_prod]
    refine (h_witt_cond.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c →+* S := IsLocalization.Away.lift (specialized_m_poly η 𝓜 c) h_le_min
  have hμ : μ.comp (algebraMap (witt_poly_ring_level p s η) (away_localization_witt_vector_hensel_and_norm_balls η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ h_le_min
  have bounded_integral_power_and_root : (minimal_polynomial_lift η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [eval_mapped_witness_formula_witt_vector_norm_frobenius, hμ, h_integral_point, h_beta_bound_2]
    have := map_aeval_eq_aeval WittVector.constantCoeff cS T Θ 𝓜.W
    rw [h_witt_cond.2.1, map_zero] at this
    exact this.symm
  let φ : adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) bounded_integral_power_and_root
  have hφ : ∀ a, φ (mv_poly_to_adjoin_root η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, mv_poly_to_adjoin_root, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨witt_solution_exists, index_pair_four_zero_successor, h_cast_nonneg_4, hU⟩ := exists_witt_solution η 𝓜 c hM hc
  obtain ⟨scaled_composite_construction, h_u_exists_2⟩ := existence_of_unit_family η 𝓜 c
  have hP : WittVector.map φ ∘ witt_vector_map_of_c η 𝓜 c = cS := by
    funext g; ext j; simp [witt_vector_map_of_c, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ witt_vector_of_X η 𝓜 c = T := by
    funext i; ext j; simp [witt_vector_of_X, WittVector.map_coeff, hφ, β₀]
  have hS' := witt_system_preserved_under_map 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ witt_solution_exists = Θ := by
    refine hensel_lemma_witt_vectors (𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact h_witt_cond.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, h_cast_nonneg_4, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have imag_lower_bound : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I cS := avoid_ideal_preserved_under_map (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v imag_lower_bound h_witt_cond.1 h_witt_cond.2.1 h_witt_cond.2.2).1).map
        WittVector.constantCoeff
  have boolean_component_weight : (fun f => WittVector.map φ (index_pair_four_zero_successor f)) = v := by
    funext f
    apply h_witt_cond.1.mul_left_cancel
    rw [h_witt_cond.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (scaled_composite_construction j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, h_u_exists_2, hφ, β₀]
  have hf : algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S = φ.comp ((mv_poly_to_adjoin_root η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : witt_vector_family p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim index_pair_four_zero_successor (Sum.elim (fun j => (scaled_composite_construction j : WittVector p _))
        fun j => ((scaled_composite_construction j)⁻¹ : (WittVector p (adjoin_root_type_witt_vector_hensel_and_norm_balls η 𝓜 c))ˣ)) l) := by
    rw [map_commutes_with_sum_elim_units, boolean_component_weight]
    simp only [hu]
  rw [e, eval_map_commutes_with_ring_hom_number_field_approximation_and_witt_vectors ((mv_poly_to_adjoin_root η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, psi_lt_bound⟩ := exists_field_embedding_nonzero η 𝓜 c hM hc hz
  exact psi_lt_bound (eval_vanishes_under_embedding η 𝓜 c P hgen hU scaled_composite_construction ψ hψ)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
