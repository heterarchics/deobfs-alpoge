module
public import Proofs.valuation_lifting_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField bounded_height_framework.V valuation_height_bounds_4.heights_valuations_kahler

namespace sextic_embedding_and_finite_extension

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

theorem adjoin_t_y_is_top (hM : entropy_axioms_full G t y) : adjoin (↥k⟮t⟯) {y} = ⊤ := by
  have h := adjoin_simple_adjoin_simple k t y
  rw [hM.adjoin_eq] at h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : IntermediateField k K) := IntermediateField.mem_top
  rw [← h] at hx
  exact hx

theorem finite_dimensional_extension_adjoin_eval_coefficients (hM : entropy_axioms_full G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem minpoly_degree_eq_G_degree (hM : entropy_axioms_full G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := finite_dimensional_extension_adjoin_eval_coefficients hM
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ y), adjoin_t_y_is_top hM,
    IntermediateField.finrank_top', hM.natDegree_eq]

def tospan_relation_weighted_sum_generators (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) : k[X] →+* k⟮t⟯ :=
  (aeval (AdjoinSimple.gen k t)).toRingHom

theorem algebraMap_comp_eval_eq_aeval : (algebraMap k⟮t⟯ K).comp (tospan_relation_weighted_sum_generators k t) = (aeval t).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [tospan_relation_weighted_sum_generators]
  · simp [tospan_relation_weighted_sum_generators]

theorem low_degree_vanishing (hM : entropy_axioms_full G t y) {r : k[X][X]} (hr : r.natDegree < G.natDegree)
    (h : r.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : r = 0 := by
  by_contra kernel_nonzero
  have hinj : Function.Injective (tospan_relation_weighted_sum_generators k t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply (transcendental_iff.mp hM.transcendental) p
    have := congrArg (algebraMap k⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, algebraMap_comp_eval_eq_aeval] at this
    exact this
  have hq : r.map (tospan_relation_weighted_sum_generators k t) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hy : aeval y (r.map (tospan_relation_weighted_sum_generators k t)) = 0 := by
    rw [aeval_def, eval₂_map, algebraMap_comp_eval_eq_aeval]
    exact h
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hy)
  rw [minpoly_degree_eq_G_degree hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem exists_Q_P_representation (hM : entropy_axioms_full G t y) (g : K) : ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
    aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  have := finite_dimensional_extension_adjoin_eval_coefficients hM
  let S : Subalgebra k⟮t⟯ K :=
    { carrier := {g | ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
        aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y}
      mul_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, P₁ * P₂, ?_⟩
        rw [eval₂_mul, ← h₁, ← h₂, map_mul]
        ring
      one_mem' := ⟨1, one_ne_zero, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, C Q₂ * P₁ + C Q₁ * P₂, ?_⟩
        rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← h₁, ← h₂, map_mul]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
      zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
      algebraMap_mem' := by
        intro c
        obtain ⟨r, s, hc⟩ := (mem_adjoin_simple_iff k (c : K)).mp c.2
        show ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
          aeval t Q * (c : K) = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y
        by_cases hs : aeval t s = 0
        · exact ⟨1, one_ne_zero, 0, by simp [hc, hs]⟩
        · refine ⟨s, fun h => hs (by simp [h]), C r, ?_⟩
          rw [hc, eval₂_C]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          field_simp }
  have hy : y ∈ S := ⟨1, one_ne_zero, X, by simp⟩
  have htop : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ y).isAlgebraic,
      adjoin_t_y_is_top hM, top_toSubalgebra]
  have hg : g ∈ Algebra.adjoin k⟮t⟯ {y} := htop ▸ Algebra.mem_top
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy) hg

end Field

section Pseudo
variable {R : Type} [CommRing R]

theorem poly_division_degree_bound (G : R[X]) (hG : 0 < G.natDegree) (n : ℕ) : ∀ p : R[X], p.natDegree ≤ n →
    ∃ (e : ℕ) (q : R[X]), (C G.leadingCoeff ^ e * p - q * G).natDegree < G.natDegree := by
  induction n with
  | zero => exact fun p hp => ⟨0, 0, by simpa using hp.trans_lt hG⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : p.natDegree < G.natDegree
    · exact ⟨0, 0, by simpa using hlt⟩
    rw [not_lt] at hlt
    set d := p.natDegree with hd
    set p' := C G.leadingCoeff * p - C p.leadingCoeff * (G * X ^ (d - G.natDegree)) with hp'
    have hle : p'.natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_pow_le (R := R) (d - G.natDegree)
      omega
    have hcoeff : p'.coeff d = 0 := by
      rw [hp', coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
      split_ifs with h
      · rw [show d - (d - G.natDegree) = G.natDegree by omega, coeff_natDegree]
        exact sub_eq_zero.mpr (mul_comm _ _)
      · omega
    obtain ⟨e, q, h⟩ := ih p' ((natDegree_le_pred hle hcoeff).trans (by omega))
    refine ⟨e + 1, q + C G.leadingCoeff ^ e * C p.leadingCoeff * X ^ (d - G.natDegree), ?_⟩
    convert h using 2
    rw [hp']
    ring

end Pseudo

section Coeffs
variable {k F : Type} [Field k] [Field F]

def coeffs_of_bivariate_poly [DecidableEq k] (p : k[X][X]) : Finset k := p.support.biUnion fun i => (p.coeff i).coeffs

theorem taylor_coeff_in_submodule {A : Subring k} {p : k[X]} (h : ∀ c ∈ p.coeffs, c ∈ A) (j : ℕ) : p.coeff j ∈ A := by
  by_cases hj : p.coeff j = 0
  · rw [hj]
    exact A.zero_mem
  · exact h _ (coeff_mem_coeffs hj)

theorem bivariate_coeff_in_subring [DecidableEq k] {A : Subring k} {p : k[X][X]} (h : ∀ c ∈ coeffs_of_bivariate_poly p, c ∈ A) (i j : ℕ) :
    (p.coeff i).coeff j ∈ A := by
  by_cases hi : p.coeff i = 0
  · rw [hi, coeff_zero]
    exact A.zero_mem
  · exact taylor_coeff_in_submodule (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, mem_support_iff.mpr hi, hc⟩)) j

theorem intermediate_field_surj_onto (A : Subring k) (p : k[X]) (h : ∀ j, p.coeff j ∈ A) : ∃ q : A[X], q.map A.subtype = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem bivariate_poly_lift_to_subring (A : Subring k) (p : k[X][X]) (h : ∀ i j, (p.coeff i).coeff j ∈ A) :
    ∃ q : A[X][X], q.map (mapRingHom A.subtype) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => intermediate_field_surj_onto A _ (h n))

theorem finite_support_sum_equals_poly {R : Type} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (q : R[X]) (hs : ∀ i ∉ s, f i = 0)
    (hq : ∀ i, q.coeff i = f i) : ∑ i ∈ s, monomial i (f i) = q := by
  ext n
  rw [finsetSum_coeff, hq]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hs n h).symm

theorem val_coe_eq_phi (z : valuation_data_diophantine_approximation_framework_2 k F) (a : z.A) : z.val (a : k) = z.φ a := by
  simp [valuation_data_diophantine_approximation_framework_2.val]

theorem spec_map_poly_compat (z : valuation_data_diophantine_approximation_framework_2 k F) (p : z.A[X]) : lift_polynomial_heights_valuations_kahler z (p.map z.A.subtype) = p.map z.φ := by
  unfold lift_polynomial_heights_valuations_kahler
  simp only [coeff_map, Subring.coe_subtype, val_coe_eq_phi]
  apply finite_support_sum_equals_poly
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, Subring.coe_subtype, ZeroMemClass.coe_eq_zero] at hi
    rw [hi, map_zero]
  · intro i
    rw [coeff_map]

theorem spec_map_bivariate_poly_compat (z : valuation_data_diophantine_approximation_framework_2 k F) (p : z.A[X][X]) :
    spec z (p.map (mapRingHom z.A.subtype)) = p.map (mapRingHom z.φ) := by
  unfold spec
  simp only [coeff_map, coe_mapRingHom, spec_map_poly_compat]
  apply finite_support_sum_equals_poly
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, coe_mapRingHom,
      Polynomial.map_eq_zero_iff (Subring.subtype_injective _)] at hi
    rw [hi, Polynomial.map_zero]
  · intro i
    rw [coeff_map, coe_mapRingHom]

theorem evalEval_map_eq_eval2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : S) (p : R[X][X]) :
    (p.map (mapRingHom f)).evalEval x y = p.eval₂ (eval₂RingHom f x) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n a => simp [evalEval, eval_map]

end Coeffs

section Kernel
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] {G : k[X][X]} {t y : K}

theorem specialization_transfer_root (hM : entropy_axioms_full G t y) {A : Type} [CommRing A] {ι : A →+* k} (hι : Function.Injective ι)
    (φ : A →+* F) {G₁ : A[X][X]} (hG₁ : G₁.map (mapRingHom ι) = G) {t' y' : F}
    (h_aeval_ne_zero : G₁.eval₂ (eval₂RingHom φ t') y' = 0) (hℓ : G₁.leadingCoeff.eval₂ φ t' ≠ 0) (p : A[X][X])
    (hp : p.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0) :
    p.eval₂ (eval₂RingHom φ t') y' = 0 := by
  have hinj : Function.Injective (mapRingHom ι) := map_injective ι hι
  have total_coeff_degree : G₁.natDegree = G.natDegree := by rw [← hG₁, natDegree_map_eq_of_injective hinj]
  have h_min_spec : G₁.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0 := by
    rw [← eval₂_map, hG₁]
    exact hM.root
  obtain ⟨e, q, hr⟩ := poly_division_degree_bound G₁ (total_coeff_degree ▸ hM.natDegree_pos) p.natDegree p le_rfl
  set r := C G₁.leadingCoeff ^ e * p - q * G₁ with h_def_3
  have hr0 : r.map (mapRingHom ι) = 0 := by
    apply low_degree_vanishing hM
    · rw [natDegree_map_eq_of_injective hinj, ← total_coeff_degree]
      exact hr
    · rw [eval₂_map, h_def_3, eval₂_sub, eval₂_mul, eval₂_mul, hp, h_min_spec, mul_zero, mul_zero, sub_zero]
  rw [Polynomial.map_eq_zero_iff hinj, h_def_3, sub_eq_zero] at hr0
  have h := congrArg (eval₂ (eval₂RingHom φ t') y') hr0
  rw [eval₂_mul, eval₂_mul, h_aeval_ne_zero, mul_zero, eval₂_pow, eval₂_C, coe_eval₂RingHom] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hℓ)

end Kernel

section Loc
variable {D K F : Type} [CommRing D] [Field K] [Field F] (eval_univariate_at_point : D →+* K) (eval_at_point_integrated_degree_energy : D →+* F) (b : D)

def localization_away_lift_to_K (hb : eval_univariate_at_point b ≠ 0) : Localization.Away b →+* K :=
  IsLocalization.lift (M := Submonoid.powers b) (g := eval_univariate_at_point) fun s => by
    obtain ⟨n, hn⟩ := s.2
    rw [← hn, map_pow]
    exact (pow_ne_zero n hb).isUnit

variable {eval_univariate_at_point eval_at_point_integrated_degree_energy b}

theorem localization_away_lift_algebra_map (hb : eval_univariate_at_point b ≠ 0) (p : D) : localization_away_lift_to_K eval_univariate_at_point b hb (algebraMap D _ p) = eval_univariate_at_point p :=
  IsLocalization.lift_eq _ _

theorem localization_away_zero_transfer (hK : eval_univariate_at_point b ≠ 0) (hF : eval_at_point_integrated_degree_energy b ≠ 0) (existence_of_differentiable_determinant_function : ∀ p, eval_univariate_at_point p = 0 → eval_at_point_integrated_degree_energy p = 0)
    (x : Localization.Away b) (hx : localization_away_lift_to_K eval_univariate_at_point b hK x = 0) : localization_away_lift_to_K eval_at_point_integrated_degree_energy b hF x = 0 := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers b) x
  have h1 := congrArg (localization_away_lift_to_K eval_univariate_at_point b hK) hs
  have h2 := congrArg (localization_away_lift_to_K eval_at_point_integrated_degree_energy b hF) hs
  rw [map_mul, localization_away_lift_algebra_map, localization_away_lift_algebra_map] at h1 h2
  rw [hx, zero_mul] at h1
  rw [existence_of_differentiable_determinant_function p h1.symm] at h2
  obtain ⟨n, hn⟩ := s.2
  rw [← hn, map_pow] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hF)

def spec_from_localization_maps (hK : eval_univariate_at_point b ≠ 0) (hF : eval_at_point_integrated_degree_energy b ≠ 0) (existence_of_differentiable_determinant_function : ∀ p, eval_univariate_at_point p = 0 → eval_at_point_integrated_degree_energy p = 0) : valuation_data_diophantine_approximation_framework_2 K F where
  A := (localization_away_lift_to_K eval_univariate_at_point b hK).range
  φ := (Ideal.Quotient.lift _ (localization_away_lift_to_K eval_at_point_integrated_degree_energy b hF) fun x hx => localization_away_zero_transfer hK hF existence_of_differentiable_determinant_function x hx).comp
    (RingHom.quotientKerEquivRange (localization_away_lift_to_K eval_univariate_at_point b hK)).symm.toRingHom

variable (hK : eval_univariate_at_point b ≠ 0) (hF : eval_at_point_integrated_degree_energy b ≠ 0) (existence_of_differentiable_determinant_function : ∀ p, eval_univariate_at_point p = 0 → eval_at_point_integrated_degree_energy p = 0)

theorem valuation_of_map_eq_target (p : D) : (spec_from_localization_maps hK hF existence_of_differentiable_determinant_function).val (eval_univariate_at_point p) = eval_at_point_integrated_degree_energy p := by
  have hx := localization_away_lift_algebra_map hK p
  have hmem : eval_univariate_at_point p ∈ (spec_from_localization_maps hK hF existence_of_differentiable_determinant_function).A := ⟨_, hx⟩
  have hsymm : (RingHom.quotientKerEquivRange (localization_away_lift_to_K eval_univariate_at_point b hK)).symm ⟨eval_univariate_at_point p, hmem⟩ =
      Ideal.Quotient.mk _ (algebraMap D _ p) := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  rw [valuation_data_diophantine_approximation_framework_2.val]
  split_ifs
  change Ideal.Quotient.lift _ (localization_away_lift_to_K eval_at_point_integrated_degree_energy b hF) (fun x hx => localization_away_zero_transfer hK hF existence_of_differentiable_determinant_function x hx)
    ((RingHom.quotientKerEquivRange (localization_away_lift_to_K eval_univariate_at_point b hK)).symm ⟨eval_univariate_at_point p, hmem⟩) = eval_at_point_integrated_degree_energy p
  rw [hsymm, Ideal.Quotient.lift_mk]
  exact localization_away_lift_algebra_map hF p

theorem map_mem_adic_set (p : D) : eval_univariate_at_point p ∈ (spec_from_localization_maps hK hF existence_of_differentiable_determinant_function).A :=
  ⟨algebraMap D _ p, IsLocalization.lift_eq _ _⟩

theorem quotient_mem_adic_set {g : K} {p : D} (h : eval_univariate_at_point p = eval_univariate_at_point b * g) : g ∈ (spec_from_localization_maps hK hF existence_of_differentiable_determinant_function).A :=
  ⟨IsLocalization.mk' _ p (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b),
    (IsLocalization.lift_mk'_spec _ _ _ _).mpr h⟩

end Loc

end sextic_embedding_and_finite_extension

open sextic_embedding_and_finite_extension in
theorem specialization_extension_property_valuation_transcendence_main_3 : sextic_embedding_and_finite_extension := by
  intro k K _ _ _ _ G t y hM Γ h_integral_valuation_lift
  classical
  choose Q hQ P hP using exists_Q_P_representation hM
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    exact absurd hM.natDegree_pos (by simp)
  set ℓ := G.leadingCoeff with h_lift_sum
  have hℓ : ℓ ≠ 0 := leadingCoeff_ne_zero.mpr h_min_spec
  set H := ℓ * ∏ g ∈ Γ, Q g with h_height_def
  have hH : H ≠ 0 := mul_ne_zero hℓ (Finset.prod_ne_zero_iff.mpr fun g _ => hQ g)
  set W := (∏ g ∈ Γ, Q g) * C H.leadingCoeff⁻¹ with h_span
  set B := ℓ * W with b_def
  have b_le_approximation : B.Monic := by
    have : B = H * C H.leadingCoeff⁻¹ := by rw [b_def, h_span, h_height_def]; ring
    rw [this]
    exact monic_mul_leadingCoeff_inv hH
  set N : K → k[X][X] := fun g => C (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) * P g with card_def_x
  have hN : ∀ g ∈ Γ, (N g).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = aeval t B * g := by
    intro g hg
    have hB' : B = Q g * (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) := by
      rw [b_def, h_span, ← Finset.mul_prod_erase Γ Q hg]
      ring
    rw [card_def_x, eval₂_mul, eval₂_C, ← hP g, hB']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  set Γ₀ : Finset k := insert 0 (h_integral_valuation_lift ∪ coeffs_of_bivariate_poly G ∪ B.coeffs ∪ W.coeffs ∪ Γ.biUnion fun g => coeffs_of_bivariate_poly (N g)) with h_gamma_2
  refine ⟨Γ₀, B, fun c hc => by simp [h_gamma_2, hc], b_le_approximation, fun i => ?_, ?_⟩
  · by_cases hi : B.coeff i = 0
    · simp [h_gamma_2, hi]
    · simp [h_gamma_2, coeff_mem_coeffs hi]
  intro F _ z₀ hz₀ t' y' h_aeval_ne_zero hBt
  have hmem : ∀ c ∈ Γ₀, c ∈ z₀.A := hz₀.1
  obtain ⟨G₁, hG₁⟩ := bivariate_poly_lift_to_subring z₀.A G (bivariate_coeff_in_subring fun c hc => hmem c (by simp [h_gamma_2, hc]))
  obtain ⟨W₁, hW₁⟩ := intermediate_field_surj_onto z₀.A W (taylor_coeff_in_submodule fun c hc => hmem c (by simp [h_gamma_2, hc]))
  have hN₁ : ∀ g ∈ Γ, ∃ N₁ : z₀.A[X][X], N₁.map (mapRingHom z₀.A.subtype) = N g := fun g hg =>
    bivariate_poly_lift_to_subring z₀.A _ (bivariate_coeff_in_subring fun c hc => hmem c (by
      simp only [h_gamma_2, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨g, hg, hc⟩)))
  set eval_univariate_at_point : z₀.A[X][X] →+* K :=
    eval₂RingHom ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom z₀.A.subtype)) y with h_ratfunc_eval
  set eval_at_point_integrated_degree_energy : z₀.A[X][X] →+* F := eval₂RingHom (eval₂RingHom z₀.φ t') y' with eval_eq_3
  have h_eval_map : ∀ p : z₀.A[X][X], eval_univariate_at_point p = (p.map (mapRingHom z₀.A.subtype)).eval₂ (aeval t).toRingHom y :=
    fun p => (eval₂_map _ _ _).symm
  set b₁ := G₁.leadingCoeff * W₁ with hb₁
  have h_b1_2 : b₁.map z₀.A.subtype = B := by
    rw [hb₁, Polynomial.map_mul, hW₁, b_def, h_lift_sum, ← hG₁, leadingCoeff_map_of_injective
      (map_injective _ (Subring.subtype_injective _)), coe_mapRingHom]
  have hK : eval_univariate_at_point (C b₁) ≠ 0 := by
    rw [h_ratfunc_eval, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, h_b1_2]
    intro h
    exact b_le_approximation.ne_zero ((transcendental_iff.mp hM.transcendental) B h)
  have hF : eval_at_point_integrated_degree_energy (C b₁) ≠ 0 := by
    rw [eval_eq_3, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, ← eval_map, ← spec_map_poly_compat, h_b1_2]
    exact hBt
  have existence_of_differentiable_determinant_function : ∀ p, eval_univariate_at_point p = 0 → eval_at_point_integrated_degree_energy p = 0 := fun p hp =>
    specialization_transfer_root hM (Subring.subtype_injective _) z₀.φ hG₁
      (by rw [← evalEval_map_eq_eval2, ← spec_map_bivariate_poly_compat, hG₁]; exact h_aeval_ne_zero)
      (fun h => hF (by rw [eval_eq_3, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, hb₁, eval₂_mul, h, zero_mul]))
      p hp
  have hconst : ∀ c (hc : c ∈ z₀.A), eval_univariate_at_point (C (C ⟨c, hc⟩)) = algebraMap k K c ∧ eval_at_point_integrated_degree_energy (C (C ⟨c, hc⟩)) = z₀.val c := by
    intro c hc
    refine ⟨by simp [h_ratfunc_eval], ?_⟩
    rw [eval_eq_3, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, ← val_coe_eq_phi]
  have over_field : Over (spec_from_localization_maps hK hF existence_of_differentiable_determinant_function) z₀ := fun c hc => by
    rw [← (hconst c hc).1, ← (hconst c hc).2]
    exact ⟨map_mem_adic_set hK hF existence_of_differentiable_determinant_function _, valuation_of_map_eq_target hK hF existence_of_differentiable_determinant_function _⟩
  refine ⟨spec_from_localization_maps hK hF existence_of_differentiable_determinant_function, ⟨fun g hg => ?_, fun q => ?_⟩, over_field, ?_, ?_⟩
  · obtain ⟨N₁, h_bound_26⟩ := hN₁ g hg
    apply quotient_mem_adic_set hK hF existence_of_differentiable_determinant_function (p := N₁)
    rw [h_eval_map, h_bound_26, hN g hg, h_ratfunc_eval, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, h_b1_2]
    rfl
  · rw [← map_ratCast (algebraMap k K)]
    exact (over_field _ (hz₀.2 q)).1
  · have h := valuation_of_map_eq_target hK hF existence_of_differentiable_determinant_function (C X)
    rwa [show eval_univariate_at_point (C X) = t by simp [h_ratfunc_eval], show eval_at_point_integrated_degree_energy (C X) = t' by simp [eval_eq_3]] at h
  · have h := valuation_of_map_eq_target hK hF existence_of_differentiable_determinant_function X
    rwa [show eval_univariate_at_point X = y by simp [h_ratfunc_eval], show eval_at_point_integrated_degree_energy X = y' by simp [eval_eq_3]] at h

end bounded_height_framework.valuation_transcendence_main
