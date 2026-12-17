import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace adjoin_root_quadratic_lift
open IsDedekindDomain

section gowers_sphere_energy_bounds
variable {O : Type} [CommRing O] (G₀ : O[X])

def quadratic_poly_def : O[X][X] := X ^ 2 - C G₀

variable {M : Type} [CommRing M] (i : O →+* M) (t z : M)

def lift (h : z ^ 2 = eval₂ i t G₀) : AdjoinRoot (quadratic_poly_def G₀) →+* M :=
  AdjoinRoot.lift (eval₂RingHom i t) z (by simp [quadratic_poly_def, h])

lemma lift_on_mk (h : z ^ 2 = eval₂ i t G₀) (P Q : O[X]) :
    lift G₀ i t z h (AdjoinRoot.mk _ (C P + C Q * X)) = eval₂ i t P + eval₂ i t Q * z := by
  simp [lift]

lemma lift_on_of (h : z ^ 2 = eval₂ i t G₀) (P : O[X]) :
    lift G₀ i t z h (AdjoinRoot.of _ P) = eval₂ i t P := by
  simp [lift]

lemma lift_on_root (h : z ^ 2 = eval₂ i t G₀) : lift G₀ i t z h (AdjoinRoot.root _) = z := by
  simp [lift]

lemma quadratic_poly_monic_quadratic_adjoin_valuation : (quadratic_poly_def G₀).Monic := monic_X_pow_sub_C _ two_ne_zero

variable [Nontrivial O]

lemma quadratic_poly_nat_degree_quadratic_adjoin_valuation : (quadratic_poly_def G₀).natDegree = 2 := natDegree_X_pow_sub_C

lemma adjoin_root_element_decomposition (r : AdjoinRoot (quadratic_poly_def G₀)) :
    ∃ P Q : O[X], r = AdjoinRoot.mk _ (C P + C Q * X) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  refine ⟨(p %ₘ quadratic_poly_def G₀).coeff 0, (p %ₘ quadratic_poly_def G₀).coeff 1, ?_⟩
  have kernel_nonzero : quadratic_poly_def G₀ ≠ 1 := by
    intro h; have := quadratic_poly_nat_degree_quadratic_adjoin_valuation G₀; rw [h] at this; simp at this
  have total_coeff_degree : (p %ₘ quadratic_poly_def G₀).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p (quadratic_poly_monic_quadratic_adjoin_valuation G₀) kernel_nonzero
    rw [quadratic_poly_nat_degree_quadratic_adjoin_valuation] at this; omega
  have h2 := eq_X_add_C_of_natDegree_le_one total_coeff_degree
  rw [add_comm, ← h2, AdjoinRoot.mk_eq_mk]
  refine ⟨p /ₘ quadratic_poly_def G₀, ?_⟩
  have := modByMonic_add_div p (quadratic_poly_def G₀)
  linear_combination (-1 : O[X][X]) * this

end gowers_sphere_energy_bounds

section Loc
variable {R K L : Type} [CommRing R] [Field K] [Field L] (φ : R →+* K) (ψ : R →+* L)

def sub_2 : Subring K where
  carrier := {f | ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], ?_⟩
    simp only [map_add, map_mul]; linear_combination (φ b') * h + (φ b) * h'
  mul_mem' := by
    rintro f f' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by simp [hb, hb'], ?_⟩
    simp only [map_mul]; linear_combination (f' * φ b') * h + φ a * h'
  neg_mem' := by
    rintro f ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by simp only [map_neg]; linear_combination -h⟩

variable {φ ψ} (complex_sign_to_zmod2 : ∀ f : K, f ∈ sub_2 φ ψ ∨ f⁻¹ ∈ sub_2 φ ψ)

def valuation_subring_def_quadratic_adjoin_valuation : ValuationSubring K := { sub_2 φ ψ with mem_or_inv_mem' := complex_sign_to_zmod2 }

lemma mem_valuation_subring_iff_quadratic_adjoin_valuation {f : K} : f ∈ valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2 ↔ ∃ a b, ψ b ≠ 0 ∧ f * φ b = φ a := Iff.rfl

def valuation_subring_to_fraction_field (f : valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2) : L :=
  ψ ((mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).1 f.2).choose / ψ ((mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).1 f.2).choose_spec.choose

variable (hφ : Function.Injective φ)
include hφ

lemma fraction_representation_well_defined_quadratic_adjoin_valuation {f : K} {a b a' b' : R} (hb : ψ b ≠ 0) (h : f * φ b = φ a) (hb' : ψ b' ≠ 0)
    (h' : f * φ b' = φ a') : ψ a / ψ b = ψ a' / ψ b' := by
  have : a * b' = a' * b := hφ (by simp only [map_mul, ← h, ← h']; ring)
  rw [div_eq_div_iff hb hb', ← map_mul, this, map_mul]

lemma valuation_subring_to_fraction_field_eq_div (f : valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2) {a b : R} (hb : ψ b ≠ 0) (h : f.1 * φ b = φ a) :
    valuation_subring_to_fraction_field complex_sign_to_zmod2 f = ψ a / ψ b := by
  have hs := ((mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).1 f.2).choose_spec.choose_spec
  exact fraction_representation_well_defined_quadratic_adjoin_valuation hφ hs.1 hs.2 hb h

def valuation_subring_ring_hom_quadratic_adjoin_valuation : valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2 →+* L where
  toFun := valuation_subring_to_fraction_field complex_sign_to_zmod2
  map_one' := by rw [valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ 1 (a := 1) (b := 1) (by simp) (by simp)]; simp
  map_zero' := by rw [valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ 0 (a := 0) (b := 1) (by simp) (by simp)]; simp
  map_mul' f f' := by
    obtain ⟨a, b, hb, h⟩ := (mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).1 f'.2
    rw [valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ f hb h, valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ f' hb' h',
      valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ (f * f') (a := a * a') (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, MulMemClass.coe_mul]
            linear_combination (f'.1 * φ b') * h + φ a * h')]
    rw [map_mul, map_mul, mul_div_mul_comm]
  map_add' f f' := by
    obtain ⟨a, b, hb, h⟩ := (mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).1 f.2
    obtain ⟨a', b', hb', h'⟩ := (mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).1 f'.2
    rw [valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ f hb h, valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ f' hb' h',
      valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ (f + f') (a := a * b' + a' * b) (b := b * b') (by simp [hb, hb'])
        (by simp only [map_mul, map_add, AddMemClass.coe_add]
            linear_combination (φ b') * h + (φ b) * h')]
    rw [div_add_div _ _ hb hb']; simp only [map_add, map_mul]; ring

lemma ring_hom_maps_phi_to_psi (a : R) (hm : φ a ∈ valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2) : valuation_subring_ring_hom_quadratic_adjoin_valuation complex_sign_to_zmod2 hφ ⟨φ a, hm⟩ = ψ a := by
  change valuation_subring_to_fraction_field complex_sign_to_zmod2 _ = _
  rw [valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ _ (a := a) (b := 1) (by simp) (by simp)]; simp

lemma range_closed_under_inverse_quadratic_adjoin_valuation (ℓ : L) (hℓ : ℓ ∈ (valuation_subring_ring_hom_quadratic_adjoin_valuation complex_sign_to_zmod2 hφ).range) : ℓ⁻¹ ∈ (valuation_subring_ring_hom_quadratic_adjoin_valuation complex_sign_to_zmod2 hφ).range := by
  obtain ⟨f, rfl⟩ := hℓ
  obtain ⟨a, b, hb, h⟩ := (mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).1 f.2
  change (valuation_subring_to_fraction_field complex_sign_to_zmod2 f)⁻¹ ∈ _
  rw [valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ f hb h]
  by_cases ha : ψ a = 0
  · rw [ha, zero_div, inv_zero]; exact zero_mem _
  have hφa : φ a ≠ 0 := fun h0 => ha (by rw [hφ (h0.trans (map_zero φ).symm), map_zero])
  have hm : φ b / φ a ∈ valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2 := (mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).2 ⟨b, a, ha, div_mul_cancel₀ _ hφa⟩
  refine ⟨⟨_, hm⟩, ?_⟩
  change valuation_subring_to_fraction_field complex_sign_to_zmod2 _ = _
  rw [valuation_subring_to_fraction_field_eq_div complex_sign_to_zmod2 hφ _ ha (div_mul_cancel₀ _ hφa), inv_div]

end Loc

section valuation_subring_data_reduced_basis_valuation
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

abbrev ring : ValuationSubring F := w.maximalIdeal.valuationSubringAtPrime F

lemma mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation (a : F) : a ∈ ring w ↔ w a ≤ 1 := by
  have : w a ≤ 1 ↔ w.maximalIdeal.valuation F a ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)
  rw [this, ring, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact Valuation.mem_valuationSubring_iff _ _

abbrev residue_field_abbrev : Type := IsLocalRing.ResidueField (ring w)

instance : Finite (residue_field_abbrev w) := by
  have : Finite (𝓞 F ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  exact Finite.of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal w.maximalIdeal.asIdeal (ring w)).toEquiv

abbrev residue_map_abbrev : ring w →+* residue_field_abbrev w := IsLocalRing.residue _

lemma residue_map_zero_iff_val_lt_one (a : ring w) : residue_map_abbrev w a = 0 ↔ w a.1 < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  have h1 := (ring w).mem_nonunits_iff_exists_mem_maximalIdeal (a := a.1)
  rw [(ring w).mem_nonunits_iff_or, mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation] at h1
  by_cases h0 : a.1 = 0
  · have : a = 0 := Subtype.ext h0
    simp [this]
  have hpos : 0 < w a.1 := FinitePlace.pos_iff.2 h0
  rw [map_inv₀, not_le, one_lt_inv₀ hpos] at h1
  constructor
  · intro h
    rcases h1.2 ⟨a.2, h⟩ with h2 | h2
    · exact absurd h2 h0
    · exact h2
  · intro h
    obtain ⟨_, hm⟩ := h1.1 (Or.inr h)
    exact hm

lemma polynomial_content_factorization_quadratic_adjoin_valuation (p q : F[X]) (h : p ≠ 0 ∨ q ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ P Q : (ring w)[X],
    p = C c * P.map (ring w).subtype ∧ q = C c * Q.map (ring w).subtype ∧
      (P.map (residue_map_abbrev w) ≠ 0 ∨ Q.map (residue_map_abbrev w) ≠ 0) := by
  classical
  have kernel_nonzero : (p.coeffs ∪ q.coeffs).Nonempty := by
    rcases h with h | h
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_left
    · exact (coeffs_nonempty_iff.2 h).mono Finset.subset_union_right
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (fun d => w d) kernel_nonzero
  have hc0 : c ≠ 0 := by
    rcases Finset.mem_union.1 hc with hc | hc <;>
    · obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc; exact mem_support_iff.1 hn
  have hwc : 0 < w c := FinitePlace.pos_iff.2 hc0
  have hbound : ∀ r : F[X], (∀ n, r.coeff n ≠ 0 → r.coeff n ∈ p.coeffs ∪ q.coeffs) →
      ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring := by
    intro r hr d hd
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hd
    rw [coeff_C_mul]
    have : r.coeff n ≠ 0 := by intro h0; apply mem_support_iff.1 hn; rw [coeff_C_mul, h0, mul_zero]
    change _ ∈ ring w
    rw [mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation, map_mul, map_inv₀, inv_mul_le_iff₀ hwc, mul_one]
    exact hmax _ (hr n this)
  have hp := hbound p (fun n hn => Finset.mem_union_left _ (coeff_mem_coeffs hn))
  have hq := hbound q (fun n hn => Finset.mem_union_right _ (coeff_mem_coeffs hn))
  have back : ∀ r : F[X], r = C c * (C c⁻¹ * r) := fun r => by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have one : ∀ (r : F[X]) (hr : ((C c⁻¹ * r).coeffs : Set F) ⊆ (ring w).toSubring) (n : ℕ),
      c = r.coeff n → ((C c⁻¹ * r).toSubring _ hr).map (residue_map_abbrev w) ≠ 0 := by
    intro r hr n hn h0
    have h1 : ((C c⁻¹ * r).toSubring _ hr).coeff n = 1 :=
      Subtype.ext (by rw [coeff_toSubring, coeff_C_mul, ← hn, inv_mul_cancel₀ hc0]; rfl)
    have := congrArg (fun P => P.coeff n) h0
    simp only [coeff_map, coeff_zero] at this
    rw [h1, map_one] at this
    exact one_ne_zero this
  refine ⟨c, hc0, (C c⁻¹ * p).toSubring _ hp, (C c⁻¹ * q).toSubring _ hq, ?_, ?_, ?_⟩
  · exact (back p).trans (congrArg _ (map_toSubring _ _ hp).symm)
  · exact (back q).trans (congrArg _ (map_toSubring _ _ hq).symm)
  · rcases Finset.mem_union.1 hc with hc' | hc'
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inl (one p hp n hn)
    · obtain ⟨n, -, hn⟩ := mem_coeffs_iff.1 hc'
      exact Or.inr (one q hq n hn)

end valuation_subring_data_reduced_basis_valuation

lemma eval2_int_map_compat {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : B) (G : ℤ[X]) :
    eval₂ f t (G.map (Int.castRingHom A)) = eval₂ (Int.castRingHom B) t G := by
  rw [eval₂_map]; congr 1; exact RingHom.ext_int _ _

theorem h_vanishes_on_U : master_implies_mordell_heights_and_laurent_derivatives_4 := by
  intro b F K _ _ _ _ G N x y w hG hN hH
  have representable_exists_witness := b.transcendental_pair
  have alg_closed_filtration_parametrization := b.normal
  have hNF : (N : F) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hN; exact zero_ne_one hN
  obtain ⟨h_17, h_separable_10, nat_degree_bound_5⟩ := hG F hNF
  have h_kappa_3 : (N : residue_field_abbrev w) ≠ 0 := by
    rw [← map_intCast (residue_map_abbrev w), Ne, residue_map_zero_iff_val_lt_one, not_lt]
    have : ((N : ring w) : F) = N := by push_cast; rfl
    rw [this, hN]
  obtain ⟨identity_decompose, term_ijjlgi, third_component_5⟩ := hG (residue_field_abbrev w) h_kappa_3
  obtain ⟨L, _, _, weighted_assignment_eval, yb, h_second_component_24⟩ := representable_exists_witness (residue_field_abbrev w) (G.map (Int.castRingHom _))
  have alg_closed_param := alg_closed_filtration_parametrization F K _ x y h_17 h_separable_10 nat_degree_bound_5 hH
  have filtration_param_result := alg_closed_filtration_parametrization (residue_field_abbrev w) L _ weighted_assignment_eval yb identity_decompose term_ijjlgi third_component_5 h_second_component_24
  let h_lift_3 : (ring w)[X] := G.map (Int.castRingHom _)
  let i : ring w →+* K := (algebraMap F K).comp (ring w).subtype
  let j : ring w →+* L := (algebraMap (residue_field_abbrev w) L).comp (residue_map_abbrev w)
  have hy : y ^ 2 = eval₂ i x h_lift_3 := by rw [hH.2.1, aeval_def, eval2_int_map_compat, eval2_int_map_compat]
  have hyb : yb ^ 2 = eval₂ j weighted_assignment_eval h_lift_3 := by rw [h_second_component_24.2.1, aeval_def, eval2_int_map_compat, eval2_int_map_compat]
  obtain ⟨φ, h_phi_6⟩ : ∃ φ, φ = lift h_lift_3 i x y hy := ⟨_, rfl⟩
  obtain ⟨ψ, h_diff_on_ball_3⟩ : ∃ ψ, ψ = lift h_lift_3 j weighted_assignment_eval yb hyb := ⟨_, rfl⟩
  have h_quotient_aeval_eq : ∀ P Q : (ring w)[X], φ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval x (P.map (ring w).subtype) + aeval x (Q.map (ring w).subtype) * y := by
    intro P Q; rw [h_phi_6, lift_on_mk, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have h_quotient_lift_eq : ∀ P Q : (ring w)[X], ψ (AdjoinRoot.mk _ (C P + C Q * X)) =
      aeval weighted_assignment_eval (P.map (residue_map_abbrev w)) + aeval weighted_assignment_eval (Q.map (residue_map_abbrev w)) * yb := by
    intro P Q; rw [h_diff_on_ball_3, lift_on_mk, aeval_def, aeval_def, eval₂_map, eval₂_map]
  have hφc : ∀ o : ring w, φ (AdjoinRoot.of _ (C o)) = algebraMap F K o := by
    intro o; rw [h_phi_6, lift_on_of, eval₂_C]; rfl
  have h_compact_support_2 : ∀ o : ring w, ψ (AdjoinRoot.of _ (C o)) = algebraMap (residue_field_abbrev w) L (residue_map_abbrev w o) := by
    intro o; rw [h_diff_on_ball_3, lift_on_of, eval₂_C]; rfl
  have h_phi_coeff_eq : φ (AdjoinRoot.of _ X) = x := by rw [h_phi_6, lift_on_of, eval₂_X]
  have h_embed_prop : ψ (AdjoinRoot.of _ X) = weighted_assignment_eval := by rw [h_diff_on_ball_3, lift_on_of, eval₂_X]
  have h_phi_4 : φ (AdjoinRoot.root _) = y := by rw [h_phi_6, lift_on_root]
  have psi_root_eq_yb : ψ (AdjoinRoot.root _) = yb := by rw [h_diff_on_ball_3, lift_on_root]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨P, Q, rfl⟩ := adjoin_root_element_decomposition h_lift_3 r
    rw [h_quotient_aeval_eq] at hr
    obtain ⟨hP, hQ⟩ := alg_closed_param.2.1 _ _ hr
    rw [Polynomial.map_eq_zero_iff Subtype.val_injective] at hP hQ
    simp [hP, hQ]
  have h_not_eventually_zero : ∀ P Q : (ring w)[X], P.map (residue_map_abbrev w) ≠ 0 ∨ Q.map (residue_map_abbrev w) ≠ 0 →
      ψ (AdjoinRoot.mk _ (C P + C Q * X)) ≠ 0 := by
    intro P Q h h0
    rw [h_quotient_lift_eq] at h0
    obtain ⟨h1, h2⟩ := filtration_param_result.2.1 _ _ h0
    tauto
  have homogeneous_scaling_identity : ∀ (p q : F[X]) (c : F) (P Q : (ring w)[X]), p = C c * P.map (ring w).subtype →
      q = C c * Q.map (ring w).subtype →
        aeval x p + aeval x q * y = algebraMap F K c * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
    intro p q c P Q hp hq
    rw [h_quotient_aeval_eq, hp, hq]; simp only [map_mul, aeval_C]; ring
  have complex_sign_to_zmod2 : ∀ f : K, f ∈ sub_2 φ ψ ∨ f⁻¹ ∈ sub_2 φ ψ := by
    intro f
    by_cases hf : f = 0
    · left; rw [hf]; exact zero_mem _
    obtain ⟨⟨p, q, s, hs, bilinear_form_sub_left⟩, -⟩ := alg_closed_param.2.2 f
    have hxs : aeval x s ≠ 0 := fun h0 => hH.1 ⟨s, hs, h0⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at bilinear_form_sub_left
      simp only [map_zero, zero_mul, add_zero, mul_eq_zero] at bilinear_form_sub_left
      tauto
    obtain ⟨c₁, hc₁, S₁, S₂, hS₁, hS₂, map_r_eq_s⟩ := polynomial_content_factorization_quadratic_adjoin_valuation w s 0 (Or.inl hs)
    obtain ⟨c₂, hc₂, P, Q, hP, hQ, h_t_3⟩ := polynomial_content_factorization_quadratic_adjoin_valuation w p q hpq
    have e1 := homogeneous_scaling_identity s 0 c₁ S₁ S₂ hS₁ hS₂
    have e2 := homogeneous_scaling_identity p q c₂ P Q hP hQ
    simp only [map_zero, zero_mul, add_zero] at e1
    have h_alg_map_ne_zero_4 : algebraMap F K c₁ ≠ 0 := (_root_.map_ne_zero _).2 hc₁
    have key : f * φ (AdjoinRoot.mk _ (C S₁ + C S₂ * X)) =
        algebraMap F K (c₂ / c₁) * φ (AdjoinRoot.mk _ (C P + C Q * X)) := by
      have h3 := bilinear_form_sub_left
      rw [e1, e2] at h3
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff h_alg_map_ne_zero_4]
      linear_combination h3
    by_cases hc : w (c₂ / c₁) ≤ 1
    · left
      refine ⟨AdjoinRoot.of _ (C ⟨_, (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation w _).2 hc⟩) * AdjoinRoot.mk _ (C P + C Q * X),
        AdjoinRoot.mk _ (C S₁ + C S₂ * X), h_not_eventually_zero _ _ map_r_eq_s, ?_⟩
      rw [map_mul, hφc, key]
    · right
      have hc' : w (c₂ / c₁)⁻¹ ≤ 1 := by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hc))
      refine ⟨AdjoinRoot.of _ (C ⟨_, (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation w _).2 hc'⟩) * AdjoinRoot.mk _ (C S₁ + C S₂ * X),
        AdjoinRoot.mk _ (C P + C Q * X), h_not_eventually_zero _ _ h_t_3, ?_⟩
      have h_alg_map_in_e : algebraMap F K (c₂ / c₁) ≠ 0 := (_root_.map_ne_zero _).2 (div_ne_zero hc₂ hc₁)
      rw [map_mul, hφc]
      change _ = algebraMap F K (c₂ / c₁)⁻¹ * _
      rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ h_alg_map_in_e, mul_left_comm, ← key, ← mul_assoc,
        inv_mul_cancel₀ hf, one_mul]
  have hmem : ∀ r, φ r ∈ valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2 := fun r => (mem_valuation_subring_iff_quadratic_adjoin_valuation complex_sign_to_zmod2).2 ⟨r, 1, by simp, by simp⟩
  have hconst : ∀ a : F, algebraMap F K a ∈ valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2 ↔ w a ≤ 1 := by
    intro a
    constructor
    · rintro ⟨c, b, hb, h⟩
      by_contra hlt
      rw [not_le] at hlt
      have ha : a ≠ 0 := by rintro rfl; rw [map_zero] at hlt; linarith
      have hlt' : w a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
      have hres : residue_map_abbrev w ⟨a⁻¹, (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation w _).2 hlt'.le⟩ = 0 := (residue_map_zero_iff_val_lt_one w _).2 hlt'
      have hbc : b = AdjoinRoot.of _ (C ⟨a⁻¹, (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation w _).2 hlt'.le⟩) * c := by
        apply hφ
        rw [map_mul, hφc, ← h]
        change _ = algebraMap F K a⁻¹ * _
        rw [map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).2 ha), one_mul]
      apply hb
      rw [hbc, map_mul, h_compact_support_2, hres, map_zero, zero_mul]
    · intro ha
      have := hmem (AdjoinRoot.of _ (C ⟨a, (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation w _).2 ha⟩))
      rwa [hφc] at this
  let ρ := valuation_subring_ring_hom_quadratic_adjoin_valuation complex_sign_to_zmod2 hφ
  have h_rho_comp_phi : ∀ r, ρ ⟨φ r, hmem r⟩ = ψ r := fun r => ring_hom_maps_phi_to_psi complex_sign_to_zmod2 hφ r (hmem r)
  have hsurj : Function.Surjective ρ := by
    let S : Subalgebra (residue_field_abbrev w) L :=
      { ρ.range.toSubsemiring with
        algebraMap_mem' := by
          intro c
          obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
          exact ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, by rw [h_rho_comp_phi, h_compact_support_2]⟩ }
    let E : IntermediateField (residue_field_abbrev w) L :=
      S.toIntermediateField (fun ℓ hℓ => range_closed_under_inverse_quadratic_adjoin_valuation complex_sign_to_zmod2 hφ ℓ hℓ)
    have hE : adjoin (residue_field_abbrev w) {weighted_assignment_eval, yb} ≤ E := by
      rw [adjoin_le_iff]
      rintro ℓ (rfl | rfl)
      · exact ⟨⟨_, hmem (AdjoinRoot.of _ X)⟩, by rw [h_rho_comp_phi, h_embed_prop]⟩
      · exact ⟨⟨_, hmem (AdjoinRoot.root _)⟩, by rw [h_rho_comp_phi, psi_root_eq_yb]⟩
    rw [h_second_component_24.2.2] at hE
    intro ℓ
    exact hE (IntermediateField.mem_top (x := ℓ))
  have hx : x ∈ valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2 := h_phi_coeff_eq ▸ hmem _
  have h_aeval_zero_26 : ρ ⟨x, hx⟩ = weighted_assignment_eval := by
    have : (⟨x, hx⟩ : valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2) = ⟨φ (AdjoinRoot.of _ X), hmem _⟩ := Subtype.ext h_phi_coeff_eq.symm
    rw [this, h_rho_comp_phi, h_embed_prop]
  have hy' : y ∈ valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2 := h_phi_4 ▸ hmem _
  have h_cont_diff : ρ ⟨y, hy'⟩ = yb := by
    have : (⟨y, hy'⟩ : valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2) = ⟨φ (AdjoinRoot.root _), hmem _⟩ := Subtype.ext h_phi_4.symm
    rw [this, h_rho_comp_phi, psi_root_eq_yb]
  refine ⟨valuation_subring_def_quadratic_adjoin_valuation complex_sign_to_zmod2, residue_field_abbrev w, L, inferInstance, inferInstance, inferInstance, ρ, hx, hy',
    inferInstance, h_kappa_3, ⟨hconst, hsurj, ?_, ?_, ?_⟩, ?_⟩
  · ext ℓ
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hwa : w a ≤ 1 := (hconst a).1 (ha ▸ f.2)
      have : f = ⟨φ (AdjoinRoot.of _ (C ⟨a, (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation w _).2 hwa⟩)), hmem _⟩ :=
        Subtype.ext (ha.symm.trans (hφc ⟨a, (mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation w _).2 hwa⟩).symm :)
      rw [this, h_rho_comp_phi, h_compact_support_2]
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨⟨_, hmem (AdjoinRoot.of _ (C o))⟩, ⟨o.1, (hφc o).symm⟩, ?_⟩
      rw [h_rho_comp_phi, h_compact_support_2]
  · rw [h_aeval_zero_26]
    rintro ⟨c, hc⟩
    exact h_second_component_24.1 (hc ▸ isAlgebraic_algebraMap c)
  · rw [h_aeval_zero_26, filtration_param_result.1, alg_closed_param.1]
  · rw [h_aeval_zero_26, h_cont_diff]
    exact h_second_component_24

end adjoin_root_quadratic_lift

theorem adjoin_root_quadratic_lift : master_implies_mordell_heights_and_laurent_derivatives_4 := by
  exact adjoin_root_quadratic_lift.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
