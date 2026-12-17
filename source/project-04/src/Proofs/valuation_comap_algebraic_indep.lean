module
public import Proofs.geometric_height_statements

@[expose] public section

noncomputable section

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.valuation_rank_comap_statement

open IsLocalRing Polynomial bounded_height_framework.V.extended_scheme_height_properties

section short_element_data

variable {F : Type} [Field F] [CharZero F]

theorem residue_field_char_zero_valuation_subring_comap_and_algebraic_independence (A : ValuationSubring F) (hA : ∀ a : ℚ, algebraMap ℚ F a ∈ A) :
    CharZero (ResidueField A) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr h
  have hmem : (n : F)⁻¹ ∈ A := by simpa using hA (n : ℚ)⁻¹
  have hu : IsUnit (n : A) :=
    IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simpa using mul_inv_cancel₀ hn'))
  rw [← map_natCast (residue A)] at hn
  exact (residue_ne_zero_iff_isUnit _).mpr hu hn

theorem algebraic_independence_iff_unit_valuation (A : ValuationSubring F) (hA : ∀ a : ℚ, algebraMap ℚ F a ∈ A)
    [CharZero (ResidueField A)] {ι : Type} (z : ι → A) :
    (∀ P : MvPolynomial ι ℚ, P ≠ 0 → A.valuation (MvPolynomial.aeval (fun i => (z i : F)) P) = 1) ↔
      AlgebraicIndependent ℚ fun i => residue A (z i) := by
  let q : ℚ →+* A := (algebraMap ℚ F).codRestrict A hA
  have hF : ∀ P : MvPolynomial ι ℚ,
      MvPolynomial.aeval (fun i => (z i : F)) P = algebraMap A F (MvPolynomial.eval₂ q z P) := by
    intro P
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def,
      RingHom.ext_rat ((algebraMap A F).comp q) (algebraMap ℚ F)]
    rfl
  have hk : ∀ P : MvPolynomial ι ℚ,
      MvPolynomial.aeval (fun i => residue A (z i)) P = residue A (MvPolynomial.eval₂ q z P) := by
    intro P
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def,
      RingHom.ext_rat ((residue A).comp q) (algebraMap ℚ (ResidueField A))]
    rfl
  have he : ∀ a : A, A.valuation (algebraMap A F a) = 1 ↔ residue A a ≠ 0 := fun a => by
    rw [residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
    rfl
  rw [algebraicIndependent_iff]
  refine forall_congr' fun P => ?_
  rw [hF, hk, he]
  exact ⟨fun h h0 => by_contra fun hP => h hP h0, fun h hP h0 => hP (h h0)⟩

end short_element_data

section Comap

variable {K M : Type} [Field K] [Field M] [Algebra K M]

def inclusion (O : ValuationSubring M) : O.comap (algebraMap K M) →+* O :=
  ((algebraMap K M).comp (algebraMap (O.comap (algebraMap K M)) K)).codRestrict O fun x =>
    ValuationSubring.mem_comap.mp x.2

instance (O : ValuationSubring M) : IsLocalHom (inclusion (K := K) O) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hxy : algebraMap K M x * y = 1 := congrArg Subtype.val hy
  have hx0 : (x : K) ≠ 0 := by
    rintro h
    rw [h, map_zero, zero_mul] at hxy
    exact zero_ne_one hxy
  have hinv : (x : K)⁻¹ ∈ O.comap (algebraMap K M) := by
    rw [ValuationSubring.mem_comap, map_inv₀, inv_eq_of_mul_eq_one_right hxy]
    exact y.2
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))

theorem comap_proper_if_extension_algebraic (O : ValuationSubring M) (hKM : Algebra.IsAlgebraic K M) (hO : O ≠ ⊤) :
    O.comap (algebraMap K M) ≠ ⊤ := by
  intro htop
  have hK : ∀ x : K, algebraMap K M x ∈ O := fun x =>
    ValuationSubring.mem_comap.mp (htop ▸ ValuationSubring.mem_top x)
  refine hO (top_unique fun y _ => ?_)
  obtain ⟨p, pm_intertwining_2, hpy⟩ := (hKM.isAlgebraic y).isIntegral
  let g : K →+* O := (algebraMap K M).codRestrict O hK
  have hg : (algebraMap O M).comp g = algebraMap K M := RingHom.ext fun _ => rfl
  have hint : IsIntegral O y := ⟨p.map g, pm_intertwining_2.map g, by rw [eval₂_map, hg]; exact hpy⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact hz ▸ z.2

theorem residue_element_is_algebraic_over_comap (O : ValuationSubring M) (hKM : Algebra.IsAlgebraic K M)
    (y : ResidueField O) : ∃ p : (ResidueField (O.comap (algebraMap K M)))[X], p ≠ 0 ∧
      p.eval₂ (ResidueField.map (inclusion (K := K) O)) y = 0 := by
  set O' := O.comap (algebraMap K M)
  obtain ⟨y, rfl⟩ := residue_surjective y
  obtain ⟨p, hp0, hpy⟩ := hKM.isAlgebraic (y : M)
  obtain ⟨j, hj, hmax⟩ := p.support.exists_max_image (fun i => O'.valuation (p.coeff i))
    (nonempty_support_iff.mpr hp0)
  have hc : p.coeff j ≠ 0 := mem_support_iff.mp hj
  set p₁ := C (p.coeff j)⁻¹ * p with hp₁
  have hmem : ∀ i, p₁.coeff i ∈ O' := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff, hp₁, coeff_C_mul]
    by_cases hi : i ∈ p.support
    · calc O'.valuation ((p.coeff j)⁻¹ * p.coeff i)
            = O'.valuation (p.coeff j)⁻¹ * O'.valuation (p.coeff i) := map_mul _ _ _
          _ ≤ O'.valuation (p.coeff j)⁻¹ * O'.valuation (p.coeff j) := by
            gcongr
            exact hmax i hi
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    · rw [notMem_support_iff.mp hi, mul_zero, map_zero]
      exact zero_le
  obtain ⟨p₂, hp₂⟩ := (mem_lifts (f := algebraMap O' K) p₁).mp
    ((lifts_iff_coeff_lifts (f := algebraMap O' K) p₁).mpr fun i => Set.mem_range.mpr ⟨⟨_, hmem i⟩, rfl⟩)
  have hj₂ : p₂.coeff j = 1 := by
    apply Subtype.ext
    have h := congrArg (fun r => r.coeff j) hp₂
    simp only [coeff_map, hp₁, coeff_C_mul, inv_mul_cancel₀ hc] at h
    exact h
  refine ⟨p₂.map (residue O'), fun h => ?_, ?_⟩
  · have h' := congrArg (fun r => r.coeff j) h
    simp only [coeff_map, hj₂, map_one, coeff_zero] at h'
    exact one_ne_zero h'
  · have house_zero_eq_zero_house_function_and_theta_polynomials : p₂.eval₂ (inclusion O) y = 0 := by
      apply Subtype.ext
      have h1 := hom_eval₂ p₂ (inclusion (K := K) O) (algebraMap O M) y
      have h2 : (algebraMap O M).comp (inclusion (K := K) O) =
          (algebraMap K M).comp (algebraMap O' K) := RingHom.ext fun _ => rfl
      rw [h2, ← eval₂_map, hp₂, hp₁, eval₂_mul, eval₂_C] at h1
      have h3 : p.eval₂ (algebraMap K M) (algebraMap O M y) = 0 := by
        rw [← aeval_def]; exact hpy
      rw [h3, mul_zero] at h1
      exact h1
    rw [eval₂_map, ResidueField.map_comp_residue, ← hom_eval₂, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]

end Comap

theorem lift_algebraic_independence_to_base {E L : Type} [Field E] [Field L] [CharZero E]
    [CharZero L] [Algebra E L] [Algebra.IsAlgebraic E L] {m : ℕ} (w : Fin m → L)
    (hw : AlgebraicIndependent ℚ w) : ∃ z : Fin m → E, AlgebraicIndependent ℚ z := by
  have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have pred_trace : Algebra.trdeg ℚ E = Algebra.trdeg ℚ L := by
    rw [← trdeg_add_eq ℚ E (A := L), trdeg_eq_zero (R := E) (A := L), add_zero]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ E
  have hle : Cardinal.mk (Fin m) ≤ Cardinal.mk s := by
    rw [hs.cardinalMk_eq_trdeg, pred_trace]
    exact hw.cardinalMk_le_trdeg
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.mp hle
  exact ⟨fun i => (e i : E), hs.1.comp e e.injective⟩

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.valuation_rank_comap_statement

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements

open IsLocalRing bounded_height_framework.V.extended_scheme_height_properties valuation_rank_comap_statement

theorem valuation_rank_comap_trivial : valuation_rank_comap_statement := by
  intro K M _ _ _ _ _ n O hKM ⟨hQ, hO, w, h_w_bound, hw⟩
  set O' := O.comap (algebraMap K M)
  have hQ' : ∀ a : ℚ, algebraMap ℚ K a ∈ O' := fun a => by
    rw [ValuationSubring.mem_comap, ← RingHom.comp_apply,
      RingHom.ext_rat ((algebraMap K M).comp (algebraMap ℚ K)) (algebraMap ℚ M)]
    exact hQ a
  have := residue_field_char_zero_valuation_subring_comap_and_algebraic_independence O hQ
  have := residue_field_char_zero_valuation_subring_comap_and_algebraic_independence O' hQ'
  let : Algebra (ResidueField O') (ResidueField O) :=
    (ResidueField.map (inclusion (K := K) O)).toAlgebra
  have : Algebra.IsAlgebraic (ResidueField O') (ResidueField O) :=
    ⟨fun y => by
      obtain ⟨p, hp, h⟩ := residue_element_is_algebraic_over_comap O hKM y
      exact ⟨p, hp, by rw [Polynomial.aeval_def]; exact h⟩⟩
  have hind := (algebraic_independence_iff_unit_valuation O hQ fun i => ⟨w i, h_w_bound i⟩).mp hw
  obtain ⟨z, hz⟩ := lift_algebraic_independence_to_base (E := ResidueField O') _ hind
  choose z' hz' using fun i => residue_surjective (z i)
  refine ⟨hQ', comap_proper_if_extension_algebraic O hKM hO, fun i => ((z' i : O') : K), fun i => Subtype.property (z' i), ?_⟩
  refine (algebraic_independence_iff_unit_valuation O' hQ' z').mpr ?_
  convert hz using 1
  exact funext hz'

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
