module
public import Proofs.valuation_specialization_derivations
public import Proofs.valuation_integrality_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations

open IsDedekindDomain NumberField Polynomial bounded_height_framework_2.gaussian_theta_transformations.integrality_valuation_correspondence

private theorem unit_coeff_implies_unit_eval {M : Type} [Field M] (V : ValuationSubring M)
    [Infinite (IsLocalRing.ResidueField V)] {σ : Type} (p : MvPolynomial σ V) {d : σ →₀ ℕ}
    (hd : IsUnit (p.coeff d)) : ∃ x : σ → V, IsUnit (MvPolynomial.eval x p) := by
  classical
  set pb := MvPolynomial.map (IsLocalRing.residue V) p with hpb
  have pb_ne_zero : pb ≠ 0 := by
    intro h0
    have := congrArg (fun q : MvPolynomial σ (IsLocalRing.ResidueField V) => q.coeff d) h0
    simp only [hpb, MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hd this
  obtain ⟨b, hb⟩ : ∃ b, MvPolynomial.eval b pb ≠ 0 := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    exact pb_ne_zero (MvPolynomial.funext fun y => by simpa using cubic_diophantine_bound_for_helper_fn y)
  choose x hx using fun i => IsLocalRing.residue_surjective (R := V) (b i)
  refine ⟨x, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have hres : IsLocalRing.residue V (MvPolynomial.eval x p) = MvPolynomial.eval b pb := by
    change IsLocalRing.residue V (MvPolynomial.eval₂ (RingHom.id _) x p) = _
    rw [MvPolynomial.eval₂_comp_left, hpb, MvPolynomial.eval_map, RingHom.comp_id]
    congr 1
    funext i
    exact hx i
  rw [hres]
  exact hb

private theorem unit_eval_in_valuation_subring {L M : Type} [Field L] [NumberField L] [Field M] [Algebra L M]
    (w : HeightOneSpectrum (𝓞 L)) (V : ValuationSubring M)
    [Infinite (IsLocalRing.ResidueField V)]
    (hV : ∀ c : L, algebraMap L M c ∈ V ↔ w.valuation L c ≤ 1) {σ : Type}
    (h : MvPolynomial σ L) (hle : ∀ d, w.valuation L (h.coeff d) ≤ 1)
    (house_one_le_one_house_function_and_theta_polynomials : ∃ d, w.valuation L (h.coeff d) = 1) :
    ∃ x : σ → M, (∀ i, x i ∈ V) ∧ MvPolynomial.eval x (h.map (algebraMap L M)) ∈ V ∧
      MvPolynomial.eval x (h.map (algebraMap L M)) ≠ 0 ∧
      (MvPolynomial.eval x (h.map (algebraMap L M)))⁻¹ ∈ V := by
  classical
  have hrange :
      h.map (algebraMap L M) ∈ Set.range (MvPolynomial.map (σ := σ) (algebraMap V M)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
    rw [MvPolynomial.coeff_map]
    exact ⟨⟨_, (hV _).2 (hle e)⟩, rfl⟩
  obtain ⟨hV', h_not_in_ideal_2⟩ := hrange
  obtain ⟨d, hd⟩ := house_one_le_one_house_function_and_theta_polynomials
  have hunit : IsUnit (hV'.coeff d) := by
    have hc : ((hV'.coeff d : V) : M) = algebraMap L M (h.coeff d) := by
      rw [← MvPolynomial.coeff_map, ← h_not_in_ideal_2, MvPolynomial.coeff_map]
      rfl
    have h0 : h.coeff d ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hd
      exact zero_ne_one hd
    have hinv : algebraMap L M (h.coeff d)⁻¹ ∈ V := (hV _).2 (by rw [map_inv₀, hd, inv_one])
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    change ((hV'.coeff d : V) : M) * algebraMap L M (h.coeff d)⁻¹ = 1
    rw [hc, ← map_mul, mul_inv_cancel₀ h0, map_one]
  obtain ⟨x, u, hu⟩ := unit_coeff_implies_unit_eval V hV' hunit
  have heval : MvPolynomial.eval (fun i => (x i : M)) (h.map (algebraMap L M)) =
      ((MvPolynomial.eval x hV' : V) : M) := by
    rw [← h_not_in_ideal_2, MvPolynomial.eval_map]
    change _ = algebraMap V M (MvPolynomial.eval₂ (RingHom.id _) x hV')
    rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
    rfl
  have hmul : ((u : V) : M) * (((u⁻¹ : Vˣ) : V) : M) = 1 := by
    change (((u : V) * ((u⁻¹ : Vˣ) : V) : V) : M) = ((1 : V) : M)
    rw [Units.mul_inv]
  refine ⟨fun i => x i, fun i => (x i).2, ?_, ?_, ?_⟩
  · rw [heval]
    exact (MvPolynomial.eval x hV').2
  · rw [heval, ← hu]
    exact left_ne_zero_of_mul_eq_one hmul
  · rw [heval, ← hu, ← eq_inv_of_mul_eq_one_right hmul]
    exact ((u⁻¹ : Vˣ) : V).2

public theorem height_one_spectrum_specialization_existence_valuation_specialization_derivations_3 : height_one_spectrum_specialization_existence_valuation_specialization_derivations_2 := by
  intro L _ _ g m w h P Ω _ _ _ hle house_one_le_one_house_function_and_theta_polynomials _
  classical
  let M : IntermediateField L Ω := algebraicClosure L Ω
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed L
  obtain ⟨V, hV⟩ := height_one_extends_to_valuation_subring (M := M) w
  have := residue_field_infinite_over_alg_closed V
  obtain ⟨x, hxV, h_not_in_ideal_2, height_bound_with_discriminant_height_and_lattice_definitions, h_f_mem⟩ := unit_eval_in_valuation_subring w V hV h hle house_one_le_one_house_function_and_theta_polynomials
  let n_count : Fin m → M[X] := fun k =>
    ((P k).map (MvPolynomial.map (algebraMap L M))).map (MvPolynomial.eval x)
  let T : Finset M := Finset.univ.image x ∪ Finset.univ.biUnion fun k => (n_count k).roots.toFinset
  let S : Finset Ω := T.image (algebraMap M Ω)
  let E : IntermediateField L Ω := IntermediateField.adjoin L (S : Set Ω)
  have h_e_le_m : E ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs
    exact e.2
  have : FiniteDimensional L E := by
    refine IntermediateField.finiteDimensional_adjoin fun s hs => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs
    exact (mem_algebraicClosure_iff.1 e.2).isIntegral
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : FiniteDimensional ℚ E := Module.Finite.trans L E
  have : NumberField E := {}
  let f : E →+* M := (IntermediateField.inclusion h_e_le_m).toRingHom
  have hf : ∀ c : L, f (algebraMap L E c) = algebraMap L M c := fun c =>
    (IntermediateField.inclusion h_e_le_m).commutes c
  have h_algebra_map_in_e : ∀ e ∈ T, algebraMap M Ω e ∈ E := fun e he =>
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ he))
  let u₀ : Fin g → E := fun i =>
    ⟨algebraMap M Ω (x i), h_algebra_map_in_e _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))⟩
  have hfu : ∀ i, f (u₀ i) = x i := fun i => Subtype.ext rfl
  have v_le_bound_expr : f.comp ((MvPolynomial.eval u₀).comp (MvPolynomial.map (algebraMap L E))) =
      (MvPolynomial.eval x).comp (MvPolynomial.map (algebraMap L M)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [hf]
    · simp [hfu]
  have h_integral_bound_3 : ∀ p : MvPolynomial (Fin g) L,
      f (MvPolynomial.eval u₀ (p.map (algebraMap L E))) =
        MvPolynomial.eval x (p.map (algebraMap L M)) :=
    fun p => RingHom.congr_fun v_le_bound_expr p
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  set q : L := algebraMap (𝓞 L) L p with hq
  have zero_character_bounded_denominator : q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hp0
  have integral_valued_implies_bounded_denominator : w.valuation L q < 1 := (w.valuation_lt_one_iff_mem p).2 hp
  have hqV : algebraMap L M q⁻¹ ∉ V := by
    rw [hV]
    exact (valuation_lt_one_iff_inverse_gt_one_integrality_valuation_correspondence _ zero_character_bounded_denominator).1 integral_valued_implies_bounded_denominator
  obtain ⟨epsilon_fn, pow_in_set⟩ := valuation_subring_height_one_correspondence_integrality_valuation_correspondence f V ⟨algebraMap L E q⁻¹, by
    rw [hf]
    exact hqV⟩
  refine ⟨E, inferInstance, epsilon_fn, u₀, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c = 0
    · simp [hc]
    have hc' : algebraMap L E c ≠ 0 := (map_ne_zero_iff _ (algebraMap L E).injective).2 hc
    rw [valuation_lt_one_iff_inverse_gt_one_integrality_valuation_correspondence _ hc', valuation_lt_one_iff_inverse_gt_one_integrality_valuation_correspondence _ hc, ← map_inv₀, pow_in_set,
      hf, hV]
  · intro i
    rw [pow_in_set, hfu]
    exact hxV i
  · have hfe := h_integral_bound_3 h
    have he0 : MvPolynomial.eval u₀ (h.map (algebraMap L E)) ≠ 0 := fun h0 =>
      height_bound_with_discriminant_height_and_lattice_definitions (by rw [← hfe, h0, map_zero])
    refine le_antisymm ((pow_in_set _).2 (hfe ▸ h_not_in_ideal_2)) (not_lt.1 fun hlt => ?_)
    rw [valuation_lt_one_iff_inverse_gt_one_integrality_valuation_correspondence _ he0, pow_in_set, map_inv₀, hfe] at hlt
    exact hlt h_f_mem
  · intro k
    have hQ : (((P k).map (MvPolynomial.map (algebraMap L E))).map (MvPolynomial.eval u₀)).map f =
        n_count k := by
      simp only [n_count, Polynomial.map_map, ← RingHom.comp_assoc, v_le_bound_expr]
    refine Splits.of_splits_map f ?_ ?_
    · rw [hQ]
      exact IsAlgClosed.splits _
    · intro a ha
      rw [hQ] at ha
      have h_20 : a ∈ T := Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Multiset.mem_toFinset.2 ha⟩)
      exact ⟨⟨algebraMap M Ω a, h_algebra_map_in_e a h_20⟩, Subtype.ext rfl⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_specialization_derivations
