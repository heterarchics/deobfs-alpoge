module
public import Proofs.smooth_etale_criterion

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_formally_etale_criteria

open NumberField IsDedekindDomain IsLocalRing

private theorem is_unit_iff_inverse_in_subalgebra {R E : Type} [CommRing R] [Field E] [Algebra R E] (A : Subalgebra R E)
    (a : A) : IsUnit a ↔ (a : E) ≠ 0 ∧ (a : E)⁻¹ ∈ A := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : ((u : A) : E) * (((u⁻¹ : Aˣ) : A) : E) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]
      rfl
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact ((u⁻¹ : Aˣ) : A).2
  · rintro ⟨h0, hinv⟩
    exact ⟨⟨a, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

private theorem valuation_ring_from_total_order {R E : Type} [CommRing R] [Field E] [Algebra R E]
    (A : Subalgebra R E) (h : ∀ z : E, z ∈ A ∨ z⁻¹ ∈ A) : IsFractionRing A E ∧ ValuationRing A := by
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr Subtype.val_injective
  have : IsFractionRing A E := IsFractionRing.of_field A E fun z => by
    rcases h z with hz | hz
    · exact ⟨⟨z, hz⟩, 1, by rw [map_one, div_one]; rfl⟩
    · exact ⟨1, ⟨z⁻¹, hz⟩, by rw [map_one]; show z = 1 / z⁻¹; rw [one_div, inv_inv]⟩
  refine ⟨inferInstance, (ValuationRing.iff_isInteger_or_isInteger A E).mpr fun z => ?_⟩
  rcases h z with hz | hz
  · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
  · exact Or.inr ⟨⟨z⁻¹, hz⟩, rfl⟩

theorem kaehler_differential_span_preserved {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.FormallyUnramified A B]
    {ι : Type} (t : ι → A)
    (h : Submodule.span A (Set.range fun i => KaehlerDifferential.D R A (t i)) = ⊤) :
    Submodule.span B (Set.range fun i => KaehlerDifferential.D R B (algebraMap A B (t i))) = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  have hb : KaehlerDifferential.D R B b ∈ LinearMap.range (KaehlerDifferential.mapBaseChange R A B) := by
    rw [KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.mem_ker.2 (Subsingleton.elim _ _)
  obtain ⟨z, hz⟩ := hb
  rw [← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a ω =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    refine Submodule.smul_mem _ a ?_
    have hω : ω ∈ Submodule.span A (Set.range fun i => KaehlerDifferential.D R A (t i)) :=
      h ▸ Submodule.mem_top
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [KaehlerDifferential.map_D]
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [LinearMap.map_smul]; exact Submodule.smul_of_tower_mem _ r hx
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem main_result_assembly_smooth_formally_etale_criteria (hG : smooth_adjoint_condition) (hU : formally_etale_criterion) (hR : separable_residue_via_smooth_presentation) :
    smooth_formally_etale_criteria := by
  intro L K _ _ _ _ g w O T hind hfin height_one_integral_cond complex_sign_to_zmod2 hsep
  have hconst : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
    intro c
    have h := height_one_integral_cond (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C] at h
    rw [h]
    constructor
    · intro H; simpa using H 0
    · intro H d; rw [MvPolynomial.coeff_C]; split_ifs <;> simp [H]
  have hT : ∀ i, T i ∈ O := by
    intro i
    have h := height_one_integral_cond (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X] at h
    rw [h]; intro d; rw [MvPolynomial.coeff_X']; split_ifs <;> simp
  have hint : ∀ r : 𝓞 L, algebraMap (𝓞 L) K r ∈ O := fun r => by
    rw [IsScalarTower.algebraMap_apply (𝓞 L) L K, hconst]
    exact w.valuation_le_one (K := L) r
  let O' : Subalgebra (𝓞 L) K := { O.toSubring with algebraMap_mem' := hint }
  let F := IntermediateField.adjoin L (Set.range T)
  let S : Subalgebra (𝓞 L) F := O'.comap (F.val.restrictScalars (𝓞 L))
  obtain ⟨h_integrality_7, h_sign_zmod2, formally_smooth_6, h_deformation⟩ := hG L K g w O T hind height_one_integral_cond complex_sign_to_zmod2 S fun _ => Iff.rfl
  let φ : S →+* O' :=
    { toFun := fun s => ⟨((s : F) : K), s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra S O' := φ.toAlgebra
  have : IsScalarTower S F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S O' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 L) S O' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨finrank_eq_card_3, h_val_ring⟩ := valuation_ring_from_total_order S fun z => by
    rcases O.mem_or_inv_mem (z : K) with h | h
    · exact Or.inl h
    · right; show ((z⁻¹ : F) : K) ∈ O; rw [IntermediateField.coe_inv]; exact h
  obtain ⟨valuation_ring_witness, h_val_ring_order⟩ := valuation_ring_from_total_order O' fun z => O.mem_or_inv_mem z
  have := finrank_eq_card_3; have := h_val_ring; have := valuation_ring_witness; have := h_val_ring_order; have := h_integrality_7; have := hfin
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  let ψ : O' →+* O :=
    { toFun := fun a => ⟨a, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let ψ' : O →+* O' :=
    { toFun := fun a => ⟨a, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h_residue_nonzero : ∀ a : O', IsUnit a ↔ O.valuation (a : K) = 1 := fun a =>
    ⟨fun h => (O.valuation_eq_one_iff (ψ a)).1 (h.map ψ),
      fun h => ((O.valuation_eq_one_iff (ψ a)).2 h).map ψ'⟩
  have h_is_local_ring : IsLocalRing O' := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rw [h_residue_nonzero, h_residue_nonzero]
    by_cases h : O.valuation (a : K) = 1
    · exact Or.inl h
    · right
      have hlt : O.valuation (a : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 a.2) h
      show O.valuation (1 - (a : K)) = 1
      exact Valuation.map_one_sub_of_lt _ hlt
  have h_max_ideal_char : ∀ a : O', a ∈ maximalIdeal O' ↔ O.valuation (a : K) < 1 := fun a => by
    rw [mem_maximalIdeal, mem_nonunits_iff, h_residue_nonzero]
    have : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 a.2
    exact ⟨fun h => lt_of_le_of_ne this h, ne_of_lt⟩
  have is_unit_iff_val_eq_one : ∀ s : S, IsUnit s ↔ O.valuation ((s : F) : K) = 1 := fun s => by
    rw [show O.valuation ((s : F) : K) = O.valuation ((φ s : O') : K) from rfl, ← h_residue_nonzero,
      is_unit_iff_inverse_in_subalgebra, is_unit_iff_inverse_in_subalgebra]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨fun h' => h0 (Subtype.ext h'), ?_⟩
      have h2 : (((s : F)⁻¹ : F) : K) ∈ O := h
      rw [IntermediateField.coe_inv] at h2
      exact h2
    · rintro ⟨h0, h⟩
      refine ⟨fun h' => h0 (by show ((s : F) : K) = 0; rw [h']; rfl), ?_⟩
      show (((s : F)⁻¹ : F) : K) ∈ O
      rw [IntermediateField.coe_inv]; exact h
  have h_local_ring : IsLocalRing S := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun s => by
    rw [is_unit_iff_val_eq_one, is_unit_iff_val_eq_one]
    by_cases h : O.valuation ((s : F) : K) = 1
    · exact Or.inl h
    · right
      have hlt : O.valuation ((s : F) : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 s.2) h
      show O.valuation (1 - ((s : F) : K)) = 1
      exact Valuation.map_one_sub_of_lt _ hlt
  have hloc : IsLocalHom (algebraMap S O') := ⟨fun s hs => (is_unit_iff_val_eq_one s).2 ((h_residue_nonzero _).1 hs)⟩
  have hmax : (maximalIdeal S).map (algebraMap S O') = maximalIdeal O' := by
    ext a
    constructor
    · intro ha
      refine (Ideal.map_le_iff_le_comap.2 (fun s hs => ?_) : (maximalIdeal S).map (algebraMap S O') ≤ _) ha
      rw [Ideal.mem_comap, mem_maximalIdeal]
      exact (map_mem_nonunits_iff (algebraMap S O') s).2 hs
    · intro ha
      rw [h_max_ideal_char] at ha
      obtain ⟨c, hc⟩ := complex_sign_to_zmod2 a
      by_cases ha0 : (a : K) = 0
      · have : a = 0 := Subtype.ext ha0
        rw [this]; exact zero_mem _
      have hc0 : algebraMap L K c ≠ 0 := by
        intro h0; rw [h0, map_zero, Valuation.zero_iff] at hc; exact ha0 hc
      have c_choice : algebraMap L K c ∈ O := by
        rw [← O.valuation_le_one_iff, ← hc]; exact ha.le
      let cS : S := ⟨algebraMap L F c, c_choice⟩
      have homogeneous_component_mul_of_homogeneous : cS ∈ maximalIdeal S := by
        rw [mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_val_eq_one]
        show O.valuation (algebraMap L K c) ≠ 1
        rw [← hc]; exact ha.ne
      have hq : (a : K) / algebraMap L K c ∈ O := by
        rw [← O.valuation_le_one_iff, map_div₀, ← hc, div_self ((Valuation.ne_zero_iff _).2 ha0)]
      have : a = algebraMap S O' cS * ⟨_, hq⟩ := Subtype.ext (by
        show (a : K) = algebraMap L K c * ((a : K) / algebraMap L K c)
        field_simp)
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ homogeneous_component_mul_of_homogeneous)
  have aeval_homogeneous_scaling_independence_valuation : ∀ (x : O') (p : Polynomial S),
      ((Polynomial.aeval x p : O') : K) = (p.map (algebraMap S K)).eval (x : K) := fun x p => by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Polynomial.aeval_algebraMap_apply (B := K) x p).symm
  have hres : Algebra.IsSeparable (ResidueField S) (ResidueField O') := by
    refine hR S O' fun x => ?_
    obtain ⟨q, hqc, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩ := hsep x x.2
    have hl : q ∈ Polynomial.lifts (algebraMap S K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨⟨_, (hqc n).2⟩, (hqc n).1⟩, rfl⟩
    obtain ⟨q_sequence, q_in_set⟩ := (Polynomial.mem_lifts q).1 hl
    refine ⟨q_sequence, ?_, ?_⟩
    · rw [h_max_ideal_char, aeval_homogeneous_scaling_independence_valuation, q_in_set]; exact zero_character_bounded_denominator
    · rw [h_residue_nonzero, aeval_homogeneous_scaling_independence_valuation, ← Polynomial.derivative_map, q_in_set]; exact integral_valued_implies_bounded_denominator
  obtain ⟨h_max_condition, hFE⟩ := hU S O' F K hmax hres
  refine ⟨O', rfl, ⟨⟨fun x => O.mem_or_inv_mem x, ?_, ?_⟩, hconst, hT, hind, ?_⟩⟩
  · exact Algebra.EssFiniteType.comp (𝓞 L) S O'
  · exact Algebra.FormallySmooth.comp (𝓞 L) S O'
  · intro f hf
    let t : Fin g → S := fun i => ⟨⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, hT i⟩
    have evaluated_at_t := h_deformation t fun _ => rfl
    have h_span_range_2 : Submodule.span O' (Set.range fun i =>
        KaehlerDifferential.D (𝓞 L) O' (algebraMap S O' (t i))) = ⊤ :=
      kaehler_differential_span_preserved t evaluated_at_t
    have hmem : KaehlerDifferential.D (𝓞 L) O' ⟨f, hf⟩ ∈ Submodule.span O' (Set.range fun i =>
        KaehlerDifferential.D (𝓞 L) O' (algebraMap S O' (t i))) := h_span_range_2 ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun O').1 hmem
    refine ⟨fun i => (a i : K), fun i => (a i).2, ?_⟩
    have := congrArg (KaehlerDifferential.map (𝓞 L) L O' K) ha
    simp only [map_sum, LinearMap.map_smul, KaehlerDifferential.map_D] at this
    change KaehlerDifferential.D L K (algebraMap O' K ⟨f, hf⟩) = _
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (algebraMap_smul K (a i) (KaehlerDifferential.D L K (T i)) : _)

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_formally_etale_criteria
