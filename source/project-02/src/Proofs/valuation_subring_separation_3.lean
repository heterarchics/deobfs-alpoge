import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace prop_def_7_established

open IsLocalRing Polynomial


theorem transfer {M : auxiliary_polynomial_system_height_bound_transcendence} {W W' : ValuationSubring M.K} {c c' : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.torsor_construction) (hc' : c' ∈ M.torsor_construction) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (h_c_prime_3 : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1)
    (h' : (c'.1 : Set M.K) ⊆ W') (y : M.K) (hy : y ∈ c'.1) :
    y ∈ W ∧ (W.valuation y = 1 ↔ W'.valuation y = 1) := by
  obtain ⟨s, hs, hs1, hsy⟩ := M.atlas.separated W' c hc c' hc' hW' h' y hy
  have h_log_sum_bound : W.valuation s = 1 := by
    rcases ((W.valuation_le_one_iff s).2 (hW hs)).lt_or_eq with h | h
    · exact absurd ((h_c_prime_3 s hs).1 h) (by rw [hs1]; exact lt_irrefl 1)
    · exact h
  have h_valuation_bound_16 : W.valuation (s * y) ≤ 1 := (W.valuation_le_one_iff _).2 (hW hsy)
  rw [map_mul, h_log_sum_bound, one_mul] at h_valuation_bound_16
  have hy' : W'.valuation y ≤ 1 := (W'.valuation_le_one_iff _).2 (h' hy)
  have key := h_c_prime_3 (s * y) hsy
  rw [map_mul, map_mul, h_log_sum_bound, hs1, one_mul, one_mul] at key
  refine ⟨(W.valuation_le_one_iff _).1 h_valuation_bound_16, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · rcases hy'.lt_or_eq with h2 | h2
    · exact absurd (key.2 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2
  · rcases h_valuation_bound_16.lt_or_eq with h2 | h2
    · exact absurd (key.1 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2

theorem valuation_subring_density_transfer {M : auxiliary_polynomial_system_height_bound_transcendence} {Γ : pullback_context M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : good_chart_condition Γ Q A) {W W' : ValuationSubring M.K} (w'_hyp : valuation_dominance_condition_main_multivariable_approximation W' (A : Set M.K))
    {c : Subalgebra M.O M.K × M.K} (hc : c ∈ M.torsor_construction) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (h_c_prime_3 : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1) :
    valuation_dominance_condition_main_multivariable_approximation W (A : Set M.K) := by
  obtain ⟨c', hc', hle, hloc⟩ := hA.local_deriv_bound
  have h' : (c'.1 : Set M.K) ⊆ W' := fun y hy => w'_hyp.1 (hle hy)
  have hT := transfer hc hc' hW hW' h_c_prime_3 h'
  have key : ∀ f ∈ A, W.valuation f ≤ 1 ∧ (W.valuation f = 1 → W'.valuation f = 1) := by
    intro f hf
    obtain ⟨s, hs, hs0, h_inv_in_b, approximation_bound_transfer⟩ := hloc f hf
    have h_s1_ne_zero : W'.valuation s = 1 :=
      (W'.valuation_eq_one_iff ⟨s, w'_hyp.1 (hle hs)⟩).1
        (IsUnit.of_mul_eq_one ⟨s⁻¹, w'_hyp.1 h_inv_in_b⟩ (Subtype.ext (by simp [hs0])))
    have h_valuation_one_2 : W.valuation s = 1 := (hT s hs).2.2 h_s1_ne_zero
    obtain ⟨h_approx_transfer, h_bound_106⟩ := hT (s * f) approximation_bound_transfer
    have hvf : W.valuation (s * f) = W.valuation f := by rw [map_mul, h_valuation_one_2, one_mul]
    have h_deriv_eval : W'.valuation (s * f) = W'.valuation f := by rw [map_mul, h_s1_ne_zero, one_mul]
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← hvf]; exact (W.valuation_le_one_iff _).2 h_approx_transfer
    · rw [← h_deriv_eval]; exact h_bound_106.1 (by rw [hvf]; exact h1)
  exact ⟨fun f hf => (W.valuation_le_one_iff f).1 (key f hf).1,
    fun f hf h1 => w'_hyp.2 f hf ((key f hf).2 h1)⟩


theorem coeff_b_i_l_in_A {M : auxiliary_polynomial_system_height_bound_transcendence} (B : Subalgebra M.O M.K) (p : Ideal B)
    (hp : p ∈ (Ideal.map (algebraMap M.O B) (maximalIdeal M.O)).minimalPrimes) (z : B)
    (het : (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.Etale)
    (h : M.O[X]) (hh : aeval z h ∈ p) (n : ℕ) : h.coeff n ∈ maximalIdeal M.O := by
  let _ : Algebra M.O[X] B := (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.toAlgebra
  have : Module.Flat M.O[X] B := (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).1
  have : Algebra.HasGoingDown M.O[X] B := Algebra.HasGoingDown.of_flat
  have : (Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O)).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  have : p.IsPrime := hp.1.1
  have degree_upper_bound : ∀ a, algebraMap M.O[X] B (C a) = algebraMap M.O B a := fun a => aeval_C z a
  have hle : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) ≤ p.under M.O[X] := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show algebraMap M.O[X] B (C a) ∈ p
    rw [degree_upper_bound]
    exact hp.1.2 (Ideal.mem_map_of_mem _ ha)
  have heq : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) = p.under M.O[X] := by
    by_contra kernel_nonzero
    obtain ⟨P, hPp, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt p (lt_of_le_of_ne hle kernel_nonzero)
    have hIP : Ideal.map (algebraMap M.O B) (maximalIdeal M.O) ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have h1 : C a ∈ P.under M.O[X] := by
        rw [← hlo.over]; exact Ideal.mem_map_of_mem _ ha
      show algebraMap M.O B a ∈ P
      rw [← degree_upper_bound]; exact h1
    have hpP : p ≤ P := hp.2 ⟨hP, hIP⟩ hPp
    apply kernel_nonzero
    rw [hlo.over, le_antisymm hPp hpP]
  have : h ∈ p.under M.O[X] := hh
  rw [← heq] at this
  exact Ideal.mem_map_C_iff.1 this n

theorem exists_valuation_subring_below_maximal_ideal {K : Type} [Field K] (A : Subring K) (p : Ideal A) [p.IsPrime] :
    ∃ V' : ValuationSubring K, (∀ y ∈ A, y ∈ V') ∧ ∀ y : A, V'.valuation y.1 < 1 ↔ y ∈ p := by
  obtain ⟨V', hle, hloc⟩ := (LocalSubring.ofPrime A p).exists_le_valuationSubring
  have hB : ∀ y ∈ A, y ∈ V' := fun y hy => hle (LocalSubring.le_ofPrime A p hy)
  refine ⟨V', hB, fun y => ?_⟩
  rw [← not_iff_not]
  have h1 : ¬ V'.valuation y.1 < 1 ↔ IsUnit (⟨y.1, hB _ y.2⟩ : V') := by
    rw [V'.valuation_eq_one_iff]
    exact ⟨fun h => le_antisymm (V'.valuation_le_one _) (not_lt.1 h), fun h => by
      rw [show V'.valuation y.1 = 1 from h]; exact lt_irrefl 1⟩
  rw [h1, ← Ideal.mem_primeCompl_iff,
    ← IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime A p).toSubring p y]
  constructor
  · intro hu
    exact hloc.map_nonunit _ hu
  · intro hu
    exact hu.map (Subring.inclusion hle)

def T_r_determine_point {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K) :
    B.toSubring →+* B := RingHom.id B

theorem exists_valuation_subring_from_minimal_prime (M : auxiliary_polynomial_system_height_bound_transcendence) (c : Subalgebra M.O M.K × M.K) (hc : c ∈ M.torsor_construction)
    (p : Ideal c.1) (hp : p ∈ (Ideal.map (algebraMap M.O c.1) (maximalIdeal M.O)).minimalPrimes) :
    ∃ Γ' : pullback_context M, (∀ y ∈ c.1, y ∈ Γ'.V) ∧ ∀ y : c.1, Γ'.V.valuation y.1 < 1 → y ∈ p := by
  obtain ⟨_, hz, het⟩ := M.atlas.local_deriv_bound c hc
  have : p.IsPrime := hp.1.1
  have : (p.comap (T_r_determine_point c.1)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨V', hB, complex_sign_to_zmod2⟩ := exists_valuation_subring_below_maximal_ideal c.1.toSubring (p.comap (T_r_determine_point c.1))
  have h_sign : ∀ y : c.1, V'.valuation y.1 < 1 ↔ y ∈ p := fun y => complex_sign_to_zmod2 y
  let φ : M.O →+* V' :=
    (algebraMap M.O M.K).codRestrict V' (fun a => hB _ (c.1.algebraMap_mem a))
  have hφ : IsLocalHom φ := ⟨fun a ha => by
    by_contra hna
    have hp' : algebraMap M.O c.1 a ∈ p :=
      hp.1.2 (Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).2 hna))
    have h1 := (h_sign (algebraMap M.O c.1 a)).2 hp'
    have h2 := (V'.valuation_eq_one_iff (φ a)).1 ha
    exact absurd h2 (ne_of_lt h1)⟩
  let _ : Algebra M.residue_field_of_lift (ResidueField V') := (ResidueField.map φ).toAlgebra
  let x : V' := ⟨c.2, hB _ hz⟩
  have h_valuation_filtration : Transcendental M.residue_field_of_lift (residue V' x) := by
    rintro ⟨q, zero_character_bounded_denominator, hq⟩
    obtain ⟨h, rfl⟩ := Polynomial.map_surjective (residue M.O) residue_surjective q
    let ι : c.1 →+* V' := (c.1.val.toRingHom).codRestrict V' (fun y => hB _ y.2)
    have e : ((aeval (residue V' x)).toRingHom.comp (mapRingHom (residue M.O)) :
        M.O[X] →+* ResidueField V') =
        (residue V').comp (ι.comp (aeval (⟨c.2, hz⟩ : c.1)).toRingHom) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · show aeval (residue V' x) (Polynomial.map (residue M.O) (C a)) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) (C a)))
        rw [Polynomial.map_C, aeval_C, aeval_C]
        show ResidueField.map φ (residue M.O a) = _
        rw [ResidueField.map_residue]
        rfl
      · show aeval (residue V' x) (Polynomial.map (residue M.O) Polynomial.X) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) Polynomial.X))
        rw [Polynomial.map_X, aeval_X, aeval_X]
        rfl
    have h2 : residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) h)) = 0 :=
      (RingHom.congr_fun e h).symm.trans hq
    rw [residue_eq_zero_iff, V'.valuation_lt_one_iff] at h2
    have h3 := coeff_b_i_l_in_A c.1 p hp _ het h ((h_sign (aeval (⟨c.2, hz⟩ : c.1) h)).1 h2)
    apply zero_character_bounded_denominator
    ext n
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    exact h3 n
  let Γ' : pullback_context M :=
    { V := V'
      L := ResidueField V'
      ρ := residue V'
      surjective_cover := residue_surjective
      base := fun a => hB _ (c.1.algebraMap_mem a)
      const := fun a => (ResidueField.map_residue φ a).symm
      lifted_polynomial := ⟨c, hc, fun y hy => hB y hy, x, rfl, h_valuation_filtration⟩ }
  exact ⟨Γ', hB, fun y hy => (h_sign y).1 hy⟩

end prop_def_7_established

theorem prop_def_7_established : prop_def_7 := by
  intro b M Γ W hW
  obtain ⟨c, hc, s_comp_c_eq⟩ := M.atlas.cover W hW.1
  let ring_hom_restricted : c.1 →+* W := (c.1.val.toRingHom).codRestrict W (fun y => s_comp_c_eq y.2)
  let m : Ideal c.1 := (IsLocalRing.maximalIdeal W).comap ring_hom_restricted
  have hm : ∀ y : c.1, y ∈ m ↔ W.valuation y.1 < 1 := fun y => W.valuation_lt_one_iff (ring_hom_restricted y)
  have : m.IsPrime := Ideal.comap_isPrime _ _
  have hIm : Ideal.map (algebraMap M.O c.1) (IsLocalRing.maximalIdeal M.O) ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact (hm (algebraMap M.O c.1 a)).2 (hW.2 a ha)
  obtain ⟨p, hp, pm_intertwining⟩ := Ideal.exists_minimalPrimes_le hIm
  obtain ⟨Γ', hB', h_sign⟩ := prop_def_7_established.exists_valuation_subring_from_minimal_prime M c hc p hp
  have hV : Γ.V = Γ'.V := b.valuation_subring_determined M Γ Γ'
  have h_prod_eq_one : ∀ y ∈ c.1, y ∈ Γ.V := fun y hy => by rw [hV]; exact hB' y hy
  have hVW : ∀ y : c.1, Γ.V.valuation y.1 < 1 → W.valuation y.1 < 1 := fun y hy =>
    (hm y).1 (pm_intertwining (h_sign y (by rw [← hV]; exact hy)))
  have hunit : ∀ y : c.1, ¬ W.valuation y.1 < 1 → Γ.V.valuation y.1 = 1 := fun y hy =>
    le_antisymm ((Γ.V.valuation_le_one_iff _).2 (h_prod_eq_one _ y.2))
      (not_lt.1 (fun h => hy (hVW y h)))
  let m' : Ideal c.1.toSubring := m.comap (prop_def_7_established.T_r_determine_point c.1)
  have : m'.IsPrime := Ideal.comap_isPrime _ _
  let pair_relation_def := LocalSubring.ofPrime c.1.toSubring m'
  have h_mem_gamma_v : ∀ x : pair_relation_def.toSubring, x.1 ∈ Γ.V := by
    intro x
    obtain ⟨⟨y, s⟩, unique_derivation_implies_homogeneous_irreducibility⟩ := IsLocalization.surj m'.primeCompl x
    have e : x.1 * (s : c.1.toSubring).1 = y.1 := congrArg Subtype.val unique_derivation_implies_homogeneous_irreducibility
    have hs : ¬ W.valuation (s : c.1.toSubring).1 < 1 := fun h => s.2 ((hm _).2 h)
    have h_in_span_2 := hunit ⟨_, (s : c.1.toSubring).2⟩ hs
    have hy := (Γ.V.valuation_le_one_iff _).2 (h_prod_eq_one _ y.2)
    rw [← e, map_mul, h_in_span_2, mul_one] at hy
    exact (Γ.V.valuation_le_one_iff _).1 hy
  let incl : pair_relation_def.toSubring →+* Γ.V := (pair_relation_def.toSubring.subtype).codRestrict Γ.V h_mem_gamma_v
  let ρ' : pair_relation_def.toSubring →+* Γ.L := Γ.ρ.comp incl
  obtain ⟨Q, prime_le_pb, h_frobenius_twisted⟩ := (LocalSubring.range ρ').exists_le_valuationSubring
  have hmem : ∀ x, ρ' x ∈ (LocalSubring.range ρ').toSubring := fun x => by
    rw [LocalSubring.range_toSubring]; exact RingHom.mem_range_self ρ' x
  let j : pair_relation_def.toSubring →+* (LocalSubring.range ρ').toSubring := ρ'.codRestrict _ hmem
  have hj : Function.Surjective j := by
    rintro ⟨u, hu⟩
    rw [LocalSubring.range_toSubring] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, rfl⟩
  have is_local_hom : IsLocalHom j := IsLocalHom.of_surjective j hj
  let h_block_diag_support : c.1 → pair_relation_def.toSubring := fun y => algebraMap c.1.toSubring pair_relation_def.toSubring ⟨y.1, y.2⟩
  have h_is_unit_3 : ∀ y : c.1, IsUnit (h_block_diag_support y) ↔ ¬ W.valuation y.1 < 1 := fun y =>
    (IsLocalization.AtPrime.isUnit_to_map_iff pair_relation_def.toSubring m' (⟨y.1, y.2⟩ : c.1.toSubring)).trans
      (Ideal.mem_primeCompl_iff.trans (not_congr (hm y)))
  have h_q_plus_one_bound : ∀ y : c.1, Γ.ρ ⟨y.1, h_prod_eq_one _ y.2⟩ ∈ Q := fun y => prime_le_pb (j (h_block_diag_support y)).2
  have aeval_val_le_one : ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f ∈ Q := fun f hf => h_q_plus_one_bound ⟨f.1, hf⟩
  have card_lower_bound_3 : ∀ y : c.1, Q.valuation (Γ.ρ ⟨y.1, h_prod_eq_one _ y.2⟩) = 1 ↔ ¬ W.valuation y.1 < 1 := by
    intro y
    rw [← Q.valuation_eq_one_iff ⟨_, h_q_plus_one_bound y⟩, ← h_is_unit_3 y]
    constructor
    · intro hu
      exact is_local_hom.map_nonunit _ (h_frobenius_twisted.map_nonunit _ hu)
    · intro hu
      exact (hu.map j).map (Subring.inclusion prime_le_pb)
  obtain ⟨-, W'', -, h_witness_cover⟩ := b.valuation_hom_prop M.K Γ.L Γ.V Γ.ρ Q Γ.surjective_cover
  have ideal_le_lies_over : Over M.residue_field_of_lift Q := by
    intro a
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    rw [← Γ.const a]
    exact aeval_val_le_one _ (c.1.algebraMap_mem a)
  obtain ⟨A, hA⟩ := b.over_valuation_subring_2 M Γ Q ideal_le_lies_over
  have valuation_dominance_2 : valuation_dominance_condition_main_multivariable_approximation W'' (A : Set M.K) := by
    refine ⟨fun x hx => (h_witness_cover ⟨x, hA.le hx⟩).1.2 ?_, fun x hx h1 =>
      hA.unit ⟨x, hA.le hx⟩ hx ((h_witness_cover _).2.1 h1)⟩
    rw [← SetLike.mem_coe, ← hA.image]
    exact ⟨_, hx, rfl⟩
  have subset_wpp : (c.1 : Set M.K) ⊆ W'' := fun y hy => (h_witness_cover ⟨y, h_prod_eq_one y hy⟩).1.2 (aeval_val_le_one _ hy)
  have h_c_prime_3 : ∀ y ∈ c.1, W.valuation y < 1 ↔ W''.valuation y < 1 := by
    intro y hy
    have h1 := (h_witness_cover ⟨y, h_prod_eq_one y hy⟩).2
    have h2 := card_lower_bound_3 ⟨y, hy⟩
    have h3 : W''.valuation y ≤ 1 := (W''.valuation_le_one_iff _).2 (subset_wpp hy)
    constructor
    · intro h
      rcases h3.lt_or_eq with h4 | h4
      · exact h4
      · exact absurd h (h2.1 (h1.1 h4))
    · intro h
      by_contra h5
      exact (ne_of_lt h) (h1.2 (h2.2 h5))
  exact ⟨Q, A, hA, prop_def_7_established.valuation_subring_density_transfer hA valuation_dominance_2 hc s_comp_c_eq subset_wpp h_c_prime_3⟩

end bounded_height_framework.smooth_proper_integral_curve
