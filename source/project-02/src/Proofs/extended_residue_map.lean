import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace residue_field_extension_2

open MvPolynomial IsLocalRing

variable {L K : Type} [Field L] [Field K] [Algebra L K]

abbrev residue_field_algebra_instance_residue_field_extension (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) :
    Algebra L (ResidueField O) :=
  ((residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra

open Classical in
def residue_map_abbrev (O : ValuationSubring K) (a : K) : ResidueField O :=
  if h : a ∈ O then residue O ⟨a, h⟩ else 0

variable {O : ValuationSubring K}

theorem extend_residue_map_agrees_on_O {a : K} (h : a ∈ O) : residue_map_abbrev O a = residue O ⟨a, h⟩ := by
  simp [residue_map_abbrev, h]

theorem extend_residue_map_additive {a c : K} (ha : a ∈ O) (hc : c ∈ O) : residue_map_abbrev O (a + c) = residue_map_abbrev O a + residue_map_abbrev O c := by
  rw [extend_residue_map_agrees_on_O ha, extend_residue_map_agrees_on_O hc, extend_residue_map_agrees_on_O (add_mem ha hc), ← map_add]; rfl

theorem extend_residue_map_multiplicative {a c : K} (ha : a ∈ O) (hc : c ∈ O) : residue_map_abbrev O (a * c) = residue_map_abbrev O a * residue_map_abbrev O c := by
  rw [extend_residue_map_agrees_on_O ha, extend_residue_map_agrees_on_O hc, extend_residue_map_agrees_on_O (mul_mem ha hc), ← map_mul]; rfl

theorem mmap_id_apply : residue_map_abbrev O 1 = 1 := by
  rw [extend_residue_map_agrees_on_O O.one_mem, ← map_one (residue O)]; rfl

theorem frame_value_nonzero {a : K} (ha : a ∈ O) : residue_map_abbrev O a ≠ 0 ↔ O.valuation a = 1 := by
  rw [extend_residue_map_agrees_on_O ha, residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]

theorem extend_residue_map_inverse {a : K} (ha : a ∈ O) (ha' : a⁻¹ ∈ O) : residue_map_abbrev O a⁻¹ = (residue_map_abbrev O a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0
    have : residue_map_abbrev O 0 = 0 := by rw [extend_residue_map_agrees_on_O O.zero_mem]; exact map_zero (residue O)
    rw [inv_zero, this, inv_zero]
  have h1 : residue_map_abbrev O a * residue_map_abbrev O a⁻¹ = 1 := by rw [← extend_residue_map_multiplicative ha ha', mul_inv_cancel₀ h0, mmap_id_apply]
  exact eq_inv_of_mul_eq_one_right h1

theorem unit_valuation_implies_in_O {a : K} (h : O.valuation a = 1) : a ∈ O ∧ a⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff a).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

variable [Algebra L (ResidueField O)]

theorem residue_map_commutes_with_aeval_residue_field_extension (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = residue_map_abbrev O (algebraMap L K a))
    {ι : Type} (z : ι → K) (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι L) :
    aeval z P ∈ O ∧ residue_map_abbrev O (aeval z P) = aeval (fun i => residue_map_abbrev O (z i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨hL a, (halg a).symm⟩
  | add P Q hP hQ =>
    simp only [map_add]; exact ⟨add_mem hP.1 hQ.1, by rw [extend_residue_map_additive hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hP.1 (hz i), by rw [extend_residue_map_multiplicative hP.1 (hz i), hP.2]⟩

theorem algebraic_independence_preserved_mod_residue (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = residue_map_abbrev O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O)
    (h : AlgebraicIndependent L fun i => residue_map_abbrev O (z i)) : admissible_data_condition_linear_recurrence_and_polynomial_bounds L O z := by
  intro P hP
  have hr := residue_map_commutes_with_aeval_residue_field_extension hL halg z hz P
  rw [← frame_value_nonzero hr.1, hr.2]
  intro h0
  exact hP (algebraicIndependent_iff.1 h P h0)

theorem alg_indep_of_val_zero (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = residue_map_abbrev O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O) (h : admissible_data_condition_linear_recurrence_and_polynomial_bounds L O z) :
    AlgebraicIndependent L fun i => residue_map_abbrev O (z i) := by
  refine algebraicIndependent_iff.2 fun P h0 => ?_
  by_contra hP
  have hr := residue_map_commutes_with_aeval_residue_field_extension hL halg z hz P
  exact (frame_value_nonzero hr.1).2 (h P hP) (hr.2.trans h0)


theorem residue_in_subfield (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = residue_map_abbrev O (algebraMap L K a))
    (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.local_deriv_bound b))
    (hO : (O : Set K) = X.stalk_image_subring b q) (hx : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O)
    (C : Subfield (ResidueField O)) (orbit_separation : ∀ a : L, algebraMap L (ResidueField O) a ∈ C)
    (hc_quotient : ∀ i, residue_map_abbrev O (X.x i) ∈ C) {w : K} (hw : w ∈ O) : residue_map_abbrev O w ∈ C := by
  have eventually_near_zero_2 : ∀ a ∈ X.local_deriv_bound b, a ∈ O ∧ residue_map_abbrev O a ∈ C := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      show X.x i / X.x b ∈ O ∧ residue_map_abbrev O (X.x i / X.x b) ∈ C
      rw [div_eq_mul_inv]
      refine ⟨mul_mem (hx i).1 (hx b).2, ?_⟩
      rw [extend_residue_map_multiplicative (hx i).1 (hx b).2, extend_residue_map_inverse (hx b).1 (hx b).2]
      exact C.mul_mem (hc_quotient i) (C.inv_mem (hc_quotient b))
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact orbit_separation a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [extend_residue_map_additive ha.1 hc.1]; exact C.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [extend_residue_map_multiplicative ha.1 hc.1]; exact C.mul_mem ha.2 hc.2⟩
  have hw' : w ∈ X.stalk_image_subring b q := by rw [← hO]; exact hw
  obtain ⟨s, hs, theta_series_eq⟩ := hw'
  have hs0 : (s : K) ≠ 0 := not_in_span_implies_nonzero hs
  have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hO]; exact inverse_outside_prime_in_localization hs
  have h1 := eventually_near_zero_2 _ s.2
  have h2 := eventually_near_zero_2 _ theta_series_eq
  have h_witness_44 : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [h_witness_44, extend_residue_map_multiplicative h2.1 hsi, extend_residue_map_inverse h1.1 hsi]
  exact C.mul_mem h2.2 (C.inv_mem h1.2)

omit [Algebra L K] in
theorem is_algebraic_of_unit_leading_coeff (A' : Subalgebra L (ResidueField O)) {x : K} (hx : x ∈ O)
    (P : Polynomial K) (hPc : ∀ d, P.coeff d ∈ O ∧ residue_map_abbrev O (P.coeff d) ∈ A')
    (hPx : P.eval x = 0) (hlead : O.valuation P.leadingCoeff = 1) :
    IsAlgebraic A' (residue_map_abbrev O x) := by
  have hl : P ∈ Polynomial.lifts O.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun d => ⟨⟨_, (hPc d).1⟩, rfl⟩
  obtain ⟨p_ne_o, h_prime_ideal⟩ := hl
  replace h_prime_ideal : p_ne_o.map O.subtype = P := h_prime_ideal
  have hcoeff : ∀ d, residue O (p_ne_o.coeff d) = residue_map_abbrev O (P.coeff d) := by
    intro d
    have h : (p_ne_o.coeff d : K) = P.coeff d := by rw [← h_prime_ideal, Polynomial.coeff_map]; rfl
    rw [extend_residue_map_agrees_on_O (hPc d).1]
    exact congrArg _ (Subtype.ext h)
  have hQl : p_ne_o.map (residue O) ∈ Polynomial.lifts (algebraMap A' (ResidueField O)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun d =>
      ⟨⟨(p_ne_o.map (residue O)).coeff d, by rw [Polynomial.coeff_map, hcoeff]; exact (hPc d).2⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := hQl
  replace hQ' : Q'.map (algebraMap A' (ResidueField O)) = p_ne_o.map (residue O) := hQ'
  refine ⟨Q', ?_, ?_⟩
  · rintro rfl
    have h0 : (p_ne_o.map (residue O)).coeff P.natDegree = 0 := by
      rw [← hQ', Polynomial.map_zero, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, hcoeff] at h0
    exact (frame_value_nonzero (hPc _).1).2 hlead h0
  · have homogeneous_form_eval_diophantine_approximation_main_2 : p_ne_o.eval (⟨x, hx⟩ : O) = 0 := by
      have h := Polynomial.eval₂_at_apply (p := p_ne_o) O.subtype ⟨x, hx⟩
      rw [← Polynomial.eval_map, h_prime_ideal] at h
      exact Subtype.ext (h.symm.trans hPx)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_map, extend_residue_map_agrees_on_O hx,
      Polynomial.eval₂_at_apply, homogeneous_form_eval_diophantine_approximation_main_2, map_zero]

theorem h_vanishes_on_U : valuation_subring_extension_implies_intermediate_field_embedding := by
  intro hDiv L K _ _ _ _ X E Y n p hn hp hX
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨t, ht⟩ := hp
  have weighted_sum_bound_sieve_approximation_implications : AlgebraicIndependent L (fun j => (t j : K)) :=
    ht.1.map' (f := E.val) Subtype.val_injective
  obtain ⟨B, h_base_exists_2, hB⟩ :=
    exists_isTranscendenceBasis_superset (s := Set.range fun j => (t j : K)) weighted_sum_bound_sieve_approximation_implications.to_subtype_range
  have h_polarization : Cardinal.mk B = Cardinal.mk (Fin n) := by
    rw [hB.cardinalMk_eq_trdeg, hu.cardinalMk_eq_trdeg]
  obtain ⟨s, hsB, hBs, hscard⟩ : ∃ s : Finset K, (↑s : Set K) ⊆ B ∧
      B ⊆ Set.range (fun j => (t j : K)) ∪ ↑s ∧ s.card + p = n := by
    obtain ⟨eB⟩ := Cardinal.eq.1 h_polarization
    have : Finite B := Finite.of_equiv _ eB.symm
    have h_b_finite : B.Finite := Set.toFinite B
    have card_b_le_g : h_b_finite.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card B h_b_finite, ← Nat.card_coe_set_eq, Nat.card_congr eB,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsub : Finset.univ.image (fun j => (t j : K)) ⊆ h_b_finite.toFinset := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact h_b_finite.mem_toFinset.2 (h_base_exists_2 ⟨j, rfl⟩)
    have h_zero_locus_prop : (Finset.univ.image (fun j => (t j : K))).card = p := by
      rw [Finset.card_image_of_injective _ weighted_sum_bound_sieve_approximation_implications.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨h_b_finite.toFinset \ Finset.univ.image (fun j => (t j : K)), ?_, ?_, ?_⟩
    · intro c hc
      exact h_b_finite.mem_toFinset.1 (Finset.mem_sdiff.1 hc).1
    · intro c hc
      by_cases hct : c ∈ Set.range (fun j => (t j : K))
      · exact Or.inl hct
      · refine Or.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2
          ⟨h_b_finite.mem_toFinset.2 hc, fun h => hct ?_⟩))
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨j, hj⟩
    · have hle := Finset.card_le_card hsub
      rw [card_b_le_g, h_zero_locus_prop] at hle
      rw [Finset.card_sdiff_of_subset hsub, card_b_le_g, h_zero_locus_prop]
      omega
  have hE : ∀ a ∈ E, a ∈ IntermediateField.adjoin L (Set.range fun j => (Y.x j : K)) := by
    intro a ha
    have h := IntermediateField.adjoin_map L (Set.range Y.x) E.val
    rw [Y.adjoin_eq_top_4, ← Set.range_comp] at h
    have ha' : a ∈ IntermediateField.map E.val ⊤ :=
      (IntermediateField.mem_map _).2 ⟨⟨a, ha⟩, trivial, rfl⟩
    rw [h] at ha'
    exact ha'
  set index_type_bounded_approximation_arrays : Set K := Set.range (fun j => (Y.x j : K)) ∪ ↑s with index_type_def
  have effective_transfer_property_holds : ∀ c ∈ B, c ∈ IntermediateField.adjoin L index_type_bounded_approximation_arrays := by
    intro c hc
    rcases hBs hc with ⟨j, rfl⟩ | hc'
    · have h := hE _ (t j).2
      exact IntermediateField.adjoin.mono L _ _ Set.subset_union_left h
    · exact IntermediateField.subset_adjoin L index_type_bounded_approximation_arrays (Or.inr hc')
  have h_algebra_map_eq_5 : ∀ a : K, IsAlgebraic (Algebra.adjoin L index_type_bounded_approximation_arrays) a := by
    intro a
    have h1 : IsAlgebraic (Algebra.adjoin L (Set.range (Subtype.val : B → K))) a :=
      hB.isAlgebraic.isAlgebraic a
    have hle : Algebra.adjoin L (Set.range (Subtype.val : B → K)) ≤
        (IntermediateField.adjoin L index_type_bounded_approximation_arrays).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      exact effective_transfer_property_holds c c.2
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (h1.tower_top_of_subalgebra_le hle)
  have hrel : ∀ i, ∃ P : Polynomial K, P ≠ 0 ∧ (∀ d, P.coeff d ∈ Algebra.adjoin L index_type_bounded_approximation_arrays) ∧
      P.eval (X.x i) = 0 := by
    intro i
    obtain ⟨P, hP0, hP⟩ := h_algebra_map_eq_5 (X.x i)
    refine ⟨P.map (algebraMap (Algebra.adjoin L index_type_bounded_approximation_arrays) K),
      (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hP0, fun d => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (P.coeff d).2
    · rw [Polynomial.eval_map_algebraMap]; exact hP
  choose P hP0 hPc hPx using hrel
  refine ⟨Finset.univ.image X.x ∪ Finset.univ.image (fun j => (Y.x j : K)) ∪ s ∪
    Finset.univ.image (fun i => (P i).leadingCoeff), ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨⟨⟨fun ⟨i, hi⟩ => X.x_ne i hi, fun ⟨j, hj⟩ => Y.x_ne j (by exact_mod_cast hj)⟩,
      fun h0 => hB.1.ne_zero ⟨0, hsB h0⟩ rfl⟩,
      fun ⟨i, hi⟩ => hP0 i (Polynomial.leadingCoeff_eq_zero.1 hi)⟩
  intro O h_product_bound_6 hT
  obtain ⟨hL, -, z, h_xj_in_o, h_div_result⟩ := hDiv L K X n O ⟨u, hu⟩ hX h_product_bound_6
  obtain ⟨-, b, q, hO⟩ := h_product_bound_6
  have hxu : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O := fun i => unit_valuation_implies_in_O (hT _ (by simp))
  have h_det_is_unit : ∀ j, O.valuation (Y.x j : K) = 1 := fun j => hT _ (by simp)
  have transcendence_basis_implies_intermediate_field_generation : ∀ c ∈ s, c ∈ O := fun c hc => (unit_valuation_implies_in_O (hT c (by simp [hc]))).1
  have hcu : ∀ i, O.valuation (P i).leadingCoeff = 1 := fun i => hT _ (by simp)
  refine ⟨h_det_is_unit, ?_⟩
  let _ : Algebra L (IsLocalRing.ResidueField O) := residue_field_algebra_instance_residue_field_extension O hL
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue_map_abbrev O (algebraMap L K a) :=
    fun a => (extend_residue_map_agrees_on_O (hL a)).symm
  have hGK : ∀ c ∈ index_type_bounded_approximation_arrays, c ∈ O := by
    rintro c (⟨j, rfl⟩ | hc)
    · exact (unit_valuation_implies_in_O (h_det_is_unit j)).1
    · exact transcendence_basis_implies_intermediate_field_generation c hc
  set G : Set (IsLocalRing.ResidueField O) := residue_map_abbrev O '' index_type_bounded_approximation_arrays with h_indicator_def
  set A' := Algebra.adjoin L G with h_adjoin_def_2
  have r_nonneg : ∀ a ∈ Algebra.adjoin L index_type_bounded_approximation_arrays, a ∈ O ∧ residue_map_abbrev O a ∈ A' := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ⟨hGK a ha, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact A'.algebraMap_mem a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [extend_residue_map_additive ha.1 hc.1]; exact A'.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [extend_residue_map_multiplicative ha.1 hc.1]; exact A'.mul_mem ha.2 hc.2⟩
  set C := algebraicClosure (IntermediateField.adjoin L G) (IsLocalRing.ResidueField O) with h_c_def_2
  have h_is_algebraic_2 : ∀ y, y ∈ C ↔ IsAlgebraic A' y := fun y =>
    mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
  have hc_quotient : ∀ i, residue_map_abbrev O (X.x i) ∈ C := fun i => (h_is_algebraic_2 _).2
    (is_algebraic_of_unit_leading_coeff A' (hxu i).1 (P i) (fun d => r_nonneg _ (hPc i d)) (hPx i) (hcu i))
  have orbit_separation : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a ∈ C := fun a =>
    (h_is_algebraic_2 _).2 (isAlgebraic_algebraMap (⟨_, A'.algebraMap_mem a⟩ : A'))
  have cubic_diophantine_bound_for_helper_fn : ∀ y : IsLocalRing.ResidueField O, IsAlgebraic A' y := by
    intro y
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective y
    have h := residue_in_subfield hL halg X b q hO hxu C.toSubfield orbit_separation hc_quotient w.2
    rw [extend_residue_map_agrees_on_O w.2] at h
    exact (h_is_algebraic_2 _).1 h
  have : Algebra.IsAlgebraic A' (IsLocalRing.ResidueField O) := ⟨cubic_diophantine_bound_for_helper_fn⟩
  obtain ⟨matrix_block_diagonal_support, h_trans_basis_3, hb_cast_k⟩ := exists_isTranscendenceBasis_subset (R := L) G
  have h_top_val_finite : G.Finite := ((Set.finite_range _).union s.finite_toSet).image _
  have h_block_finite : matrix_block_diagonal_support.Finite := h_top_val_finite.subset h_trans_basis_3
  have hz' := alg_indep_of_val_zero hL halg z h_xj_in_o h_div_result
  have h1 : Cardinal.mk (Fin (n - 1)) ≤ Cardinal.mk matrix_block_diagonal_support := by
    rw [hb_cast_k.cardinalMk_eq_trdeg]; exact hz'.cardinalMk_le_trdeg
  have h2 : n - 1 ≤ matrix_block_diagonal_support.ncard := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard h_block_finite] at h1; exact_mod_cast h1
  set forcing_extension_product := residue_map_abbrev O '' Set.range (fun j => (Y.x j : K)) with h_wronskian_bound_def
  have h3 : matrix_block_diagonal_support.ncard ≤ (matrix_block_diagonal_support ∩ forcing_extension_product).ncard + s.card := by
    have hsub : matrix_block_diagonal_support ⊆ (matrix_block_diagonal_support ∩ forcing_extension_product) ∪ residue_map_abbrev O '' ↑s := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := h_trans_basis_3 hy
      rcases hc with hc | hc
      · exact Or.inl ⟨hy, c, hc, rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩
    have h4 := Set.ncard_image_le (f := residue_map_abbrev O) (s := (↑s : Set K)) s.finite_toSet
    rw [Set.ncard_coe_finset] at h4
    calc matrix_block_diagonal_support.ncard ≤ ((matrix_block_diagonal_support ∩ forcing_extension_product) ∪ residue_map_abbrev O '' ↑s).ncard :=
          Set.ncard_le_ncard hsub ((h_block_finite.inter_of_left _).union (s.finite_toSet.image _))
      _ ≤ (matrix_block_diagonal_support ∩ forcing_extension_product).ncard + (residue_map_abbrev O '' ↑s).ncard := Set.ncard_union_le _ _
      _ ≤ (matrix_block_diagonal_support ∩ forcing_extension_product).ncard + s.card := by omega
  have h4 : p - 1 ≤ (matrix_block_diagonal_support ∩ forcing_extension_product).ncard := by omega
  have h_finite_4 : (matrix_block_diagonal_support ∩ forcing_extension_product).Finite := h_block_finite.inter_of_left _
  have h5 : Cardinal.mk (Fin (p - 1)) ≤ Cardinal.mk ↥(matrix_block_diagonal_support ∩ forcing_extension_product) := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard h_finite_4]; exact_mod_cast h4
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h5
  have hσ : ∀ i, ∃ j, residue_map_abbrev O (Y.x j : K) = (e i : IsLocalRing.ResidueField O) := by
    intro i
    obtain ⟨c, ⟨j, rfl⟩, hc⟩ := (e i).2.2
    exact ⟨j, hc⟩
  choose σ hσ using hσ
  refine ⟨σ, algebraic_independence_preserved_mod_residue hL halg _ (fun i => (unit_valuation_implies_in_O (h_det_is_unit (σ i))).1) ?_⟩
  have hind := hb_cast_k.1.comp (fun i => (⟨e i, (e i).2.1⟩ : matrix_block_diagonal_support))
    (by
      intro i i' h
      have h' := congrArg Subtype.val h
      exact e.injective (Subtype.ext h'))
  convert hind using 1
  funext i
  exact hσ i

end residue_field_extension_2

theorem valuation_subring_implies_intermediate_field_embedding : valuation_subring_extension_implies_intermediate_field_embedding := by
  exact residue_field_extension_2.h_vanishes_on_U

end bounded_height_framework.height_valuation_transfer
