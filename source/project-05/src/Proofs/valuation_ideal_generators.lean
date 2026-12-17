module
public import Proofs.valuation_dominance_properties
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial gluing_data_structure_derivation_height_main

namespace def_main_prop_9
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

def ideal_of_evaluation_map (G : ω.group_structure_data) (o o' : Fin (r + 1)) : Set (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Set.range (fun i => rename Sum.inl (ρ i)) ∪ Set.range (fun i => rename Sum.inr (ρ i)) ∪
    {X (Sum.inl o) - 1, X (Sum.inr o') - 1} ∪ {q | ∃ j h_compat_residue, ω.Λ h_compat_residue = ∅ ∧ q = G.law j h_compat_residue}

theorem aeval_vanishing_or_group_law (G : ω.group_structure_data) {o o' : Fin (r + 1)} {L : Type} [Field L] [Algebra k L]
    {x y : Fin (r + 1) → L} (hx : ω.base_point_condition o x) (hy : ω.base_point_condition o' y) {q} (hq : q ∈ ideal_of_evaluation_map G o o') :
    aeval (Sum.elim x y) q = 0 ∨ ∃ j h_compat_residue, ω.Λ h_compat_residue = ∅ ∧ q = G.law j h_compat_residue := by
  rcases hq with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | hq
  · left
    rw [aeval_rename, Sum.elim_comp_inl]
    exact hx.2.2 i
  · left
    rw [aeval_rename, Sum.elim_comp_inr]
    exact hy.2.2 i
  · left
    rcases hq with rfl | rfl
    · simp [hx.2.1]
    · simp [hy.2.1]
  · exact Or.inr hq

theorem ideal_span_is_top_ideal_generators_nonvanishing (hρ : aeval_scaling_coefficients ρ) (G : ω.group_structure_data) {o o' : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (ho' : ω.Λ o' = ∅) : Ideal.span (ideal_of_evaluation_map G o o') = ⊤ := by
  by_contra kernel_nonzero
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ k M) ∘ X
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ q ∈ ideal_of_evaluation_map G o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have eventually_near_zero : ∀ (b : Fin (r + 1)) (s : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1)), ω.Λ b = ∅ →
      (∀ i, rename s (ρ i) ∈ ideal_of_evaluation_map G o o') → X (s b) - 1 ∈ ideal_of_evaluation_map G o o' → ω.base_point_condition b (e ∘ s) := by
    intro b s hb term_fceebf hs
    refine ⟨hb, ?_, fun i => ?_⟩
    · have h := house_zero_eq_zero_house_function_and_theta_polynomials _ hs
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    · rw [← aeval_rename]
      exact house_zero_eq_zero_house_function_and_theta_polynomials _ (term_fceebf i)
  have hx := eventually_near_zero o Sum.inl ho (fun i => Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))) (Or.inl (Or.inr (Or.inl rfl)))
  have hy := eventually_near_zero o' Sum.inr ho' (fun i => Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    (Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨P, hP⟩ := pointed_stalk_hom.common_zero_gives_projective_point hρ hx.2.2 ⟨o, ho, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := pointed_stalk_hom.common_zero_gives_projective_point hρ hy.2.2 ⟨o', ho', by rw [hy.2.1]; exact one_ne_zero⟩
  obtain ⟨j, l, hjl⟩ := G.complete _ P Q _ _ hP hQ
  obtain ⟨h_compat_residue, h_nonvanishing_7, hz⟩ := (G.sound _ P Q _ _ hP hQ j l hjl).representative_satisfies_nonvanishing_condition
  apply hz
  rw [Sum.elim_comp_inl_inr]
  exact house_zero_eq_zero_house_function_and_theta_polynomials _ (Or.inr ⟨j, h_compat_residue, h_nonvanishing_7, rfl⟩)

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {σ L : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (p : MvPolynomial σ k)
    (hp : ∀ t ∈ p.coeffs, algebraMap k L t ∈ O) {x : σ → L} (hx : ∀ i, x i ∈ O) : aeval x p ∈ O := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hp _ (coeff_mem_coeffs m (mem_support_iff.mp hm)))
    (prod_mem fun i _ => pow_mem (hx i) _)

theorem valuation_equivalence_preserved {L : Type} [Field L] [Algebra k L] {O : ValuationSubring L} {P : ω.pointed_stalk_hom L} {x y}
    (hx : P.compatibility_condition_extension_data_boundedness x) (hy : P.compatibility_condition_extension_data_boundedness y) (h : minimal_at_v ω.Λ O x) : minimal_at_v ω.Λ O y := by
  obtain ⟨u, hu, rfl⟩ := hx.kernel_eq_image_pi_smul hy
  obtain ⟨o, ho, hxo, hO⟩ := h
  refine ⟨o, ho, by simp [hu, hxo], fun l => ?_⟩
  simpa [mul_div_mul_left _ _ hu] using hO l

theorem exists_valuation_point_in_subring (hρ : aeval_scaling_coefficients ρ) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {P : ω.pointed_stalk_hom L} {x} (hP : P.compatibility_condition_extension_data_boundedness x) (hx : minimal_at_v ω.Λ O x) :
    ∃ o x', ω.base_point_condition o x' ∧ P.compatibility_condition_extension_data_boundedness x' ∧ ∀ l, x' l ∈ O := by
  obtain ⟨o, ho, hxo, hO⟩ := hx
  have h := hP.smul (inv_ne_zero hxo)
  refine ⟨o, _, ⟨ho, ?_, pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ h⟩, h, fun l => ?_⟩
  · simp [hxo]
  · simpa [div_eq_inv_mul] using hO l

theorem difference_is_valuation_point (G : ω.group_structure_data) {o o' : Fin (r + 1)} {n : ℕ}
    {f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hg : ∀ i, g i ∈ ideal_of_evaluation_map G o o')
    (hfg : ∑ i, f i * g i = 1) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hf : ∀ i, ∀ t ∈ (f i).coeffs, algebraMap k L t ∈ O)
    (analyticity_hyp : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O) {P Q : G.pointed_stalk_hom L} {x y}
    (hx : ω.base_point_condition o x) (hy : ω.base_point_condition o' y) (hPx : P.compatibility_condition_extension_data_boundedness x) (q_in_witt_ideal : Q.compatibility_condition_extension_data_boundedness y) (h_x_ne_zero : ∀ l, x l ∈ O)
    (h_key_input : ∀ l, y l ∈ O) : ∃ z, (P - Q).compatibility_condition_extension_data_boundedness z ∧ minimal_at_v ω.Λ O z := by
  have h_derivation_4 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [h_x_ne_zero, h_key_input]
  obtain ⟨j, h_compat_residue, h_nonvanishing_7, hv1⟩ : ∃ j h_compat_residue, ω.Λ h_compat_residue = ∅ ∧ 1 ≤ O.valuation (aeval (Sum.elim x y) (G.law j h_compat_residue)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval (Sum.elim x y) (f i) * aeval (Sum.elim x y) (g i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases aeval_vanishing_or_group_law G hx hy (hg i) with h0 | ⟨j, h_compat_residue, h_nonvanishing_7, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ (hf i) h_derivation_4))).trans_lt
          (hno j h_compat_residue h_nonvanishing_7)
    have h1 := congrArg (aeval (Sum.elim x y)) hfg
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  have hle : O.valuation (aeval (Sum.elim x y) (G.law j h_compat_residue)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ (analyticity_hyp j h_compat_residue) h_derivation_4)
  have h1 := le_antisymm hle hv1
  have hz : aeval (Sum.elim x y) (G.law j h_compat_residue) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (aeval (Sum.elim x y) (G.law j h_compat_residue))⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine ⟨_, G.sound L P Q x y hPx q_in_witt_ideal j h_compat_residue hz, h_compat_residue, h_nonvanishing_7, hz, fun l => ?_⟩
  rw [div_eq_mul_inv]
  exact mul_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ (analyticity_hyp j l) h_derivation_4) hinv

end def_main_prop_9

open def_main_prop_9 in
theorem valuation_dominance_finite_sets_existence : def_main_prop_9 := by
  intro k _ r ι ρ hρ ω G
  classical
  have hc : ∀ o o' : Fin (r + 1), ∃ (n : ℕ) (f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ω.Λ o = ∅ → ω.Λ o' = ∅ → (∀ i, g i ∈ ideal_of_evaluation_map G o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : ω.Λ o = ∅ ∧ ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) ∈ Ideal.span (ideal_of_evaluation_map G o o') := by
        rw [ideal_span_is_top_ideal_generators_nonvanishing hρ G h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  obtain ⟨orthogonal_pair_l, h_basic_proj, hz₀⟩ := (0 : G.pointed_stalk_hom k).2.2
  set z₀ := (0 : G.pointed_stalk_hom k).1.rep
  refine ⟨(Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs) ∪
    (Finset.univ.biUnion fun p : Fin G.n × Fin (r + 1) => (G.law p.1 p.2).coeffs) ∪
    Finset.univ.image (fun l => z₀ l / z₀ orthogonal_pair_l), fun L _ _ O hT => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap k L t ∈ O := fun o o' i t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩⟩)))
  have analyticity_hyp : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O := fun j l t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _, ht⟩)))
  have hsub : ∀ P Q : G.pointed_stalk_hom L, (∃ x, P.compatibility_condition_extension_data_boundedness x ∧ minimal_at_v ω.Λ O x) → (∃ x, Q.compatibility_condition_extension_data_boundedness x ∧ minimal_at_v ω.Λ O x) →
      ∃ z, (P - Q).compatibility_condition_extension_data_boundedness z ∧ minimal_at_v ω.Λ O z := by
    rintro P Q ⟨x, hPx, hx⟩ ⟨y, q_in_witt_ideal, hy⟩
    obtain ⟨o, x', hx', prime_ideal_mem, h_x_ne_zero⟩ := exists_valuation_point_in_subring hρ hPx hx
    obtain ⟨o', y', hy', h_valuation_point, h_key_input⟩ := exists_valuation_point_in_subring hρ q_in_witt_ideal hy
    obtain ⟨hg, hfg'⟩ := hfg o o' hx'.1 hy'.1
    exact difference_is_valuation_point G hg hfg' O (hf o o') analyticity_hyp hx' hy' prime_ideal_mem h_valuation_point h_x_ne_zero h_key_input
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∃ x, (0 : G.pointed_stalk_hom L).compatibility_condition_extension_data_boundedness x ∧ minimal_at_v ω.Λ O x := by
    have h := G.base_change_map_ideal_hom_spec hρ (Algebra.ofId k L) (pointed_stalk_hom.representative_satisfies_representative_relation (0 : G.pointed_stalk_hom k))
    rw [map_zero] at h
    refine ⟨_, h, orthogonal_pair_l, h_basic_proj, (map_ne_zero _).2 hz₀, fun l => ?_⟩
    rw [← map_div₀]
    exact hT _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  refine ⟨AddSubgroup.ofSub {P | ∃ x, P.compatibility_condition_extension_data_boundedness x ∧ minimal_at_v ω.Λ O x} ⟨0, house_zero_eq_zero_house_function_and_theta_polynomials⟩ fun P hP Q hQ => ?_,
    fun P x hP => ⟨fun ⟨y, hy, hI⟩ => valuation_equivalence_preserved hy hP hI, fun hI => ⟨x, hP, hI⟩⟩⟩
  obtain ⟨z, hz, hI⟩ := hsub P Q hP hQ
  exact ⟨z, by rwa [← sub_eq_add_neg], hI⟩

end valuation_height_bounds_4.derivation_height_main
