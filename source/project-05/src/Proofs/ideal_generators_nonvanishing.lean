module
public import Proofs.valuation_ring_specialization
public import Proofs.valuation_ideal_generators

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace finite_valuation_witness
variable (S : number_field_setup)

def ideal_of_evaluation_map (o o' : Fin (S.r + 1)) : Set (MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k) :=
  Set.range (fun i => rename (Sum.inl ∘ Sum.inl) (S.ρ i)) ∪ Set.range (fun i => rename (Sum.inl ∘ Sum.inr) (S.ρ i)) ∪
    {X (Sum.inr false) * X (Sum.inl (Sum.inl o)) - 1, X (Sum.inr true) * X (Sum.inl (Sum.inr o')) - 1} ∪
    {q | ∃ j h_compat_residue, S.ω.Λ h_compat_residue = ∅ ∧ q = rename Sum.inl (S.G.law j h_compat_residue)}

theorem ideal_span_is_top_ideal_generators_nonvanishing {o o' : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅) (ho' : S.ω.Λ o' = ∅) :
    Ideal.span (ideal_of_evaluation_map S o o') = ⊤ := by
  by_contra kernel_nonzero
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ S.k M) ∘ X
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ q ∈ ideal_of_evaluation_map S o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ S.k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have hunit : ∀ (b : Bool) (s : Fin (S.r + 1) ⊕ Fin (S.r + 1)),
      X (Sum.inr b) * X (Sum.inl s) - 1 ∈ ideal_of_evaluation_map S o o' → e (Sum.inl s) ≠ 0 := by
    intro b s hs h0
    have h := house_zero_eq_zero_house_function_and_theta_polynomials _ hs
    rw [map_sub, map_mul, aeval_X, aeval_X, map_one, h0, mul_zero, zero_sub, neg_eq_zero] at h
    exact one_ne_zero h
  have hx : ∀ i, aeval ((e ∘ Sum.inl) ∘ Sum.inl) (S.ρ i) = 0 := fun i => by
    have h := house_zero_eq_zero_house_function_and_theta_polynomials _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    rw [aeval_rename] at h
    exact h
  have hy : ∀ i, aeval ((e ∘ Sum.inl) ∘ Sum.inr) (S.ρ i) = 0 := fun i => by
    have h := house_zero_eq_zero_house_function_and_theta_polynomials _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    rw [aeval_rename] at h
    exact h
  obtain ⟨P, hP⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous hx
    ⟨o, ho, hunit false _ (Or.inl (Or.inr (Or.inl rfl)))⟩
  obtain ⟨Q, hQ⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous hy
    ⟨o', ho', hunit true _ (Or.inl (Or.inr (Or.inr rfl)))⟩
  obtain ⟨j, l, hjl⟩ := S.G.complete _ P Q _ _ hP hQ
  obtain ⟨h_compat_residue, h_nonvanishing_7, hz⟩ := (S.G.sound _ P Q _ _ hP hQ j l hjl).representative_satisfies_nonvanishing_condition
  apply hz
  have h := house_zero_eq_zero_house_function_and_theta_polynomials _ (Or.inr ⟨j, h_compat_residue, h_nonvanishing_7, rfl⟩)
  rw [aeval_rename] at h
  rw [Sum.elim_comp_inl_inr]
  exact h

theorem finite_set_witnesses_law_evaluation : ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) →
    ∀ (p q : S.G.pointed_stalk_hom S.E) x y, p.compatibility_condition_extension_data_boundedness x → q.compatibility_condition_extension_data_boundedness y → S.integral_unital_tuple O x → S.integral_unital_tuple O y →
      ∃ j, S.integral_unital_tuple O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  classical
  have hc : ∀ o o' : Fin (S.r + 1), ∃ (n : ℕ)
      (f g : Fin n → MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k),
      S.ω.Λ o = ∅ → S.ω.Λ o' = ∅ → (∀ i, g i ∈ ideal_of_evaluation_map S o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : S.ω.Λ o = ∅ ∧ S.ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k) ∈ Ideal.span (ideal_of_evaluation_map S o o') := by
        rw [ideal_span_is_top_ideal_generators_nonvanishing S h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  refine ⟨(Finset.univ.biUnion fun p : Fin (S.r + 1) × Fin (S.r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs.image (algebraMap S.k S.E)) ∪
    (Finset.univ.biUnion fun p : Fin S.G.n × Fin (S.r + 1) => (S.G.law p.1 p.2).coeffs.image (algebraMap S.k S.E)),
    fun O hT p q x y hp hq hx hy => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap S.k S.E t ∈ O := fun o o' i t ht =>
    hT _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ ht⟩⟩))
  have analyticity_hyp : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := fun j l t ht =>
    hT _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _,
      Finset.mem_image_of_mem _ ht⟩))
  obtain ⟨h_x_ne_zero, o, ho, hxo⟩ := hx
  obtain ⟨h_key_input, o', ho', hyo⟩ := hy
  obtain ⟨hg, hfg'⟩ := hfg o o' ho ho'
  have x_ne_zero_2 : x o ≠ 0 := fun h => by simp [h] at hxo
  have y_ne_zero : y o' ≠ 0 := fun h => by simp [h] at hyo
  set w : (Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool → S.E :=
    Sum.elim (Sum.elim x y) fun b => if b then (y o')⁻¹ else (x o)⁻¹ with hw
  have h_elim_mem : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [h_x_ne_zero, h_key_input]
  have h_w_bound : ∀ s, w s ∈ O := by
    rintro (s | (_ | _))
    · exact h_elim_mem s
    · rw [← O.valuation_le_one_iff]
      simp [hw, hxo]
    · rw [← O.valuation_le_one_iff]
      simp [hw, hyo]
  have hrel : ∀ q ∈ ideal_of_evaluation_map S o o', aeval w q = 0 ∨
      ∃ j h_compat_residue, S.ω.Λ h_compat_residue = ∅ ∧ aeval w q = aeval (Sum.elim x y) (S.G.law j h_compat_residue) := by
    rintro q (((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | ⟨j, h_compat_residue, h_nonvanishing_7, rfl⟩)
    · left
      rw [aeval_rename]
      exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing S.homogeneous hp i
    · left
      rw [aeval_rename]
      exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing S.homogeneous hq i
    · left
      rcases hq with rfl | rfl
      · simp [hw, x_ne_zero_2]
      · simp [hw, y_ne_zero]
    · exact Or.inr ⟨j, h_compat_residue, h_nonvanishing_7, by rw [aeval_rename]; rfl⟩
  obtain ⟨j, h_compat_residue, h_nonvanishing_7, hv1⟩ : ∃ j h_compat_residue, S.ω.Λ h_compat_residue = ∅ ∧
      1 ≤ O.valuation (aeval (Sum.elim x y) (S.G.law j h_compat_residue)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval w (f o o' i) * aeval w (g o o' i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases hrel _ (hg i) with h0 | ⟨j, h_compat_residue, h_nonvanishing_7, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
          (def_main_prop_9.aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ (hf o o' i) h_w_bound))).trans_lt (hno j h_compat_residue h_nonvanishing_7)
    have h1 := congrArg (aeval w) hfg'
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨j, fun l => def_main_prop_9.aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ (analyticity_hyp j l) h_elim_mem, h_compat_residue, h_nonvanishing_7,
    le_antisymm ((O.valuation_le_one_iff _).2 (def_main_prop_9.aeval_in_valuation_subring_mv_poly_coefficient_bounds O _ (analyticity_hyp j h_compat_residue) h_elim_mem)) hv1⟩

end finite_valuation_witness

theorem opaque_main_result_2 : finite_valuation_witness := by
  intro S
  classical
  obtain ⟨T, hT⟩ := finite_valuation_witness.finite_set_witnesses_law_evaluation S
  obtain ⟨orthogonal_pair_l, h_basic_proj, hz₀⟩ := (0 : S.G.pointed_stalk_hom S.k).2.2
  set z₀ := (0 : S.G.pointed_stalk_hom S.k).1.rep
  refine ⟨T ∪ (Finset.univ.biUnion fun p : Fin S.G.n × Fin (S.r + 1) =>
      (S.G.law p.1 p.2).coeffs.image (algebraMap S.k S.E)) ∪
    Finset.univ.image (fun l => algebraMap S.k S.E (z₀ l / z₀ orthogonal_pair_l)), fun O hO => ⟨fun j l α => ?_, ?_,
      hT O fun t ht => hO t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))⟩⟩
  · by_cases h : α ∈ (S.G.law j l).support
    · exact hO _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, l),
        Finset.mem_univ _, Finset.mem_image_of_mem _ (coeff_mem_coeffs _ (mem_support_iff.1 h))⟩)))
    · rw [notMem_support_iff.1 h, map_zero]
      exact O.zero_mem
  · have h := S.G.base_change_map_ideal_hom_spec S.homogeneous (Algebra.ofId S.k S.E) (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (0 : S.G.pointed_stalk_hom S.k))
    rw [map_zero] at h
    have hu : (algebraMap S.k S.E (z₀ orthogonal_pair_l))⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero _).2 hz₀)
    have boolean_component_weight : ∀ l, (algebraMap S.k S.E (z₀ orthogonal_pair_l))⁻¹ * algebraMap S.k S.E (z₀ l) =
        algebraMap S.k S.E (z₀ l / z₀ orthogonal_pair_l) := fun l => by
      rw [map_div₀, div_eq_inv_mul]
    refine ⟨_, h.smul hu, fun l => ?_, orthogonal_pair_l, h_basic_proj, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Algebra.ofId_apply]
      exact hO _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, (boolean_component_weight l).symm⟩))
    · have h1 : (algebraMap S.k S.E (z₀ orthogonal_pair_l))⁻¹ * algebraMap S.k S.E (z₀ orthogonal_pair_l) = 1 :=
        inv_mul_cancel₀ ((map_ne_zero _).2 hz₀)
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.ofId_apply]
      exact (congrArg O.valuation h1).trans (map_one _)

end valuation_height_bounds_4.derivation_height_main
