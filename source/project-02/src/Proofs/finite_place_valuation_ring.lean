import Proofs.hensel_dvr_implications

noncomputable section

open NumberField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

private theorem congruence_map_composition {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : step_function_structure_matrix_step_filtration_foundations R g) (φ : R →+* R') (ψ : R' →+* R'') : C.map (ψ.comp φ) = (C.map φ).map ψ := by
  simp only [step_function_structure_matrix_step_filtration_foundations.map]
  congr 1

private def finite_place_valuation_ring {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change w (-a) ≤ 1
    rw [map_neg_eq_map]
    exact ha

private theorem valuation_ring_unit_criterion {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : finite_place_valuation_ring w)
    (ha : w (a : F) = 1) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact zero_ne_one ha
  have hinv : (a : F)⁻¹ ∈ finite_place_valuation_ring w := by
    change w (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  have h : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact ⟨⟨a, ⟨_, hinv⟩, h, (mul_comm _ _).trans h⟩, rfl⟩

theorem prop_v_implies_implies_diophantine_approximation_main_7_2 : prop_v_implies_implies_diophantine_approximation_main_7_3 := by
  intro cells number_field_subalgebra_property_holds F _ _ g A hg hA
  obtain ⟨C, Φ, h_proportionality, -, hc_le_n, h_finrank_bound_6, hΦ, hAC, -⟩ := cells.subalgebra_normalization F g A hg hA
  set T : Set F := insert ((small g : F)⁻¹) ((fun p : ℕ × ℤ => C.c p.1 p.2) '' (full_index_range g : Set (ℕ × ℤ)))
    with hT
  set S : Subring F := Subring.closure T with hS
  have h_small_ne_zero : (small g : F) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have is_unit_iff_val_eq_one : IsUnit (small g : S) := by
    have hmem : (small g : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
    have h : (small g : S) * ⟨_, hmem⟩ = 1 := Subtype.ext (by simp [h_small_ne_zero])
    exact ⟨⟨_, ⟨_, hmem⟩, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hcoeff : ∀ j w, C.c j w ∈ S :=
    (cells.height_with_iff.generate F S g C hg is_unit_iff_val_eq_one h_proportionality).2 hc_le_n
      (fun p hp => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
  obtain ⟨C₀, h_evaluation_sum, h_eval_bound, -, -⟩ := (cells.height_with_iff.ring_span_char F g C h_proportionality).2.2.2.2.2.2 S S.subtype
    Subtype.val_injective (fun j w => ⟨⟨_, hcoeff j w⟩, rfl⟩)
  obtain ⟨r, δ, hδ⟩ := cells.h_good_reduction_data S g C₀ hg is_unit_iff_val_eq_one h_evaluation_sum
  obtain ⟨l, hl⟩ : ∃ l, ((δ l : S) : F) ≠ 0 := by
    let ρ := algebraMap F (AlgebraicClosure F)
    have hic : IsIntegrallyClosed (C.map ρ).ring := (h_finrank_bound_6 _ ρ).mp ⟨(), by simp⟩
    have h := hδ (AlgebraicClosure F) (ρ.comp S.subtype)
    rw [congruence_map_composition, h_eval_bound] at h
    obtain ⟨l, hl⟩ := h.mpr hic
    refine ⟨l, fun h0 => hl ?_⟩
    simp [h0]
  set Z : Set F := ({(small g : F), ((δ l : S) : F)} ∪
    (fun p : ℕ × ℤ => C.c p.1 p.2) '' (full_index_range g : Set (ℕ × ℤ))) \ {0} with morphism_evaluation_at_points
  have h_second_8 : Z.Finite :=
    ((Set.toFinite _).union ((full_index_range g).finite_toSet.image _)).subset Set.sdiff_subset
  refine (h_second_8.biUnion fun x hx => FinitePlace.hasFiniteMulSupport (K := F) hx.2).subset ?_
  intro w hw
  by_contra hout
  apply hw
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have house_one_le_one_house_function_and_theta_polynomials : ∀ x : F, x ≠ 0 → (x = (small g : F) ∨ x = ((δ l : S) : F) ∨
      x ∈ (fun p : ℕ × ℤ => C.c p.1 p.2) '' (full_index_range g : Set (ℕ × ℤ))) → w x = 1 := by
    intro x hx0 hx
    refine hout x ⟨?_, hx0⟩
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have w_small_g_eq_one : w (small g : F) = 1 := house_one_le_one_house_function_and_theta_polynomials _ h_small_ne_zero (Or.inl rfl)
  have house_eval_eq_one : w ((δ l : S) : F) = 1 := house_one_le_one_house_function_and_theta_polynomials _ hl (Or.inr (Or.inl rfl))
  have comap_witness : S ≤ finite_place_valuation_ring w := by
    rw [hS, Subring.closure_le]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · change w (small g : F)⁻¹ ≤ 1
      rw [map_inv₀, w_small_g_eq_one, inv_one]
    · change w (C.c p.1 p.2) ≤ 1
      by_cases h0 : C.c p.1 p.2 = 0
      · simp [h0]
      · exact (house_one_le_one_house_function_and_theta_polynomials _ h0 (Or.inr (Or.inr ⟨p, hp, rfl⟩))).le
  set ι := Subring.inclusion comap_witness with hι
  have hsub : (finite_place_valuation_ring w).subtype.comp ι = S.subtype := by
    ext x
    rfl
  have hD := (cells.height_with_iff.ring_span_char S g C₀ h_evaluation_sum).2.2.2.2.2.1 (finite_place_valuation_ring w) ι
  refine number_field_subalgebra_property_holds F g A w (finite_place_valuation_ring w) (C₀.map ι) 1 Φ hg (fun a => Iff.rfl) w_small_g_eq_one hD.1 ?_ hΦ ?_
  · intro L _ _ ρ
    constructor
    · intro _
      have h := hδ L (ρ.comp ι)
      rw [congruence_map_composition] at h
      refine h.mp ⟨l, ?_⟩
      exact (valuation_ring_unit_criterion w (ι (δ l)) house_eval_eq_one).map ρ |>.ne_zero
    · intro _
      exact ⟨(), by simp⟩
  · rw [← congruence_map_composition, hsub, h_eval_bound, hAC]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
