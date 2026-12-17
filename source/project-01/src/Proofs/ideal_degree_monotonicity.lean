module
public import Proofs.nonvanishing_height_scheme
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype

private theorem ideal_condition_monotone_in_degree {σ : Type} {g g' : ℕ} (h : g ≤ g') {I : Ideal (MvPolynomial σ ℤ)}
    (hI : bounded_integral_presentation.bounded_generation g I) : bounded_integral_presentation.bounded_generation g' I := by
  obtain ⟨f, hf, h_deformation⟩ := hI
  refine ⟨fun j => if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < g
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, (bounded_poly_closure_properties_holds σ σ g g' _ 0).1 h (hf _).2⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [bounded_height_number_field_conditions]⟩
  · obtain ⟨a, ha⟩ := h_deformation F hF
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
    have hle : Ideal.span (Set.range f) ≤ Ideal.span (Set.range fun j : Fin g' =>
        if hj : (j : ℕ) < g then f ⟨j, hj⟩ else 0) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j, j.2.trans_le h⟩, ?_⟩
      simp [j.2]
    refine ⟨a, ?_⟩
    have : Nat.factorial g' ^ a • F = ((q ^ a : ℕ) : MvPolynomial σ ℤ) * (Nat.factorial g ^ a • F) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, hq, mul_pow]
      push_cast
      ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (hle ha)

public theorem lift_preserves_scheme_decomposition : lift_preserves_admissible_structure_main_existence_3 := by
  classical
  intro G G' hG g M s T R U hL hT hR hU
  have h := hG.1
  obtain ⟨_, _, _, _, -, hι, -⟩ := hT.sized
  have card_sum_bound_2 : card (T.cone.θ ⊕ T.cone.η) + card (derivation_rank_kernel_structure g M) ≤ s := by
    simpa only [Fintype.card_sum] using hι
  have hΦ : card T.cone.Φ ≤ s := by
    rw [Fintype.card_congr T.phi_equiv_frame]
    have := hT.level
    omega
  have hgs : g ≤ s := by
    have := hT.level
    omega
  have hE : card (even_indexed_pair_type g M) ≤ card (derivation_rank_kernel_structure g M) := Fintype.card_subtype_le _
  have hk : T.cone.k₁ ≤ s * s + 3 * s + 3 := by
    rw [T.k₁_eq, dimension_formula_g]
    have h1 := Nat.div_le_self (g * (g + 1)) 2
    have h2 : g * (g + 1) ≤ s * s + s := by nlinarith
    linarith
  have h1 : s ≤ G^[2] s := h.iterate_G_ge_b 2 s
  have hsG : s ≤ G' s := hG.le h1 (by norm_num)
  have hsq : (s + 3) * (s + 3) ≤ G' s := hG.le (h.valuation_mul_mono (h.iterate_G_sum_bound 3 s) (h.iterate_G_sum_bound 3 s)) (by norm_num)
  have hss : s + s * s ≤ G' s := hG.le (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up h1 (by norm_num)) (h.valuation_mul_mono h1 h1)) (by norm_num)
  have mono : ∀ {σ : Type} {P : MvPolynomial σ ℤ} {t : ℕ}, t ≤ G' s → bounded_height_number_field_conditions t P → bounded_height_number_field_conditions (G' s) P :=
    fun {σ} {P} {t} ht hP => (bounded_poly_closure_properties_holds σ σ t (G' s) P 0).1 ht hP
  refine ⟨?_, ⟨fun f => mono hsG (hT.triple_from_pair.1 f), fun E => mono hsG (hT.triple_from_pair.2.1 _), fun a e e' c => ?_,
    fun α => mono hsG (hU α).1⟩, ?_, fun y => ?_⟩
  · show card (T.cone.θ ⊕ T.cone.η) + card T.cone.Φ + card (even_indexed_pair_type g M) + g + T.cone.k₁ ≤ G' s
    nlinarith
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA, -⟩ :=
      bounded_poly_closure_properties_holds (Option (derivation_rank_kernel_structure g M)) (T.cone.θ ⊕ T.cone.η) s s (R (T.theta_equiv a) e e' (T.theta_equiv c)) 0
    obtain ⟨-, -, hX, -⟩ := bounded_poly_closure_properties_holds (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s 0 0
    refine mono hss (hA ((hR (T.theta_equiv a) e e').1 (T.theta_equiv c)).1 _ fun o => ?_)
    cases o with
    | none => exact hT.triple_from_pair.2.2.2
    | some b => exact (bounded_poly_closure_properties_holds (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) 1 s (X (Sum.inl (T.theta_equiv.symm b))) 0).1 (by have := hL.1; omega) (hX _)
  · obtain ⟨f, hf, h_t_mem_invariant, -⟩ := hT.lift_coefficient_tuple
    exact ideal_condition_monotone_in_degree hsG ⟨f, fun j => ⟨(hf j).1, (hf j).2.1⟩, h_t_mem_invariant⟩
  · obtain ⟨f, hf, -, hint, -⟩ := hT.lift_coefficient_tuple
    obtain ⟨q, hq, hqb, hmem⟩ := hint y
    refine ⟨q, hq, ⟨hqb.1.trans hsG, fun k => mono hsG (hqb.2 k)⟩, Ideal.span_le.2 ?_ hmem⟩
    rintro _ ⟨j, rfl⟩
    exact (hf j).1

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
