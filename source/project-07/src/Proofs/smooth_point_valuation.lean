module
public import Proofs.bivariate_root_counting

@[expose] public section

noncomputable section

namespace bounded_height_framework.valuation_transcendence_main

open NumberField Module Polynomial valuation_height_bounds_4.heights_valuations_kahler

namespace main_conjecture_chain_two_height_bound_conjecture_chain_3

theorem approximation_uniqueness_approximation_smooth_points {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring K}
    (hO : O ∈ upper_range_set F K) {x : K} {a a' : F} (ha : O.valuation (x - algebraMap F K a) < 1)
    (ha' : O.valuation (x - algebraMap F K a') < 1) : a = a' := by
  by_contra kernel_nonzero
  have hc : a' - a ≠ 0 := sub_ne_zero.2 (Ne.symm kernel_nonzero)
  have h1 : O.valuation (algebraMap F K (a' - a)) < 1 := by
    have e : algebraMap F K (a' - a) = (x - algebraMap F K a) - (x - algebraMap F K a') := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha ha')
  have h2 : O.valuation (algebraMap F K (a' - a)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hO.1 _)
  have h3 : algebraMap F K (a' - a) * algebraMap F K (a' - a)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have h4 : O.valuation (algebraMap F K (a' - a) * algebraMap F K (a' - a)⁻¹) < 1 := by
    rw [Valuation.map_mul]
    exact mul_lt_one_of_lt_of_le h1 h2
  rw [h3, Valuation.map_one] at h4
  exact lt_irrefl _ h4

theorem smooth_point_count_bound (hS : bivariate_polynomial_divisibility) {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} (hC : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) (hM : valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y) (hP : G.IsPrimitive) :
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0}.encard ≤ (upper_range_set F K).encard := by
  set S := {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0}
  have hx : ∀ p ∈ S, ∃ O ∈ upper_range_set F K, t ∈ O ∧ y ∈ O ∧ O.valuation (t - algebraMap F K p.1) < 1 ∧
      O.valuation (y - algebraMap F K p.2) < 1 := fun p hp => hS F K G t y hC hM hP p.1 p.2 hp.1 hp.2
  choose! f hf using hx
  have hinj : Set.InjOn f S := by
    intro p hp q hq hpq
    obtain ⟨hO, -, -, existence_special_eigenvector, hpy⟩ := hf p hp
    obtain ⟨-, -, -, hqt, hq_mem⟩ := hf q hq
    rw [hpq] at hO existence_special_eigenvector hpy
    exact Prod.ext (approximation_uniqueness_approximation_smooth_points hO existence_special_eigenvector hqt) (approximation_uniqueness_approximation_smooth_points hO hpy hq_mem)
  calc S.encard = (f '' S).encard := hinj.encard_image.symm
    _ ≤ (upper_range_set F K).encard := Set.encard_le_encard (Set.image_subset_iff.2 fun p hp => (hf p hp).1)

end main_conjecture_chain_two_height_bound_conjecture_chain_3

theorem main_result_45 : main_conjecture_chain_two_height_bound_conjecture_chain_3 := by
  intro hU hG hS hF n d
  obtain ⟨γ, hγ⟩ := hG n
  have hb : ∀ g : ℕ, ∃ b : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = g → (upper_range_set F K).encard ≤ b := fun g =>
    if h : 2 ≤ g then (hU g h d).imp fun _ hB _ => hB else ⟨0, fun h' => absurd h' h⟩
  choose b hb using hb
  refine ⟨(Finset.Icc 2 γ).sup b + n ^ 2 * (2 * n - 1), fun F _ _ hd K _ _ G t y hC hg hM hD hP => ?_⟩
  have h_cone_admissibility : (upper_range_set F K).encard ≤ ((Finset.Icc 2 γ).sup b : ℕ) :=
    (hb _ hg F hd K hC rfl).trans
      (by exact_mod_cast Finset.le_sup (f := b) (Finset.mem_Icc.2 ⟨hg, hγ F K G t y hC hM hD⟩))
  calc {p : F × F | G.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 ≠ 0} ∪
          {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative G).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ ((Finset.Icc 2 γ).sup b : ℕ) + n ^ 2 * (2 * n - 1) :=
        add_le_add ((main_conjecture_chain_two_height_bound_conjecture_chain_3.smooth_point_count_bound hS hC hM hP).trans h_cone_admissibility) (hF F K G t y n hM hD hP)
    _ = _ := by push_cast; rfl

end bounded_height_framework.valuation_transcendence_main
