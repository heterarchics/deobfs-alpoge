import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace valuation_subring_comap_surjective

open height_bound_conjectures_2 KaehlerDifferential PiTensorProduct
open scoped LaurentSeries

theorem cast_succ_2 {K L : Type} [Field K] [Field L] (f : K →+* L) (W : ValuationSubring K) :
    ∃ O : ValuationSubring L, O.comap f = W := by
  obtain ⟨O, hle, hloc⟩ := (W.toLocalSubring.map f).exists_le_valuationSubring
  refine ⟨O, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxW
    have hinv : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hxW
    have hx0 : x ≠ 0 := by rintro rfl; exact hxW W.zero_mem
    let y : (W.toLocalSubring.map f).toSubring := ⟨f x⁻¹, Subring.mem_map.mpr ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := isUnit_iff_exists_inv.mpr
      ⟨⟨f x, hx⟩, Subtype.ext (by
        change f x⁻¹ * f x = 1
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (isUnit_of_map_unit _ y hu)
    obtain ⟨w, hw, hwz⟩ := Subring.mem_map.mp z.2
    have h1 : f (x⁻¹ * w) = f 1 := by
      rw [map_mul, hwz, map_one]
      exact congrArg Subtype.val hz
    have h2 : x = w := (inv_mul_eq_one₀ hx0).mp (f.injective h1)
    exact hxW (h2 ▸ hw)
  · intro hx
    exact hle (Subring.mem_map.mpr ⟨x, hx, rfl⟩)

end valuation_subring_comap_surjective

theorem valuation_subring_comap_surjective : prop_a_f_g_i := by
  intro b powers chain F K _ _ _ _ hK j t m hz ht hm v s
  have : PerfectField F := PerfectField.ofCharZero
  have h_prob : transcendental_extension_field_extension_valuation F K := hK.1
  have : FiniteDimensional (IntermediateField.adjoin F ({t} : Set K)) K :=
    (b.conjecture_main_props F K h_prob).1 t ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero (IntermediateField.adjoin F ({t} : Set K)) :=
    RingHom.charZero (algebraMap (IntermediateField.adjoin F ({t} : Set K)) K)
  have hsep : transcendental_separable_field_extension_valuation F t := ⟨ht, Algebra.IsSeparable.of_integral _ _⟩
  obtain ⟨hbij, H_product_rule⟩ := powers F K h_prob t m hsep
  have hD := (b.conjecture_main_props F K h_prob).2.2 t hsep
  obtain ⟨h_diff_det, hch⟩ := chain F K hK j t m hz ht hm
  choose d hd using fun u : K => hD.2 (KaehlerDifferential.D F K u)
  have cross_product_proportionality : ∀ c u : K, s • omega_tprod F m (KaehlerDifferential.D F K t) =
      c • omega_tprod F m (u⁻¹ • KaehlerDifferential.D F K u) ↔ s = c * (u⁻¹ * d u) ^ m := by
    intro c u
    have e1 : u⁻¹ • KaehlerDifferential.D F K u = (u⁻¹ * d u) • KaehlerDifferential.D F K t := by
      rw [← hd u, smul_smul]
    have e2 : omega_tprod F m ((u⁻¹ * d u) • KaehlerDifferential.D F K t) =
        (u⁻¹ * d u) ^ m • omega_tprod F m (KaehlerDifferential.D F K t) := by
      have := H_product_rule fun _ => u⁻¹ * d u
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact this
    rw [e1, e2, smul_smul]
    exact hbij.1.eq_iff
  have graded_eigenvector_fixed : ∀ u : K, j (u⁻¹ * d u) * LaurentSeries.derivative F (j t) =
      LaurentSeries.derivative F (j u) / j u := by
    intro u
    rw [(hch u (d u)).mp (hd u).symm, map_mul, map_inv₀, div_eq_inv_mul, mul_assoc]
  obtain ⟨g, hg⟩ : ∃ g, height_bound_conjectures_2.transcendental_growth_condition F K g := ⟨_, ((b.field_valuation_2 F K).1 _).2 ⟨hK, rfl⟩⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ u : K, j u ∈ Subfield.closure (height_bound_conjectures_2.valuation_adjoin_subalgebra j : Set (LaurentSeries F)) := by
    intro u
    obtain ⟨c, hc0, hc, hcu⟩ := (b.cardinality_delta_norm_bounds F K g j hg hz).2.2 u
    have h1 : j c ∈ height_bound_conjectures_2.valuation_adjoin_subalgebra j := ((b.main_hypotheses_bundle F K g j hg hz).1 _).2 ⟨c, hc, rfl⟩
    have h2 : j (c * u) ∈ height_bound_conjectures_2.valuation_adjoin_subalgebra j :=
      ((b.main_hypotheses_bundle F K g j hg hz).1 _).2 ⟨_, hcu, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j u = j (c * u) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have hrange : ∀ y ∈ Subfield.closure (height_bound_conjectures_2.valuation_adjoin_subalgebra j : Set (LaurentSeries F)),
      ∃ u, j u = y := by
    have hsub : (height_bound_conjectures_2.valuation_adjoin_subalgebra j : Set (LaurentSeries F)) ⊆
        (j : K →+* (LaurentSeries F)).fieldRange := by
      have hle : height_bound_conjectures_2.valuation_adjoin_subalgebra j ≤ j.range :=
        Algebra.adjoin_le (by rintro _ ⟨f, -, rfl⟩; exact ⟨f, rfl⟩)
      intro y hy
      obtain ⟨u, rfl⟩ := hle hy
      exact ⟨u, rfl⟩
    intro y hy
    exact (Subfield.closure_le.mpr hsub) hy
  have hjs : ∀ a : F,
      (j : K →+* (LaurentSeries F)) (algebraMap F K a) = algebraMap F (LaurentSeries F) a :=
    fun a => j.commutes a
  constructor
  · intro hI W hW
    obtain ⟨O, hO⟩ := valuation_subring_comap_surjective.cast_succ_2 (j : K →+* (LaurentSeries F)) W
    have h_open_prop : ∀ a, algebraMap F (LaurentSeries F) a ∈ O ↔ v a ≤ 1 := by
      intro a
      rw [← hW a, ← hO, ValuationSubring.mem_comap, hjs]
    obtain ⟨y, hy, hle⟩ := hI O h_open_prop
    obtain ⟨u, rfl⟩ := hrange y hy
    rw [← map_pow O.valuation, ValuationSubring.valuation_le_iff, ← graded_eigenvector_fixed] at hle
    obtain ⟨a, ha⟩ := hle
    have h_sum_le_height : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ h_diff_det
    have hsa : j s = a * j (u⁻¹ * d u) ^ m := by
      apply mul_right_cancel₀ h_sum_le_height
      rw [← ha, mul_pow, mul_assoc]
    by_cases hl : u⁻¹ * d u = 0
    · refine ⟨0, W.zero_mem, u, ?_⟩
      rw [cross_product_proportionality, zero_mul]
      rw [hl, map_zero, zero_pow hm.ne', mul_zero] at hsa
      exact (map_eq_zero j).mp hsa
    · refine ⟨s / (u⁻¹ * d u) ^ m, ?_, u, ?_⟩
      · rw [← hO, ValuationSubring.mem_comap]
        have hjl : j (u⁻¹ * d u) ^ m ≠ 0 := pow_ne_zero _ ((map_ne_zero j).mpr hl)
        have : (j : K →+* (LaurentSeries F)) (s / (u⁻¹ * d u) ^ m) = a := by
          change j (s / (u⁻¹ * d u) ^ m) = a
          rw [map_div₀, map_pow, hsa]
          exact mul_div_cancel_right₀ _ hjl
        rw [this]
        exact a.2
      · rw [cross_product_proportionality]
        exact (div_mul_cancel₀ s (pow_ne_zero _ hl)).symm
  · intro hL O hO
    have hW : ∀ a, algebraMap F K a ∈ O.comap (j : K →+* (LaurentSeries F)) ↔ v a ≤ 1 := by
      intro a
      rw [ValuationSubring.mem_comap, hjs]
      exact hO a
    obtain ⟨c, hc, u, he⟩ := hL _ hW
    rw [cross_product_proportionality] at he
    refine ⟨j u, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat u, ?_⟩
    have : j s * LaurentSeries.derivative F (j t) ^ m =
        j c * (LaurentSeries.derivative F (j u) / j u) ^ m := by
      rw [he, ← graded_eigenvector_fixed, map_mul, map_pow, mul_pow]
      ring
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr
      (ValuationSubring.mem_comap.mp hc))

end bounded_height_framework.smooth_proper_integral_curve
