import Proofs.k_data_frame_bundle
import Proofs.dvr_uniformizer_order

noncomputable section

open Matrix IntermediateField Set derivation_approximation_framework transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

namespace ideal_saturation_main_theorems.K

open dvr_uniformizer_order in
theorem induction_scheme_main_implication : k_data_bundle_structure → atlas_data → rational_cone_dichotomy → extension_of_nonarchimedean_valuation → Germ → extension_to_larger_index := by
  intro o gcd_variant_eq_1 derivation_int_unique property_N block_map k E _ _ _ _ n q z D y μ a orbit_action l x al
  obtain ⟨𝒜, h1, h2, h3, h4⟩ := gcd_variant_eq_1 k E n q z D y μ a orbit_action
  choose u i hd using fun p : 𝒜 => h1 p.1 p.2
  have proper_subgroup_existence : ∀ {S : ValuationSubring E → Prop}, {O ∈ 𝒜 | S O}.Finite → {p : 𝒜 | S p.1}.Finite := fun h =>
    (h.preimage Subtype.val_injective.injOn).subset fun p hp => ⟨p.2, hp⟩
  have hf : ∀ f, {p : 𝒜 | f ∉ p.1}.Finite := fun f => proper_subgroup_existence (h2 f)
  have fa : ∀ {m : ℕ} (y : Fin m → E), {p : 𝒜 | ¬ ∀ j, y j ∈ p.1}.Finite := fun y =>
    (finite_iUnion fun j => hf (y j)).subset fun p hp => by simpa using hp
  obtain ⟨ord, t, Γ, H, K, ho, ht', hΓ, hH, hK, H0, un, sc_iterate_predicate⟩ := subtype_structure_instance o.main_result_6_2 o.valuation_extension_property_instance o.height_function_diameter_properties_from_analyticity o.tag_of a (fun p : 𝒜 => p.1) u i hd hf (proper_subgroup_existence h3)
    (fun p => μ p.1) ((fa y).subset fun p hp hn => hp (orbit_action.2.1 _ hn)) x al
  rcases derivation_int_unique 𝒜 Γ H K H0 un with ⟨N, theta_nonvanishing_bound, γ, m, le⟩ | ⟨w, kronecker_delta_index, h_in_add_closure, default_weight_vector, wK⟩
  · obtain ⟨g, g_at_base, hg⟩ := sc_iterate_predicate N γ m le
    exact .inl ⟨N, theta_nonvanishing_bound, g, g_at_base, sigma_tendsto_at_top fun j => h4 N _ fun O hO π hπ => hg j ⟨O, hO⟩ π hπ⟩
  refine .inr ?_
  have adjugate_times_eval := fun p : 𝒜 => o.valuation_extension_property_instance k E a.fg _ p.1 (u p) (i p) (hd p).1
  choose v nonarchimedean_valuation_sum_bound hπ ratio_le_sum_cross using fun p : {p : 𝒜 // 0 < w p} =>
    property_N E (AlgebraicClosure E) p.1.1 (u p.1 (i p.1)) (w p.1) (adjugate_times_eval p.1).1.1 (hd p.1).2 p.2
  choose F ξ hg using fun p : {p : 𝒜 // 0 < w p} =>
    block_map k E (AlgebraicClosure E) n (μ p.1.1) p.1.1 (u p.1) (i p.1) (v p) a.fg (hd p.1).1 (hd p.1).2 (nonarchimedean_valuation_sum_bound p) (ratio_le_sum_cross p)
  have le_of_eq_translate : ∀ p, ∀ b ∈ p.1.1, v p (algebraMap E (AlgebraicClosure E) b) ≤ 1 := fun p b hb => by
    have := (ratio_le_sum_cross p b 1).2 (by rw [map_one]; exact (p.1.1.valuation_le_one_iff _).2 hb)
    rwa [map_one, map_one] at this
  have h_fg_submodule : ∀ {S : 𝒜 → Prop}, {p | S p}.Finite → {p : {p : 𝒜 // 0 < w p} | S p.1}.Finite := fun h =>
    h.preimage Subtype.val_injective.injOn
  let A : adelic_data E (AlgebraicClosure E) :=
    { P := {p : 𝒜 // 0 < w p}
      e := fun _ => algebraMap E _
      v := v
      nonarchimedean_valuation_sum_bound := nonarchimedean_valuation_sum_bound
      nat := fun p c c0 => by
        have h_obtained_3 : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0
        have e : p.1.1.valuation (algebraMap k E c) = p.1.1.valuation 1 := by
          rw [map_one]
          exact val_phi_one ((map_ne_zero _).2 h_obtained_3) ((adjugate_times_eval p.1).1.2 _) (by rw [← map_inv₀]; exact (adjugate_times_eval p.1).1.2 _)
        have := le_antisymm ((ratio_le_sum_cross p _ _).2 e.le) ((ratio_le_sum_cross p _ _).2 e.ge)
        rwa [map_natCast, map_natCast, map_one, map_one] at this
      fin := fun b => (h_fg_submodule (hf b)).subset fun p hp hb => absurd (le_of_eq_translate p b hb) (not_le.2 hp)
      prod := fun b index_three => by
        obtain ⟨γ, m, hγ⟩ := hΓ b index_three
        have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (v p (algebraMap E (AlgebraicClosure E) b)) = -(w p.1 * γ p.1) := fun p => by
          rw [(ho p.1).approx_log (hπ p) (ratio_le_sum_cross p) index_three, hγ, Rat.cast_intCast]
        rw [finsum_congr e, finsum_neg_distrib, height_correction_sum w kronecker_delta_index, h_in_add_closure γ m, neg_zero] }
  let X : admissible_cover_structure k (AlgebraicClosure E) n μ := ⟨A, fun p => p.1.1, F, ξ, fun _ => rfl, hg⟩
  have dl : ∀ p : {p : 𝒜 // 0 < w p}, (X.co z p).det ≠ 0 ∧ Real.log (v p (X.co z p).det) = -(w p.1 * K p.1) := fun p => by
    obtain ⟨u', i', D', s, d', h', a', hA, -, hs⟩ := (hg p).frame
    have := matrix_det_ring_hom o.main_result_6_2 o.valuation_extension_property_instance o.height_function_diameter_properties_from_analyticity a (hd p.1).1 (ho p.1) (hπ p) (ratio_le_sum_cross p) d' h' a' (A := X.co z p) (fun j b => hA j (z b)) hs
    refine ⟨this.1, this.2.trans ?_⟩
    rw [hK]; push_cast; rfl
  refine ⟨X, ⟨fun p => (dl p).1, (h_fg_submodule ((fa z).union K.support.finite_toSet)).subset fun p hp => ?_⟩, ?_, ?_⟩
  · by_contra hn
    have n1 : ∀ j, z j ∈ p.1.1 := not_not.1 fun h => hn (.inl h)
    have real_combined_power_bound : K p.1 = 0 := Finsupp.notMem_support_iff.1 fun h => hn (.inr h)
    refine hp ⟨fun j b => ((hg p).keep j _ ((hg p).sub (z b))).2 (le_of_eq_translate p _ (n1 b)), ?_⟩
    have e := (dl p).2
    rw [real_combined_power_bound, Rat.cast_zero, mul_zero, neg_zero] at e
    exact Real.eq_one_of_pos_of_log_eq_zero ((v p).pos (dl p).1) e
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (⨆ j, v p (algebraMap E (AlgebraicClosure E) (derivation_frame_existence.one_2 x j))) = w p.1 * H p.1 :=
      fun p => by
        rw [sup_valuation_equals_max_selected (ht' p.1) (ratio_le_sum_cross p), (ho p.1).approx_log (hπ p) (ratio_le_sum_cross p) (height_attaining_element_nonzero (ht' p.1)), hH]
        push_cast; ring
    exact (finsum_congr e).trans ((height_correction_sum w kronecker_delta_index H).trans default_weight_vector)
  · have e : ∀ p : {p : 𝒜 // 0 < w p}, Real.log (hermitian_norm (v p) (X.co z p * (1 : Matrix (Fin n) (Fin n) E).map
        (algebraMap E (AlgebraicClosure E)))) = -(w p.1 * K p.1) := fun p => by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        ((o.loc _ (Fin n) (Fin n) Unit (v p) (nonarchimedean_valuation_sum_bound p)).1 1 (X.co z p) 1).2.2.2 id (fun j hj => absurd ⟨j, rfl⟩ hj), submatrix_id_id]
      exact (dl p).2
    refine le_trans (le_of_eq ?_) wK
    refine (congrArg Neg.neg (finsum_congr e)).trans ?_
    rw [finsum_neg_distrib, neg_neg, height_correction_sum w kronecker_delta_index]

end ideal_saturation_main_theorems.K
