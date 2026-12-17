import Proofs.valuation_approximation_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V WithZero smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy
open scoped Classical

namespace finite_derivation_witness
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem finite_2 {Φ : presentation_data_field_extension_valuation} {d : Derivation K L L} (S : derivation_data_structure Φ d) (Δ : local_data_structure_discriminant_height_main K L) (g : ℕ) (x : place_type_measure_minkowski_constructions K L)
    (y : Fin m → place_type_measure_minkowski_constructions K L) (b : Set K) (h : Δ.bounded_support_step g x y b) (h' : tendsto_cubic_bound S x Δ.u b) :
    ∃ s : Finset K, ↑s ⊆ b ∧ ∀ b' : Set K, ↑s ⊆ b' → Δ.bounded_support_step g x y b' ∧ tendsto_cubic_bound S x Δ.u b' := by
  obtain ⟨i, a, hi⟩ := h'
  let t : Set K := ((Set.range fun i => x.ev (Δ.w i)) ∪
    Set.range fun p : Fin Δ.n × Fin Δ.n × Fin Δ.n => Δ.q p.1 p.2.1 p.2.2) ∪
    ((Set.range fun p : Set.Icc (2 * g) (4 * g + 1) × Fin m => (y p.2).ev (Δ.z p.1)) ∪
      Set.range fun j => x.ev (d Δ.u ^ Φ.k * S.B j / S.A i))
  have amf_construction : t.Finite := ((Set.finite_range _).union (Set.finite_range _)).union
    ((Set.finite_range _).union (Set.finite_range _))
  refine ⟨amf_construction.toFinset, ?_, fun b' hb => ?_⟩
  · rw [amf_construction.coe_toFinset]
    rintro _ ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [h.1 _, h.2.1 _ _ _, h.2.2 _ p.1.2 _, (hi p).2]
  · rw [amf_construction.coe_toFinset] at hb
    exact ⟨⟨fun i => hb (.inl (.inl ⟨i, rfl⟩)), fun i a a' => hb (.inl (.inr ⟨(i, a, a'), rfl⟩)),
      fun k hk j => hb (.inr (.inl ⟨(⟨k, hk⟩, j), rfl⟩))⟩, i, a, fun j => ⟨(hi j).1, hb (.inr (.inr ⟨j, rfl⟩))⟩⟩

end finite_derivation_witness

theorem existence_extension_with_hahn_embedding (h : prop_level_12) : valuation_approximation_hierarchy.abelian_data := by
  intro K L _ _ _ _ _ _ Φ d S m x y ap hg low
  have ex : ∀ W : ValuationSubring K, ∃ (Δ : local_data_structure_discriminant_height_main K L) (s : Finset K), Set.range (Rat.cast : ℚ → K) ⊆ W →
      Δ.good_function_structure_probabilistic_independence_bounds (genus_2 K L) x ∧ ↑s ⊆ (W : Set K) ∧
        ∀ b' : Set K, ↑s ⊆ b' → Δ.bounded_support_step (genus_2 K L) x y b' ∧ tendsto_cubic_bound S x Δ.u b' := fun W => by
    by_cases hW : Set.range (Rat.cast : ℚ → K) ⊆ W
    · obtain ⟨Δ, good, wi, implies_sieve_eventually⟩ := h.submodule_weight K L W (fun q => hW ⟨q, rfl⟩) Φ d S m x y ap hg low
      obtain ⟨s, hs⟩ := finite_derivation_witness.finite_2 S Δ _ x y _ wi implies_sieve_eventually
      exact ⟨Δ, s, fun _ => ⟨good, hs⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, ∅, fun c => (hW c).elim⟩
  choose Δ s hs using ex
  obtain ⟨T, hT, block_to_move_alt⟩ := (h.finite_cover_val_subring K).2 _ s fun W hW => (hs W hW).2.1
  refine ⟨T.image Δ, fun Δ' h' => ?_, fun W hW => ?_⟩
  · obtain ⟨W, w, rfl⟩ := Finset.mem_image.1 h'
    exact (hs W (hT W w)).1
  · obtain ⟨W', w, le⟩ := block_to_move_alt W (Set.range_subset_iff.2 hW)
    exact ⟨Δ W', Finset.mem_image_of_mem _ w, (hs W' (hT W' w)).2.2 _ le⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
