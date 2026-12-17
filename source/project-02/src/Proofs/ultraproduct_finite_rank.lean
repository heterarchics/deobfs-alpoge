import Proofs.ultraproduct_valuation_torsion

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module Filter WithZero
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data ultraproduct_valuation_hierarchy
open scoped Classical

namespace ultraproduct_finite_rank

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}
  {M : IntermediateField K Ω}

theorem ultraproduct_finite_rank_2 (he : ultraproduct_ring_homomorphism 𝒰 e) (hl : ultraproduct_ring_homomorphism 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) (V : ∀ k, Submodule (E k) (L k))
    [∀ k, FiniteDimensional (E k) (V k)] {r : ℕ} (hr : ∀ k, finrank (E k) (V k) = r) (U : Submodule K M)
    (hM : ∀ w, (∀ k, w k ∈ V k) → ℓ w ∈ M) (hU : ∀ (z : M) w, z = ℓ w → (z ∈ U ↔ ∀ᶠ k in 𝒰, w k ∈ V k)) :
    finrank K U = r := by
  have b : ∀ k, Basis (Fin r) (E k) (V k) := fun k => finBasisOfFinrankEq _ _ (hr k)
  let v : Fin r → M := fun i => ⟨ℓ fun k => b k i, hM _ fun k => (b k i).2⟩
  have sum : ∀ c : Fin r → ∀ k, E k, ((∑ i, e (c i) • v i : M) : Ω) = ℓ fun k => (∑ i, c i k • b k i : V k) :=
    fun c => by
      have : (fun k => ((∑ i, c i k • b k i : V k) : L k)) =
          ∑ i, (fun k => algebraMap (E k) (L k) (c i k)) * fun k => (b k i : L k) := by
        funext k
        simp [Algebra.smul_def]
      rw [this, map_sum, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hc, ← Algebra.smul_def]
      rfl
  have li : LinearIndependent K v := Fintype.linearIndependent_iff.2 fun a ha i => by
    choose c hc' using fun i => he.1 (a i)
    have := sum c
    simp only [hc', ha] at this
    rw [← hc', he.2]
    exact ((hl.2 _).1 this.symm).mono fun k d =>
      Fintype.linearIndependent_iff.1 (b k).linearIndependent (fun i => c i k) (Subtype.ext d) i
  have sp : Submodule.span K (Set.range v) = U := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_
    · rintro _ ⟨i, rfl⟩
      exact (hU _ _ rfl).2 (.of_forall fun k => (b k i).2)
    · obtain ⟨w, hw⟩ := hl.1 z
      have ex : ∀ k, ∃ c : Fin r → E k, w k ∈ V k → ((∑ i, c i • b k i : V k) : L k) = w k := fun k => by
        by_cases d : w k ∈ V k
        · exact ⟨(b k).repr ⟨_, d⟩, fun _ => by rw [(b k).sum_repr]⟩
        · exact ⟨0, fun a => (d a).elim⟩
      choose c hc' using ex
      refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => e fun k => c k i, Subtype.ext ?_⟩
      rw [sum fun i k => c k i, ← hw, ultraproduct_reduction_compatibility.map_eq_iff_x hl]
      exact ((hU z w hw.symm).1 hz).mono hc'
  rw [← sp, finrank_span_eq_card li, Fintype.card_fin]

end ultraproduct_finite_rank

theorem implies_property_valuation_approximation_hierarchy_2 (h : prop_level_15) : valuation_approximation_hierarchy.core_degree_constancy := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc _ _ _ _ g hg M π hM hπ
  have := hM.fn
  have P : ∀ k, place_type_measure_minkowski_constructions (E k) (L k) := fun k => Classical.arbitrary _
  obtain ⟨n, n1, shift_two_2⟩ : ∃ n, 2 * g ≤ n ∧ 2 * genus_2 K M ≤ n := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have a : bounded_dimension (n • scaled_y0 (π P)) = n + 1 - g := ultraproduct_finite_rank.ultraproduct_finite_rank_2 he hl hc (fun k => bounded_element_submodule (n • scaled_y0 (P k)))
    (fun k => by
      have d : (n • scaled_y0 (P k)).degree = n := by simp
      have := (h.construct_jacket_instance (E k) (L k)).1 (n • scaled_y0 (P k)) (by rw [hg]; omega)
      rw [hg, bounded_dimension] at this
      omega) _ (fun _ => ultraproduct_valuation_torsion.ultraproduct_integral_element_membership hM) fun z w => hπ.pole P z w n
  have d : (n • scaled_y0 (π P)).degree = n := by simp
  have := (h.construct_jacket_instance K M).1 (n • scaled_y0 (π P)) (by omega)
  omega

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
