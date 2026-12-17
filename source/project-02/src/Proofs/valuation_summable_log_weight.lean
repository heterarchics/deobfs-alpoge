import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace summable_log_weighted

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem nonempty_prop_monotone {p q : ring_hom_data L t → Prop} (hp : generic_valuation_property p) (h : ∀ b, p b → q b) : generic_valuation_property q := by
  obtain ⟨a, ha, hp⟩ := hp
  exact ⟨a, ha, fun b hb => h b (hp b hb)⟩

theorem finite_conjunction_preserves_condition (hM : integral_valuation_structure L t) {ι : Type} (s : Finset ι) (p : ι → ring_hom_data L t → Prop)
    (hp : ∀ i, generic_valuation_property (p i)) : generic_valuation_property fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    refine nonempty_prop_monotone (hM.both _ _ (hp j) ih) fun b hb i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hb.1
    · exact hb.2 i hi

theorem sum_single_eq_self {r : ℕ} (a : Fin r → Ω) : ∑ i, a i • (Pi.single i 1 : Fin r → Ω) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem valuation_dot_product_bound {r : ℕ} (b : Valuation Ω ℝ≥0) (κ v : Fin r → Ω) (hκ : ∀ i, b (κ i) ≤ 1)
    (frame_derivative_formula : ∀ i, b (v i) ≤ 1) : b (κ ⬝ᵥ v) ≤ 1 := by
  unfold dotProduct
  refine b.map_sum_le fun i _ => ?_
  rw [map_mul]
  exact mul_le_one' (hκ i) (frame_derivative_formula i)

end summable_log_weighted

open summable_log_weighted in
theorem extended_scheme_implies_summable_log_weight : scheme_structure_implies_summable_log_weighted := by
  intro k L Ω _ _ _ t hB r ν hν κ hκ
  have hM := k.combined_axioms.mean L Ω t hB
  have hD := k.combined_axioms.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  set e : Fin r → Fin r → Ω := fun i => Pi.single i 1 with he
  have hbe : (⇑(Pi.basisFun Ω (Fin r)) : Fin r → Fin r → Ω) = e := funext fun i => Pi.basisFun_apply Ω (Fin r) i
  have h_deformation : Submodule.span Ω (Set.range e) = ⊤ := hbe ▸ (Pi.basisFun Ω (Fin r)).span_eq
  have hli : LinearIndependent Ω e := hbe ▸ (Pi.basisFun Ω (Fin r)).linearIndependent
  obtain ⟨-, -, ⟨N, hN⟩, h_witness_3⟩ := hD.basis ν r e (h_deformation ▸ hν) hli
  obtain ⟨N', hNN', level_bound_prop, -⟩ := hM.level N (Finset.univ.image κ)
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => hB.trans (h ▸ isAlgebraic_zero)
  have hA : generic_valuation_property fun b : ring_hom_data L t => orthogonal_basis b.1 (ν b) e ∧ b.1 t = 1 ∧ ∀ i ∈ Finset.univ, b.1 (κ i) ≤ 1 := by
    refine hM.both _ _ h_witness_3 (hM.both _ _ ⟨t, height_of_finite_family_nonneg, fun b hb => hb⟩ (finite_conjunction_preserves_condition hM _ _ fun i => ?_))
    by_cases hi : κ i = 0
    · exact ⟨1, one_ne_zero, fun b _ => by simp [hi]⟩
    · exact ⟨κ i, hi, fun b hb => hb.le⟩
  obtain ⟨s, hs⟩ := hM.finite N' _ hA
  choose c hc using hκ
  refine ⟨insert 0 (s.image c), fun b => ?_⟩
  rcases hs b with ⟨hon, ht, hk⟩ | ⟨b', hb', h_c_prime_3⟩
  · refine ⟨0, Finset.mem_insert_self _ _, fun v frame_derivative_formula => ?_⟩
    have hv' : ∀ i, b.1 (v i) ≤ 1 := by
      rw [← sum_single_eq_self v, hon v] at frame_derivative_formula
      exact fun i => Finset.sup_le_iff.1 frame_derivative_formula i (Finset.mem_univ i)
    rw [map_zero, sub_zero, map_mul, ht, mul_one]
    exact valuation_dot_product_bound b.1 κ v (fun i => hk i (Finset.mem_univ i)) hv'
  · refine ⟨c b', Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'), fun v frame_derivative_formula => ?_⟩
    obtain ⟨γ, hγ⟩ := hM.conj N' b' b fun a ha => (h_c_prime_3 a ha).symm
    have hfix : ∀ x ∈ N'.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
    let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hNN' x.2⟩ }
    have hR := hN γ₀ b' b hγ v
    rw [sum_single_eq_self] at hR
    have scaled_norm_sq_le : ν b' (fun i => γ (v i)) ≤ 1 := by
      have : (∑ i, γ₀ (v i) • e i) = fun i => γ (v i) := sum_single_eq_self (fun i => γ (v i))
      rw [← this, ← hR]
      exact frame_derivative_formula
    have key := hc b' (fun i => γ (v i)) scaled_norm_sq_le
    have applied_result : t ∈ N'.1 := by
      simpa using N'.1.algebraMap_mem (⟨t, mem_adjoin_simple_self L t⟩ : L⟮t⟯)
    have pow_le_house_pow : algebraMap L Ω (c b') ∈ N'.1 := by
      have := N'.1.algebraMap_mem (algebraMap L L⟮t⟯ (c b'))
      rwa [← IsScalarTower.algebraMap_apply] at this
    rw [hγ, map_mul, map_sub, hfix t applied_result, hfix _ pow_le_house_pow]
    convert key using 3
    unfold dotProduct
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hfix _ (level_bound_prop _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
