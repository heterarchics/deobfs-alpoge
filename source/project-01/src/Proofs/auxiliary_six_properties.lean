import Proofs.irreducibility_framework
set_option autoImplicit false

namespace ideal_saturation_main_theorems
open MvPolynomial

theorem auxiliary_data_implies_six_properties : auxiliary_data_spectral_sl2_analytic → finite_set_extension_ideal_saturation_main_theorems := by
  intro o k E _ _ _ _ p τ δ T hb hT
  refine ⟨?_, fun m y A h => ?_⟩
  · obtain ⟨A, ⟨S, hS⟩, fr, sub, δ', hδ⟩ := o.E_element_sum_zero k E (Fin p) (T ∪ Set.range τ) δ hb.fg (hT.union (Set.finite_range τ))
    obtain ⟨m, y, -, hy⟩ := (S.finite_toSet.union (hT.union (Set.finite_range τ))).fin_param
    refine ⟨m, y, A, ⟨?_, fr, ?_, fun a x u => ?_⟩, ?_⟩
    · rw [hy]
      exact le_antisymm (hS.ge.trans (Algebra.adjoin_mono Set.subset_union_left))
        (Algebra.adjoin_le (Set.union_subset (fun x u => hS.le (Algebra.subset_adjoin u)) sub))
    · rw [hy]
      exact fun x u => .inr (.inr u)
    · have := (δ' a ⟨x, u⟩).2
      rwa [hδ] at this
    · rw [hy]
      exact fun x u => .inr (.inl u)
  have _i := h.lift_fraction_ring
  obtain ⟨b, hb'⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) hT.toFinset
  have index_three : ((b : A) : E) ≠ 0 := fun z => nonZeroDivisors.ne_zero b.2 (Subtype.ext z)
  obtain ⟨u, hu, r, poly_f, e⟩ := (hb.basis.isAlgebraic.1 ((b : A) : E)).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero index_three)
  have le : Algebra.adjoin k (Set.range τ) ≤ A := h.gen ▸ Algebra.adjoin_mono h.mem
  have pi_pow_mem_A : u ∈ A := Algebra.adjoin_induction (p := fun x _ => x ∈ A) (fun x q => by rw [Set.mem_singleton_iff.1 q]; exact (b : A).2) (fun c => le c.2) (fun _ _ _ _ => A.add_mem) (fun _ _ _ _ => A.mul_mem) hu
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : MvPolynomial (Fin p) k, aeval τ Δ = (r : E) := (Algebra.adjoin_range_eq_range_aeval k τ).le r.2
  have r1 : (r : E) ≠ 0 := fun z => poly_f (Subtype.ext z)
  obtain ⟨A', hA⟩ : ∃ A', A' = Algebra.adjoin k (Set.range (Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E)) := ⟨_, rfl⟩
  have pointwise_subset_of_family_eq : Set.range y ⊆ Set.range (Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) := Set.range_subset_iff.2 fun i => ⟨i.succ, rfl⟩
  have sum_type_cardinality_bound : A ≤ A' := by rw [hA, h.gen]; exact Algebra.adjoin_mono pointwise_subset_of_family_eq
  have term_inv : (aeval τ Δ)⁻¹ ∈ A' := hA.ge (Algebra.subset_adjoin ⟨0, rfl⟩)
  refine ⟨Δ, A', fun z => r1 (by rw [← hΔ, z, map_zero]), ⟨hA, IsFractionRing.of_field _ _ fun z => ?_, h.mem.trans pointwise_subset_of_family_eq, fun a x q => ?_⟩, fun t q => ?_⟩
  · obtain ⟨x, w, -, q⟩ := IsFractionRing.div_surjective A z
    exact ⟨⟨x, sum_type_cardinality_bound x.2⟩, ⟨w, sum_type_cardinality_bound w.2⟩, q.symm⟩
  · refine Algebra.adjoin_induction (p := fun x _ => δ a x ∈ A') ?_ (fun c => ?_) (fun x w _ _ p q => ?_) (fun x w p q p' q' => ?_) (hA.le q)
    · rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => sum_type_cardinality_bound (h.keep a _ (h.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)))) i
      show δ a (aeval τ Δ)⁻¹ ∈ A'
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact A'.mul_mem (A'.neg_mem (A'.pow_mem term_inv 2)) (sum_type_cardinality_bound (h.keep a _ (hΔ ▸ le r.2)))
    · rw [Derivation.map_algebraMap]
      exact A'.zero_mem
    · rw [map_add]
      exact A'.add_mem p q
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact A'.add_mem (A'.mul_mem (hA.ge p) q') (A'.mul_mem (hA.ge q) p')
  · obtain ⟨c, hc⟩ := hb' t (hT.mem_toFinset.2 q)
    have : t = (aeval τ Δ)⁻¹ * (u * (c : E)) := by
      rw [show (c : E) = ((b : A) : E) * t from hc, ← mul_assoc u, mul_comm u, e, hΔ]
      exact (inv_mul_cancel_left₀ r1 t).symm
    rw [this]
    exact A'.mul_mem term_inv (sum_type_cardinality_bound (A.mul_mem pi_pow_mem_A c.2))

end ideal_saturation_main_theorems
