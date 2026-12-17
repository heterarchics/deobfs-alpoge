import Proofs.eigenvalue_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem hypotheses_a_e_imply_f : implication_a_e_to_f_prop := by
  intro hE hB L α _ e ζ E tail_span π e0 prim hπ h
  let I := E.image fun β => ({β, tail_span β} : Finset α)
  have own : ∀ s ∈ I, ∀ x ∈ s, s = {x, tail_span x} := fun s hs x hx => by
    obtain ⟨β, hβ, rfl⟩ := mem_image.1 hs
    rcases mem_insert.1 hx with rfl | hx
    · rfl
    · rw [mem_singleton.1 hx, (h β hβ).2.2.2.1, pair_comm]
  have mp : ∀ β ∈ E, π.finsetCongr {β, tail_span β} = {π β, tail_span (π β)} := fun β hβ => by simp [(h β hβ).2.2.2.2]
  let σ : Equiv.Perm I := Equiv.Perm.subtypePermOfFintype π.finsetCongr fun s hs => by
    obtain ⟨β, hβ, rfl⟩ := mem_image.1 hs
    exact mem_image.2 ⟨_, (h β hβ).1, (mp β hβ).symm⟩
  let v : I → α → L := fun s x => if x ∈ s.1 then 1 else 0
  generalize hT : LinearMap.funLeft L L π.symm = T
  have lift_modular : ∀ s, T (v s) = v (σ s) := fun s => funext fun x => by
    rw [← hT]
    exact if_congr mem_map_equiv.symm rfl rfl
  have translated_element_height : ∀ (k : ℕ) (f : α → L) x, (T ^ k) f ((π ^ k) x) = f x := fun k f x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', End.mul_apply, ← ih, ← hT]; simp
  have class_zero_characterization : ∀ f, (T ^ e) f = f := fun f => funext fun x => by simpa [hπ] using translated_element_height e f x
  have li : LinearIndependent L v := Fintype.linearIndependent_iff.2 fun g hg s => by
    obtain ⟨β, -, hβ⟩ := mem_image.1 s.2
    have m : β ∈ s.1 := hβ ▸ mem_insert_self _ _
    have := congrFun hg β
    rw [Finset.sum_apply, sum_eq_single s _ (by simp)] at this
    · simpa [v, m] using this
    · exact fun s' _ ne => smul_eq_zero_of_right (g s')
        (if_neg fun k => ne (Subtype.ext ((own _ s'.2 β k).trans hβ)) : v s' β = 0)
  have h_radius_bound_6 : σ ^ e = 1 := Equiv.ext fun s => li.injective (by
    have : ∀ k : ℕ, v ((σ ^ k) s) = (T ^ k) (v s) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', End.mul_apply, Equiv.Perm.mul_apply, ← lift_modular, ih]
    exact (this e).trans (class_zero_characterization _))
  have sp : grid_pairs L E tail_span = ⨆ s, L ∙ v s := by
    rw [← Submodule.span_range_eq_iSup, grid_pairs]
    have : ∀ β (hβ : β ∈ E), v ⟨_, mem_image_of_mem _ hβ⟩ = Pi.single β 1 + Pi.single (tail_span β) 1 := fun β hβ => by
      funext x
      by_cases k : x = β
      · simp [v, k, (h β hβ).2.2.1.symm]
      · simp [v, k, Pi.single_apply]
    refine congrArg _ (Set.ext fun f => ⟨fun ⟨β, hβ, k⟩ => ⟨_, (this β hβ).trans k.symm⟩, fun ⟨⟨s, hs⟩, k⟩ => ?_⟩)
    obtain ⟨β, hβ, rfl⟩ := mem_image.1 hs
    exact ⟨β, hβ, k.symm.trans (this β hβ)⟩
  have mv : ∀ s, ∀ f ∈ L ∙ v s, T f ∈ L ∙ v (σ s) := fun s f hf => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact Submodule.mem_span_singleton.2 ⟨c, by rw [map_smul, lift_modular]⟩
  obtain ⟨B, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := hB L _ I e ζ T (fun s => L ∙ v s) σ ⟨e0, prim, inferInstance, fun f hf =>
    (iSup_le fun s f hf => Submodule.mem_iSup_of_mem (σ s) (mv s f hf) : _ ≤ (⨆ s, L ∙ v s).comap T) hf,
    fun f _ => class_zero_characterization f⟩ h_radius_bound_6 li.iSupIndep_span_singleton mv
  have fx : ∀ s, σ s = s → weighted_eigenspace_rank_sum e ζ T (L ∙ v s) = 0 ∧ eigenspace_rank_sum_unweighted e ζ T (L ∙ v s) = 0 := fun s k => by
    simpa using ((hE L _ e ζ T _ ⟨e0, prim, inferInstance, fun f hf => k ▸ mv s f hf, fun f _ => class_zero_characterization f⟩).2.2 Unit
      (fun _ => v s) 0 (linearIndependent_unique_iff.2 (li.ne_zero s))
      (fun _ => Submodule.mem_span_singleton_self _) fun _ => by simp [lift_modular, k]).2 (by simp)
  replace exponential_size_bound := exponential_size_bound.trans (congrArg (· + B) (sum_eq_zero fun s hs => (fx s (by simpa using hs)).1))
  replace product_le_exponential := product_le_exponential.trans_eq (congrArg (· + 4 * B) (sum_eq_zero fun s hs => (fx s (by simpa using hs)).2))
  rw [sum_congr rfl fun s _ => by rw [finrank_span_singleton (li.ne_zero s), Nat.cast_one], sum_const,
    nsmul_one] at card_le_two_pow_threshold
  have c1 : (E.filter fun β => π β ≠ β ∧ π β ≠ tail_span β).card ≤ (univ.filter fun s => σ s ≠ s).card * 2 := by
    refine (card_le_card (t := (univ.filter fun s => σ s ≠ s).biUnion (·.1)) fun β hβ => ?_).trans
      (card_biUnion_le_card_mul _ _ _ fun s _ => ?_)
    · obtain ⟨a, b⟩ := mem_filter.1 hβ
      refine mem_biUnion.2 ⟨⟨_, mem_image_of_mem _ a⟩, mem_filter.2 ⟨mem_univ _, fun k => ?_⟩, mem_insert_self _ _⟩
      simpa [b] using ((mp β a).symm.trans (congrArg Subtype.val k)).subset (mem_insert_self _ _)
    · obtain ⟨β, -, k⟩ := mem_image.1 s.2
      exact k ▸ card_le_two
  have complex_expression_le_bound : ((univ.filter fun s => σ s ≠ s).card : ℝ) ≤ 4 * B := by convert card_le_two_pow_threshold
  have c2 := (Nat.cast_le (α := ℝ)).2 c1
  rw [Nat.cast_mul, Nat.cast_ofNat] at c2
  rw [sp]
  exact ⟨by linarith, by linarith⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
