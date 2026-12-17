import Proofs.lattice_basis_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix

namespace index_multiplicativity

variable {F : Type} [Field F] [NumberField F]

theorem nonarchimedean_sum_le_one_minor_determinant_scaling {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem matrix_vec_mul_valuation_bound {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine nonarchimedean_sum_le_one_minor_determinant_scaling v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem integral_element_weight_bound (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem finite_place_bounded_implies_integral {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have ratio_le_sum_cross := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at ratio_le_sum_cross
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast ratio_le_sum_cross)
  exact RingOfIntegers.isIntegral_coe y

end index_multiplicativity

open scoped Classical in
open index_multiplicativity in
theorem index_multiplicativity_proof : index_multiplicativity := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ bounded_set_for_places M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ bounded_set_for_places M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ bounded_set_for_places M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have h_w_mem_t : ∀ v ∈ T, v ≠ w := fun v ratio_le_sum_cross h => hw (h ▸ ratio_le_sum_cross)
  have continuous_within_at := hΦ w (Finset.mem_insert_self w T)
  have h_entry_le_one : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v ratio_le_sum_cross =>
    hΦ v (Finset.mem_insert_of_mem ratio_le_sum_cross)
  have hint : ∀ a ∈ integral_vectors_add_subgroup F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    integral_element_weight_bound v (ha k)
  have hA₁ : integral_vectors_add_subgroup F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v ratio_le_sum_cross l => matrix_vec_mul_valuation_bound v _ a (h_entry_le_one v ratio_le_sum_cross) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : integral_vectors_add_subgroup F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v ratio_le_sum_cross l => by
      rw [Finset.mem_singleton.1 ratio_le_sum_cross]
      exact matrix_vec_mul_valuation_bound w _ a continuous_within_at (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨opaque_X_property_from_group_data, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v ratio_le_sum_cross l => ?_, fun v ratio_le_sum_cross k => hout v (fun h => ratio_le_sum_cross
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 ratio_le_sum_cross with rfl | ratio_le_sum_cross
    · exact matrix_vec_mul_valuation_bound v _ a continuous_within_at (hout v hw) l
    · exact opaque_X_property_from_group_data v ratio_le_sum_cross l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨opaque_X_property_from_group_data, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v ratio_le_sum_cross l => ?_, fun v ratio_le_sum_cross k => hout v (fun h => ratio_le_sum_cross
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 ratio_le_sum_cross with rfl | ratio_le_sum_cross
    · exact opaque_X_property_from_group_data v (Finset.mem_singleton_self v) l
    · exact matrix_vec_mul_valuation_bound v _ a (h_entry_le_one v ratio_le_sum_cross)
        (hout v fun h => h_w_mem_t v ratio_le_sum_cross (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = integral_vectors_add_subgroup F n := by
    refine le_antisymm (fun a ha k => finite_place_bounded_implies_integral fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, h_m2_bound⟩ := (m₂ a).1 ha.1
    obtain ⟨-, h_mem_2⟩ := (m₁ a).1 ha.2
    by_cases ratio_le_sum_cross : v ∈ T
    · exact h_m2_bound v (fun h => h_w_mem_t v ratio_le_sum_cross (Finset.mem_singleton.1 h)) k
    · exact h_mem_2 v ratio_le_sum_cross k
  change (integral_vectors_add_subgroup F n).relIndex G₁ * (integral_vectors_add_subgroup F n).relIndex G₂ ≤
    (integral_vectors_add_subgroup F n).relIndex G₃
  have e₁ : (integral_vectors_add_subgroup F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (integral_vectors_add_subgroup F n).relIndex G₁ * (integral_vectors_add_subgroup F n).relIndex G₂
      = (integral_vectors_add_subgroup F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (integral_vectors_add_subgroup F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end bounded_height_framework_2.witt_vector_valuation_filtration
