import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation
open scoped NNReal Classical

namespace local_implication

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem multiset_nil (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : V →ₗ[Ω] Ω)
    (h : has_orthogonal_basis b ν W) : has_orthogonal_basis b (ν ⊔ fun v => b (ξ v)) W := by
  obtain ⟨r, e, hW, h_witness_3⟩ := h
  by_cases hA : ∀ j, b (ξ (e j)) ≤ 1
  · refine ⟨r, e, hW, fun a => ?_⟩
    have hle : b (ξ (∑ i, a i • e i)) ≤ Finset.univ.sup fun i => b (a i) := by
      rw [map_sum]
      refine Valuation.map_sum_le b fun i _ => ?_
      rw [map_smul, smul_eq_mul, map_mul]
      calc b (a i) * b (ξ (e i)) ≤ b (a i) * 1 := mul_le_mul' le_rfl (hA i)
        _ = b (a i) := mul_one _
        _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [Pi.sup_apply, h_witness_3 a]
    exact sup_eq_left.mpr hle
  simp only [not_forall, not_le] at hA
  obtain ⟨aeval_ring_hom_transcendence_composite_result, hj1⟩ := hA
  obtain ⟨ring_int_embedding, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => b (ξ (e j)))
    ⟨aeval_ring_hom_transcendence_composite_result, Finset.mem_univ _⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ξ (e ring_int_embedding) := ⟨_, rfl⟩
  have m1 : 1 < b m := hm ▸ lt_of_lt_of_le hj1 (hj0 aeval_ring_hom_transcendence_composite_result (Finset.mem_univ _))
  have m0 : m ≠ 0 := fun h0 => by simp [h0] at m1
  set f : Fin r → V := fun j => if j = ring_int_embedding then m⁻¹ • e ring_int_embedding else e j - (m⁻¹ * ξ (e j)) • e ring_int_embedding
    with hf
  set t : (Fin r → Ω) → Ω := fun c => m⁻¹ * (c ring_int_embedding - ∑ j ∈ Finset.univ.erase ring_int_embedding, c j * ξ (e j))
    with ht
  have key : ∀ c : Fin r → Ω, ∑ j, c j • f j = ∑ j, Function.update c ring_int_embedding (t c) j • e j := by
    intro c
    rw [← Finset.add_sum_erase Finset.univ (fun j => c j • f j) (Finset.mem_univ ring_int_embedding),
      ← Finset.add_sum_erase Finset.univ (fun j => Function.update c ring_int_embedding (t c) j • e j)
        (Finset.mem_univ ring_int_embedding)]
    have s1 : ∑ j ∈ Finset.univ.erase ring_int_embedding, c j • f j =
        ∑ j ∈ Finset.univ.erase ring_int_embedding, c j • (e j - (m⁻¹ * ξ (e j)) • e ring_int_embedding) :=
      Finset.sum_congr rfl fun j hj => by rw [hf]; simp [Finset.ne_of_mem_erase hj]
    have s2 : ∑ j ∈ Finset.univ.erase ring_int_embedding, Function.update c ring_int_embedding (t c) j • e j =
        ∑ j ∈ Finset.univ.erase ring_int_embedding, c j • e j :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have main_theorem_chain_2_main_implication_chains : ∑ j ∈ Finset.univ.erase ring_int_embedding, c j * (m⁻¹ * ξ (e j)) =
        m⁻¹ * ∑ j ∈ Finset.univ.erase ring_int_embedding, c j * ξ (e j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have pair_zero_eq_encode_decode_state : f ring_int_embedding = m⁻¹ • e ring_int_embedding := by rw [hf]; simp
    rw [s1, s2, pair_zero_eq_encode_decode_state, Function.update_self]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    rw [← Finset.sum_smul, main_theorem_chain_2_main_implication_chains, ht]
    module
  have hξ : ∀ c : Fin r → Ω, ξ (∑ j, c j • f j) = c ring_int_embedding := by
    intro c
    rw [key, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ring_int_embedding)]
    have s2 : ∑ j ∈ Finset.univ.erase ring_int_embedding, ξ (Function.update c ring_int_embedding (t c) j • e j) =
        ∑ j ∈ Finset.univ.erase ring_int_embedding, c j * ξ (e j) :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [s2, Function.update_self, map_smul, smul_eq_mul, ← hm, ht]
    simp only
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ m0, one_mul, sub_add_cancel]
  have hfe : ∀ j, f j ∈ Submodule.span Ω (Set.range e) := by
    intro j
    rw [hf]
    dsimp only
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ring_int_embedding, rfl⟩)
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨ring_int_embedding, rfl⟩))
  have he0 : e ring_int_embedding ∈ Submodule.span Ω (Set.range f) := by
    have : e ring_int_embedding = m • f ring_int_embedding := by rw [hf]; simp [smul_smul, mul_inv_cancel₀ m0]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ring_int_embedding, rfl⟩)
  have hef : ∀ j, e j ∈ Submodule.span Ω (Set.range f) := by
    intro j
    by_cases hj : j = ring_int_embedding
    · rw [hj]
      exact he0
    · have : e j = f j + (m⁻¹ * ξ (e j)) • e ring_int_embedding := by rw [hf]; simp [hj]
      rw [this]
      exact Submodule.add_mem _ (Submodule.subset_span      ⟨j, rfl⟩) (Submodule.smul_mem _ _ he0)
  refine ⟨r, f, ?_, fun c => ?_⟩
  · rw [← hW]
    exact le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hfe))
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hef))
  set S := (Finset.univ.erase ring_int_embedding).sup fun j => b (c j) with hS
  have hsup : ∀ g : Fin r → Ω, (Finset.univ.sup fun j => b (g j)) =
      b (g ring_int_embedding) ⊔ (Finset.univ.erase ring_int_embedding).sup fun j => b (g j) := by
    intro g
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ring_int_embedding)]
    rw [Finset.sup_insert]
  have h_update_col : ((Finset.univ.erase ring_int_embedding).sup fun j => b (Function.update c ring_int_embedding (t c) j)) = S :=
    Finset.sup_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  have h_div_le_self_2 : b (t c) ≤ b (c ring_int_embedding) ⊔ S := by
    have hsum : b (∑ j ∈ Finset.univ.erase ring_int_embedding, c j * ξ (e j)) ≤ S * b m := by
      refine Valuation.map_sum_le b fun j hj => ?_
      rw [map_mul, hm]
      exact mul_le_mul' (Finset.le_sup (f := fun j => b (c j)) hj) (hj0 j (Finset.mem_univ j))
    have hdiff : b (c ring_int_embedding - ∑ j ∈ Finset.univ.erase ring_int_embedding, c j * ξ (e j)) ≤ b (c ring_int_embedding) ⊔ S * b m :=
      (Valuation.map_sub b _ _).trans (max_le_max le_rfl hsum)
    have hinv : (b m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ m1.le
    have main_result_assembled_ultrametric_germ_davenport : b m ≠ 0 := (lt_trans zero_lt_one m1).ne'
    rw [ht]
    dsimp only
    rw [map_mul, map_inv₀]
    refine (mul_le_mul' le_rfl hdiff).trans ?_
    rcases le_total (b (c ring_int_embedding)) (S * b m) with hc | hc
    · rw [sup_eq_right.mpr hc, mul_comm S, ← mul_assoc, inv_mul_cancel₀ main_result_assembled_ultrametric_germ_davenport, one_mul]
      exact le_sup_right
    · rw [sup_eq_left.mpr hc]
      exact (mul_le_of_le_one_left zero_le hinv).trans le_sup_left
  rw [Pi.sup_apply, hξ, key, h_witness_3, hsup, hsup c, h_update_col, Function.update_self]
  exact le_antisymm (sup_le (sup_le h_div_le_self_2 le_sup_right) le_sup_left)
    (sup_le le_sup_right (le_sup_right.trans le_sup_left))

theorem finite_witness_for_adjoin (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) {ι : Type}
    (ξ : ι → V →ₗ[Ω] Ω) (h : has_orthogonal_basis b ν W) (s : Finset ι) :
    has_orthogonal_basis b (ν ⊔ fun v => s.sup fun a => b (ξ a v)) W := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    funext v
    simp
  | insert a s ha ih =>
    convert multiset_nil b _ W (ξ a) ih using 1
    funext v
    simp only [Pi.sup_apply, Finset.sup_insert]
    ac_rfl

end local_implication

theorem loc_instance_localization_main_results_3 : local_implication := by
  intro _ Ω V ι _ _ _ _ b ν W ξ h
  exact local_implication.finite_witness_for_adjoin b ν W ξ h Finset.univ

end bounded_height_framework.scheme_height_bounds.Loc
