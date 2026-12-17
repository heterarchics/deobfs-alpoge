import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

noncomputable section

open IntermediateField Module
open scoped NNReal

namespace bounded_height_framework.reduced_basis_valuation.submodule_idempotent_basis_valuation

section Linear

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem valuation_condition_prefix {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V}
    {e' : Fin s → V} (h : orthogonal_basis b ν (Fin.append e e')) : orthogonal_basis b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [Fin.sum_univ_add] at h1
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
    | right i => simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun j => b (Fin.append a 0 j)) (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem exists_independent_coordinate_set {r : ℕ} (U : Submodule Ω (Fin r → Ω)) :
    ∃ (s : ℕ) (u : Fin s → Fin r → Ω) (p : Fin s → Fin r), (∀ k, u k ∈ U) ∧
      (∀ x ∈ U, x = ∑ k, x (p k) • u k) ∧ ∀ k l, u k (p l) = if k = l then 1 else 0 := by
  classical
  obtain ⟨P, h_cover_18, prime_annihilator_max⟩ : ∃ P : Finset (Fin r), (∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ P, x j = y j) ∧
      ∀ Q : Finset (Fin r), (∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ Q, x j = y j) → Q.card ≤ P.card := by
    have kernel_nonzero : (Finset.univ.filter fun P : Finset (Fin r) =>
        ∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ P, x j = y j).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨0, U.zero_mem, by simp⟩⟩⟩
    obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image _ Finset.card kernel_nonzero
    exact ⟨P, (Finset.mem_filter.mp hP).2,
      fun Q hQ => hmax Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)⟩
  have hinj : ∀ x ∈ U, (∀ j ∈ P, x j = 0) → x = 0 := by
    intro x hx hP
    by_contra kernel_nonzero
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by simpa using Function.ne_iff.mp kernel_nonzero
    have h_mem_p : j ∉ P := fun h => hj (hP j h)
    have cone_satisfaction : ∀ y : Fin r → Ω, ∃ z ∈ U, ∀ i ∈ insert j P, z i = y i := by
      intro y
      obtain ⟨z, hz, hzy⟩ := h_cover_18 y
      refine ⟨z + ((y j - z j) / x j) • x, U.add_mem hz (U.smul_mem _ hx), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hj]
        ring
      · simp [hzy i hi, hP i hi]
    have := prime_annihilator_max _ cone_satisfaction
    rw [Finset.card_insert_of_notMem h_mem_p] at this
    omega
  let p : Fin P.card → Fin r := fun k => (P.equivFin.symm k).1
  have p_injective : Function.Injective p := fun k l h => P.equivFin.symm.injective (Subtype.ext h)
  choose u hu bound_monotone_exponent using fun k => h_cover_18 (Pi.single (p k) 1)
  have h_height_bound_34 : ∀ k l, u k (p l) = if k = l then 1 else 0 := by
    intro k l
    rw [bound_monotone_exponent k (p l) (P.equivFin.symm l).2, Pi.single_apply]
    by_cases exists_compatible_beta : k = l
    · simp [exists_compatible_beta]
    · have hp : p l ≠ p k := fun h => exists_compatible_beta (p_injective h).symm
      simp [exists_compatible_beta, hp]
  refine ⟨P.card, u, p, hu, fun x hx => ?_, h_height_bound_34⟩
  have hy : x - ∑ k, x (p k) • u k ∈ U :=
    U.sub_mem hx (U.sum_mem fun k _ => U.smul_mem _ (hu k))
  refine (sub_eq_zero.mp (hinj _ hy fun j hj => ?_))
  obtain ⟨l, rfl⟩ : ∃ l, p l = j := ⟨P.equivFin ⟨j, hj⟩, by simp [p]⟩
  simp [Finset.sum_apply, h_height_bound_34]

end Linear

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem element_valuation_bound (x : Ω) : generic_valuation_property (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  classical
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun b hb => hb.le⟩

theorem finite_conjunction_preserves_condition {ι : Type} [Fintype ι]
    (hA : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b)
    {p : ι → ring_hom_data L t → Prop} (h : ∀ i, generic_valuation_property (p i)) : generic_valuation_property fun b => ∀ i, p i b := by
  classical
  have key : ∀ S : Finset ι, generic_valuation_property fun b => ∀ i ∈ S, p i b := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j S hj ih =>
      obtain ⟨a, ha, h'⟩ := hA _ _ (h j) ih
      refine ⟨a, ha, fun b hb i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (h' b hb).1
      · exact (h' b hb).2 i hi
  obtain ⟨a, ha, h'⟩ := key Finset.univ
  exact ⟨a, ha, fun b hb i => h' b hb i (Finset.mem_univ i)⟩

end bounded_height_framework.reduced_basis_valuation.submodule_idempotent_basis_valuation

namespace bounded_height_framework.reduced_basis_valuation

open submodule_idempotent_basis_valuation in
theorem main_result_5 : prop_g_reduced_basis_valuation := by
  intro hN hM L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν W W' hW hle
  classical
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, s, e, e', hs, -, h_witness_3⟩ := (hN Ω V V b.1).sub (ν b) W W' (hW.1 b) hle
    exact ⟨r, e, hs, valuation_condition_prefix h_witness_3⟩
  obtain ⟨N, r, e, h_deformation, log_height_rational_bound, hae⟩ := hW.2
  have hML := hM L Ω t hB
  obtain ⟨s, u, p, hu, h_last_component_20, h_height_bound_34⟩ := exists_independent_coordinate_set (W'.comap (Fintype.linearCombination Ω e))
  have hu' : ∀ k, ∑ j, u k j • e j ∈ W' := fun k => by
    simpa [Fintype.linearCombination_apply] using hu k
  obtain ⟨N', hNN', hmem, -⟩ :=
    hML.level N (Finset.univ.image fun mul_decompose_succ : Fin s × Fin r => u mul_decompose_succ.1 mul_decompose_succ.2)
  have tau_maps_into_o : ∀ k j, u k j ∈ N'.1 := fun k j =>
    hmem _ (Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩)
  have hsum : ∀ a : Fin s → Ω, ∑ k, a k • ∑ j, u k j • e j = ∑ j, (∑ k, a k * u k j) • e j := by
    intro a
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨N', s, fun k => ∑ j, u k j • e j, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hu' k
    · intro y hy
      have hy_witness : y ∈ Submodule.span Ω (Set.range e) := h_deformation ▸ hle hy
      obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hy_witness
      have hxU : x ∈ W'.comap (Fintype.linearCombination Ω e) := by
        simpa [Fintype.linearCombination_apply] using hy
      have hx : ∑ j, x j • e j = ∑ k, x (p k) • ∑ j, u k j • e j := by
        rw [hsum]
        conv_lhs => rw [h_last_component_20 x hxU]
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hx]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro γ b b' alg_hom_result a
    let γ₀ : Ω ≃ₐ[N.1] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv)
      (fun x => γ.commutes ⟨x.1, hNN' x.2⟩)
    have h_row_op_closed_3 : b.row_op_closed_property γ₀ b' := fun a => alg_hom_result a
    simp only [hsum]
    rw [log_height_rational_bound γ₀ b b' h_row_op_closed_3]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hfix : ∀ k, γ (u k j) = u k j := fun k => γ.commutes ⟨u k j, tau_maps_into_o k j⟩
    have bdd_above_cond : ∀ x, γ₀ x = γ x := fun _ => rfl
    simp [bdd_above_cond, map_sum, map_mul, hfix]
  · have h_p_divides : generic_valuation_property (L := L) (t := t) fun b => ∀ mul_decompose_succ : Fin s × Fin r, b.1 (u mul_decompose_succ.1 mul_decompose_succ.2) ≤ 1 :=
      finite_conjunction_preserves_condition hML.both fun mul_decompose_succ => element_valuation_bound (u mul_decompose_succ.1 mul_decompose_succ.2)
    obtain ⟨c, hc0, hc⟩ := hML.both _ _ hae h_p_divides
    refine ⟨c, hc0, fun b hb a => ?_⟩
    obtain ⟨h_witness_3, padic_val_bound⟩ := hc b hb
    rw [hsum, h_witness_3]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      apply Valuation.map_sum_le
      intro k _
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right (by positivity) (padic_val_bound (k, j))).trans
        (Finset.le_sup (f := fun l => b.1 (a l)) (Finset.mem_univ k))
    · apply Finset.sup_le
      intro k _
      have hk : ∑ l, a l * u l (p k) = a k := by simp [h_height_bound_34]
      have := Finset.le_sup (f := fun j => b.1 (∑ l, a l * u l j)) (Finset.mem_univ (p k))
      simpa [hk] using this

end bounded_height_framework.reduced_basis_valuation
