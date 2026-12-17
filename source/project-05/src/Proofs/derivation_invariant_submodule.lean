module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence

private lemma exists_independent_coordinate_set {K : Type} [Field K] {n : ℕ} (N : Submodule K (Fin n → K)) :
    ∃ S : Finset (Fin n), (∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i) ∧
      ∀ v ∈ N, (∀ i ∈ S, v i = 0) → v = 0 := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset (Fin n) => ∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i)
    Finset.card ⟨∅, by simpa using ⟨0, N.zero_mem⟩⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun v boolean_component_weight h_mem_set_4 => ?_⟩
  by_contra kernel_nonzero
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp kernel_nonzero
  have hiS : i ∉ S := fun h => hi (h_mem_set_4 i h)
  have hP : ∀ t : Fin n → K, ∃ w ∈ N, ∀ j ∈ insert i S, w j = t j := by
    intro t
    obtain ⟨w, hw, w_in_s⟩ := hS.2 t
    refine ⟨w + ((t i - w i) / v i) • v, N.add_mem hw (N.smul_mem _ boolean_component_weight), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
      ring
    · simp [w_in_s j hj, h_mem_set_4 j hj]
  have hle := hmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
  rw [Finset.card_insert_of_notMem hiS] at hle
  omega

theorem derivation_invariant_submodule_basis {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (N : Submodule K (Fin n → K))
    (hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * D l (u p)) ∈ N) :
    ∃ (m : ℕ) (e : Fin m → Fin n → K) (σ : Fin m → Fin n), (∀ s, e s ∈ N) ∧
      (∀ s s', e s (σ s') = if s = s' then 1 else 0) ∧ (∀ v ∈ N, v = ∑ s, v (σ s) • e s) ∧
      ∀ v ∈ N, ∀ s p, ∑ l, v l * D l (e s p) = 0 := by
  classical
  obtain ⟨S, hsurj, hinj⟩ := exists_independent_coordinate_set N
  obtain ⟨σ, h_trivial_ns, injective_sigma, h_sigma_in_s⟩ : ∃ σ : Fin S.card → Fin n, Function.Injective σ ∧
      (∀ s, σ s ∈ S) ∧ ∀ i ∈ S, ∃ s, σ s = i :=
    ⟨fun s => (S.equivFin.symm s : Fin n), fun a b h => S.equivFin.symm.injective (Subtype.ext h),
      fun s => (S.equivFin.symm s).2, fun i hi => ⟨S.equivFin ⟨i, hi⟩, by simp⟩⟩
  have h_injective_19 : ∀ v ∈ N, (∀ s, v (σ s) = 0) → v = 0 := fun v boolean_component_weight h => hinj v boolean_component_weight fun i hi => by
    obtain ⟨s, rfl⟩ := h_sigma_in_s i hi
    exact h s
  choose e he h_preimage using fun s : Fin S.card => hsurj fun i => if i = σ s then 1 else 0
  have hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0 := by
    intro s s'
    rw [h_preimage s (σ s') (injective_sigma s')]
    exact if_congr (h_trivial_ns.eq_iff.trans eq_comm) rfl rfl
  have h_deformation : ∀ v ∈ N, v = ∑ s, v (σ s) • e s := by
    intro v boolean_component_weight
    have hmem : v - ∑ s, v (σ s) • e s ∈ N :=
      N.sub_mem boolean_component_weight (N.sum_mem fun s _ => N.smul_mem _ (he s))
    refine sub_eq_zero.mp (h_injective_19 _ hmem fun s' => ?_)
    simp [Finset.sum_apply, hδ]
  refine ⟨S.card, e, σ, he, hδ, h_deformation, fun v boolean_component_weight s p => ?_⟩
  have h_height_bound_24 : ∀ s', ∑ l, v l * D l (e s (σ s')) = 0 := by
    intro s'
    rw [hδ]
    split_ifs <;> simp
  have h0 : (fun p => ∑ l, v l * D l (e s p)) = 0 := by
    rw [h_deformation _ (hN v boolean_component_weight (e s) (he s))]
    exact Finset.sum_eq_zero fun s' _ => by simp only [h_height_bound_24, zero_smul]
  exact congrFun h0 p

end valuation_height_bounds_4.derivations_and_power_series_independence
