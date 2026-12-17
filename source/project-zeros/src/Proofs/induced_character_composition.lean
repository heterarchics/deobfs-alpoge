module

public import Proofs.induced_char_irreducible_rep

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module

namespace induced_subgroup_map

variable {G : Type*} [Group G] [Fintype G]

noncomputable def subgroup_subgroup_map_mulEquiv (H : Subgroup G) (K : Subgroup H) : K ≃* K.map H.subtype :=
  K.equivMapOfInjective H.subtype H.subtype_injective

theorem subgroup_subgroup_map_coe (H : Subgroup G) (K : Subgroup H) (w : K) :
    ((subgroup_subgroup_map_mulEquiv H K w : K.map H.subtype) : G) = ((w : H) : G) := by
  first
    | rfl
    | simp [mapEquiv, Subgroup.coe_equivMapOfInjective_apply]

theorem induced_map_linear (H : Subgroup G) {ι : Type*} [Fintype ι] (c : ι → ℂ) (u : ι → H → ℂ)
    (g : G) : induced_function H (fun h => ∑ i, c i * u i h) g = ∑ i, c i * induced_function H (u i) g := by
  unfold induced_function
  have hx : ∀ x : G, (if h : x⁻¹ * g * x ∈ H then ∑ i, c i * u i ⟨x⁻¹ * g * x, h⟩ else 0) =
      ∑ i, c i * (if h : x⁻¹ * g * x ∈ H then u i ⟨x⁻¹ * g * x, h⟩ else 0) := by
    intro x
    split_ifs <;> simp
  simp_rw [hx, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem induced_map_composition (H : Subgroup G) (K : Subgroup H) (φ : K → ℂ) (g : G) :
    induced_function H (induced_function K φ) g =
      induced_function (K.map H.subtype) (fun z => φ ((subgroup_subgroup_map_mulEquiv H K).symm z)) g := by
  let F : G → ℂ := fun z =>
    if h : z ∈ K.map H.subtype then φ ((subgroup_subgroup_map_mulEquiv H K).symm ⟨z, h⟩) else 0
  have h_impl_prop : ∀ {z : G}, z ∈ K.map H.subtype → z ∈ H := by
    intro z hz
    obtain ⟨w, -, rfl⟩ := Subgroup.mem_map.mp hz
    exact w.2
  have hinner : ∀ x : G, (if h : x⁻¹ * g * x ∈ H then induced_function K φ ⟨x⁻¹ * g * x, h⟩ else 0) =
      (Nat.card K : ℂ)⁻¹ * ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) := by
    intro x
    by_cases h : x⁻¹ * g * x ∈ H
    · rw [dif_pos h]
      unfold induced_function
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have co_intertwining : ((y⁻¹ * ⟨x⁻¹ * g * x, h⟩ * y : H) : G) = (x * y)⁻¹ * g * (x * y) := by
        show (y : G)⁻¹ * (x⁻¹ * g * x) * y = (x * y)⁻¹ * g * (x * y)
        group
      by_cases hk : y⁻¹ * ⟨x⁻¹ * g * x, h⟩ * y ∈ K
      · have hm : (x * y)⁻¹ * g * (x * y) ∈ K.map H.subtype := by
          rw [← co_intertwining]
          exact Subgroup.mem_map_of_mem _ hk
        rw [dif_pos hk]
        simp only [F, dif_pos hm]
        congr 1
        rw [eq_comm, MulEquiv.symm_apply_eq]
        apply Subtype.ext
        rw [subgroup_subgroup_map_coe]
        exact co_intertwining.symm
      · have hm : (x * y)⁻¹ * g * (x * y) ∉ K.map H.subtype := by
          rw [← co_intertwining]
          intro hm'
          exact hk ((Subgroup.mem_map_iff_mem H.subtype_injective).mp hm')
        rw [dif_neg hk]
        simp only [F, dif_neg hm]
    · rw [dif_neg h]
      have hz : ∀ y : H, F ((x * y)⁻¹ * g * (x * y)) = 0 := by
        intro y
        have hm : (x * y)⁻¹ * g * (x * y) ∉ K.map H.subtype := by
          intro hm'
          apply h
          have hconj : x⁻¹ * g * x = (y : G) * ((x * y)⁻¹ * g * (x * y)) * (y : G)⁻¹ := by
            group
          rw [hconj]
          exact H.mul_mem (H.mul_mem y.2 (h_impl_prop hm')) (H.inv_mem y.2)
        simp only [F, dif_neg hm]
      rw [Finset.sum_congr rfl fun y _ => hz y]
      simp
  have hL : induced_function H (induced_function K φ) g =
      (Nat.card H : ℂ)⁻¹ * ∑ x : G, (Nat.card K : ℂ)⁻¹ * ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) := by
    show (Nat.card H : ℂ)⁻¹ *
        ∑ x : G, (if h : x⁻¹ * g * x ∈ H then induced_function K φ ⟨x⁻¹ * g * x, h⟩ else 0) = _
    congr 1
    exact Finset.sum_congr rfl fun x _ => hinner x
  have hswap : ∑ x : G, ∑ y : H, F ((x * y)⁻¹ * g * (x * y)) =
      (Nat.card H : ℂ) * ∑ z : G, F (z⁻¹ * g * z) := by
    rw [Finset.sum_comm]
    have hy : ∀ y : H, ∑ x : G, F ((x * y)⁻¹ * g * (x * y)) = ∑ z : G, F (z⁻¹ * g * z) :=
      fun y => Equiv.sum_comp (Equiv.mulRight (y : G)) (fun z => F (z⁻¹ * g * z))
    rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  have hcard : Nat.card (K.map H.subtype) = Nat.card K :=
    (Nat.card_congr (subgroup_subgroup_map_mulEquiv H K).toEquiv).symm
  have hR : induced_function (K.map H.subtype) (fun z => φ ((subgroup_subgroup_map_mulEquiv H K).symm z)) g =
      (Nat.card K : ℂ)⁻¹ * ∑ z : G, F (z⁻¹ * g * z) := by
    show (Nat.card (K.map H.subtype) : ℂ)⁻¹ * ∑ z : G, F (z⁻¹ * g * z) = _
    rw [hcard]
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hL, hR, ← Finset.mul_sum, hswap, mul_left_comm, inv_mul_cancel_left₀ hH]

theorem induced_map_mulHom_composition (H : Subgroup G) (K : Subgroup H) (ψ : K →* ℂˣ) (g : G) :
    induced_function H (induced_character K ψ) g =
      induced_character (K.map H.subtype) (ψ.comp (subgroup_subgroup_map_mulEquiv H K).symm.toMonoidHom) g :=
  induced_map_composition H K (fun k => (ψ k : ℂ)) g

end induced_subgroup_map

theorem is_linear_combination_of_induced_chars.induced_function {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {f : H → ℂ}
    (hf : is_linear_combination_of_induced_chars f) : is_linear_combination_of_induced_chars (induced_function H f) := by
  obtain ⟨ι, hι, K, ψ, n, hfK⟩ := hf
  refine ⟨ι, hι, fun i => (K i).map H.subtype,
    fun i => (ψ i).comp (induced_subgroup_map.subgroup_subgroup_map_mulEquiv H (K i)).symm.toMonoidHom, n, fun g => ?_⟩
  have h_sum_elim_eq : f = fun h => ∑ i, (n i : ℂ) * induced_character (K i) (ψ i) h := funext hfK
  calc spectral_character_approximation.induced_function H f g
      = spectral_character_approximation.induced_function H (fun h => ∑ i, (n i : ℂ) * induced_character (K i) (ψ i) h) g := by rw [h_sum_elim_eq]
    _ = ∑ i, (n i : ℂ) * spectral_character_approximation.induced_function H (induced_character (K i) (ψ i)) g :=
        induced_subgroup_map.induced_map_linear H _ _ g
    _ = ∑ i, (n i : ℂ) * induced_character ((K i).map H.subtype)
          ((ψ i).comp (induced_subgroup_map.subgroup_subgroup_map_mulEquiv H (K i)).symm.toMonoidHom) g :=
        Finset.sum_congr rfl fun i _ => by rw [induced_subgroup_map.induced_map_mulHom_composition]

end spectral_character_approximation
