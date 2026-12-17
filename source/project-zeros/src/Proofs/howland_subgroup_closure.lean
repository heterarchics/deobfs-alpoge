module

public import Proofs.coset_fixed_point
public import Proofs.prime_divisor_subgroup
public import Proofs.subgroup_index_natural
public import Proofs.p_group_coprime_order
public import Proofs.cyclic_normal_subgroup

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module

namespace howland_subgroup_closure

variable {G : Type*} [Group G] [Fintype G]

noncomputable def index_of_element (H : Subgroup G) (g : G) : ℤ :=
  ((subgroup_index_is_natural H g).choose : ℤ)

theorem index_cast_complex (H : Subgroup G) (g : G) : ((index_of_element H g : ℤ) : ℂ) = induced_character H 1 g := by
  rw [index_of_element, Int.cast_natCast]
  exact (subgroup_index_is_natural H g).choose_spec.symm

def def_dense_subspace_set (G : Type*) [Group G] [Fintype G] : Set (G → ℤ) :=
  {f | ∃ H : Subgroup G, has_cyclic_normal_p_subgroup H ∧ f = index_of_element H}

theorem property_holds_for_subgroup_of_howland_subgroup {H L : Subgroup G} (hH : has_cyclic_normal_p_subgroup H) (hL : L ≤ H) :
    has_cyclic_normal_p_subgroup L :=
  has_cyclic_normal_p_subgroup.quotient_inherits_property (hH.indexed_set_is_subgroup (L.subgroupOf H))
    (Subgroup.subgroupOfEquivOfLe hL).toMonoidHom (Subgroup.subgroupOfEquivOfLe hL).surjective

theorem sum_of_howland_indicators_in_closure {ι : Type} [Fintype ι] (L : ι → Subgroup G)
    (hL : ∀ i, has_cyclic_normal_p_subgroup (L i)) : (∑ i, index_of_element (L i)) ∈ AddSubgroup.closure (def_dense_subspace_set G) :=
  sum_mem fun i _ => AddSubgroup.subset_closure ⟨L i, hL i, rfl⟩

theorem product_of_howland_indicators_in_closure {a b : G → ℤ} (ha : a ∈ def_dense_subspace_set G) (hb : b ∈ def_dense_subspace_set G) :
    a * b ∈ AddSubgroup.closure (def_dense_subspace_set G) := by
  obtain ⟨H, hH, rfl⟩ := ha
  obtain ⟨K, -, rfl⟩ := hb
  obtain ⟨ι, _, L, l_le_l_plus_kq, H_product_rule⟩ := product_as_sum_subgroups H K
  have key : index_of_element H * index_of_element K = ∑ i, index_of_element (L i) := by
    funext g
    apply Int.cast_injective (α := ℂ)
    simp only [Pi.mul_apply, Finset.sum_apply, Int.cast_mul, Int.cast_sum, index_cast_complex]
    exact H_product_rule g
  rw [key]
  exact sum_of_howland_indicators_in_closure L fun i => property_holds_for_subgroup_of_howland_subgroup hH (l_le_l_plus_kq i)

theorem product_in_additive_closure_of_howland {a b : G → ℤ} (ha : a ∈ AddSubgroup.closure (def_dense_subspace_set G))
    (hb : b ∈ AddSubgroup.closure (def_dense_subspace_set G)) : a * b ∈ AddSubgroup.closure (def_dense_subspace_set G) := by
  have hgen : ∀ x ∈ def_dense_subspace_set G, ∀ y ∈ AddSubgroup.closure (def_dense_subspace_set G),
      x * y ∈ AddSubgroup.closure (def_dense_subspace_set G) := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact product_of_howland_indicators_in_closure hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact hgen x hx b hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem one_in_additive_closure_of_howland : (1 : G → ℤ) ∈ AddSubgroup.closure (def_dense_subspace_set G) := by
  by_contra h1
  obtain ⟨x, p, hp, hdvd⟩ :=
    prime_divisor_in_add_subgroup (AddSubgroup.closure (def_dense_subspace_set G)) (fun a ha b hb => product_in_additive_closure_of_howland ha hb) h1
  obtain ⟨H, m, hH, hm, pm_intertwining⟩ := exists_subgroup_coprime_index x p hp
  have hmem : index_of_element H ∈ AddSubgroup.closure (def_dense_subspace_set G) :=
    AddSubgroup.subset_closure ⟨H, hH, rfl⟩
  have complex_sign_to_zmod2 : index_of_element H x = m := by
    apply Int.cast_injective (α := ℂ)
    rw [index_cast_complex, hm]
    exact (Int.cast_natCast m).symm
  have hpx := hdvd _ hmem
  rw [complex_sign_to_zmod2] at hpx
  exact pm_intertwining (Int.natCast_dvd_natCast.mp hpx)

theorem howland_closure_element_decomposition {f : G → ℤ} (hf : f ∈ AddSubgroup.closure (def_dense_subspace_set G)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, has_cyclic_normal_p_subgroup (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * induced_character (H i) 1 g = f g := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, hH, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => H, fun _ => 1, fun _ => hH,
      fun g => by simp [index_cast_complex]⟩
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun g => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, H₁, a₁, hq₁, hs₁⟩ := h₁
    obtain ⟨ι₂, _, H₂, a₂, hq₂, hs₂⟩ := h₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim H₁ H₂, Sum.elim a₁ a₂, fun i => ?_, fun g => ?_⟩
    · rcases i with i | i
      exacts [hq₁ i, hq₂ i]
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (hs₁ g) (hs₂ g)).trans ?_
      rw [Pi.add_apply, Int.cast_add]
  | neg f _ h =>
    obtain ⟨ι, _, H, a, hq, hs⟩ := h
    refine ⟨ι, inferInstance, H, fun i => -a i, hq, fun g => ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, ← hs g, ← Finset.sum_neg_distrib]
    simp

end howland_subgroup_closure

theorem constant_one_decomposition (G : Type*) [Group G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, has_cyclic_normal_p_subgroup (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * induced_character (H i) 1 g = 1 := by
  obtain ⟨ι, hι, H, a, hq, hs⟩ :=
    howland_subgroup_closure.howland_closure_element_decomposition (howland_subgroup_closure.one_in_additive_closure_of_howland (G := G))
  exact ⟨ι, hι, H, a, hq, fun g => by rw [hs g]; simp⟩

end spectral_character_approximation
