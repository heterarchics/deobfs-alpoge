module

public import Proofs.induced_char_irreducible_rep
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace spectral_character_approximation.representation_decomposition

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {I : Type} [Fintype I]

variable (V : I → Submodule ℂ W) (hind : iSupIndep V) (htop : ⨆ i, V i = ⊤)

include hind htop in
theorem direct_sum_complement (i : I) :
    IsCompl (LinearMap.range (V i).subtype) (⨆ j, ⨆ (_ : j ≠ i), V j) := by
  rw [Submodule.range_subtype]
  refine ⟨hind i, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rw [← htop]
  refine iSup_le fun j => ?_
  by_cases h : j = i
  · subst h
    exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le j h le_rfl)

noncomputable def proj (i : I) : W →ₗ[ℂ] V i :=
  LinearMap.linearProjOfIsCompl _ (V i).subtype (V i).injective_subtype
    (direct_sum_complement V hind htop i)

theorem proj_of_mem_representation_decomposition {i : I} {v : W} (boolean_component_weight : v ∈ V i) : proj V hind htop i v = (⟨v, boolean_component_weight⟩ : V i) := by
  unfold proj
  exact LinearMap.linearProjOfIsCompl_apply_left (q := ⨆ j, ⨆ (_ : j ≠ i), V j)
    (i := (V i).subtype) (hi := (V i).injective_subtype) (h := direct_sum_complement V hind htop i)
    (x := ⟨v, boolean_component_weight⟩)

theorem proj_of_other_mem {i j : I} (hij : j ≠ i) {v : W} (boolean_component_weight : v ∈ V j) :
    proj V hind htop i v = 0 := by
  unfold proj
  exact LinearMap.linearProjOfIsCompl_apply_right' (q := ⨆ j, ⨆ (_ : j ≠ i), V j)
    (i := (V i).subtype) (hi := (V i).injective_subtype) (h := direct_sum_complement V hind htop i)
    (x := v) (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hij boolean_component_weight))

theorem sum_proj_is_id :
    ∑ i, (V i).subtype ∘ₗ proj V hind htop i = LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.id_apply]
  have hw : w ∈ ⨆ i, V i := htop ▸ Submodule.mem_top
  refine Submodule.iSup_induction V
    (motive := fun w => (∑ i, (V i).subtype ∘ₗ proj V hind htop i) w = w) hw ?_ ?_ ?_
  · intro j v boolean_component_weight
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp [proj_of_mem_representation_decomposition V hind htop boolean_component_weight]
    · intro i _ hij
      simp [proj_of_other_mem V hind htop (Ne.symm hij) boolean_component_weight]
    · simp
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy]

noncomputable def block_component (i : I) (f : W →ₗ[ℂ] W) : V i →ₗ[ℂ] V i :=
  proj V hind htop i ∘ₗ f ∘ₗ (V i).subtype

theorem trace_as_sum_of_blocks (f : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ W f = ∑ i, LinearMap.trace ℂ (V i) (block_component V hind htop i f) := by
  conv_lhs => rw [← LinearMap.comp_id f, ← sum_proj_is_id V hind htop]
  rw [show f ∘ₗ ∑ i, (V i).subtype ∘ₗ proj V hind htop i =
      ∑ i, f ∘ₗ ((V i).subtype ∘ₗ proj V hind htop i) from
    LinearMap.ext fun w => by simp [LinearMap.sum_apply], map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  rfl

section Action

variable [MulAction H I] (τ : Representation ℂ H W)
  (is_unit_preserved_under_ring_map : ∀ (g : H) (i : I), ∀ v ∈ V i, τ g v ∈ V (g • i))

include is_unit_preserved_under_ring_map in
theorem block_of_group_action_vanishes {g : H} {i : I} (hg : g • i ≠ i) :
    block_component V hind htop i (τ g) = 0 := by
  refine LinearMap.ext fun v => ?_
  simp [block_component, proj_of_other_mem V hind htop hg (is_unit_preserved_under_ring_map g i v v.2)]

include is_unit_preserved_under_ring_map in
theorem proj_commutes_with_tau (x : H) (i : I) (w : W) :
    (proj V hind htop (x • i) (τ x w) : W) = τ x (proj V hind htop i w) := by
  have hw : w ∈ ⨆ j, V j := htop ▸ Submodule.mem_top
  refine Submodule.iSup_induction V (motive := fun w =>
    (proj V hind htop (x • i) (τ x w) : W) = τ x (proj V hind htop i w)) hw ?_ ?_ ?_
  · intro j v boolean_component_weight
    by_cases h : j = i
    · subst h
      rw [proj_of_mem_representation_decomposition V hind htop (is_unit_preserved_under_ring_map x j v boolean_component_weight), proj_of_mem_representation_decomposition V hind htop boolean_component_weight]
    · rw [proj_of_other_mem V hind htop (fun e => h (MulAction.injective x e)) (is_unit_preserved_under_ring_map x j v boolean_component_weight),
        proj_of_other_mem V hind htop h boolean_component_weight]
      simp
  · simp
  · intro a b ha hb
    simp only [map_add, Submodule.coe_add, ha, hb]

include is_unit_preserved_under_ring_map in
theorem trace_conjugation_invariance (x g : H) (i : I) :
    LinearMap.trace ℂ (V (x • i)) (block_component V hind htop (x • i) (τ g)) =
      LinearMap.trace ℂ (V i) (block_component V hind htop i (τ (x⁻¹ * g * x))) := by
  have hb : ∀ v ∈ V (x • i), τ x⁻¹ v ∈ V i := fun v boolean_component_weight => by
    have := is_unit_preserved_under_ring_map x⁻¹ (x • i) v boolean_component_weight
    rwa [inv_smul_smul] at this
  set a : V i →ₗ[ℂ] V (x • i) := (τ x).restrict (is_unit_preserved_under_ring_map x i)
  set b : V (x • i) →ₗ[ℂ] V i := (τ x⁻¹).restrict hb
  have hba : b ∘ₗ a = LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show τ x⁻¹ (τ x v) = v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hc : block_component V hind htop (x • i) (τ g) =
      a ∘ₗ block_component V hind htop i (τ (x⁻¹ * g * x)) ∘ₗ b := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show (proj V hind htop (x • i) (τ g v) : W) =
      τ x (proj V hind htop i (τ (x⁻¹ * g * x) (τ x⁻¹ v)))
    rw [← proj_commutes_with_tau V hind htop τ is_unit_preserved_under_ring_map]
    congr 2
    show τ g v = (τ x * τ (x⁻¹ * g * x) * τ x⁻¹) v
    rw [← map_mul, ← map_mul]
    congr 2
    group
  rw [hc, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hba,
    LinearMap.id_comp]

variable (i₀ : I)

include is_unit_preserved_under_ring_map in
theorem stabilizer_preserves_subspace (s : MulAction.stabilizer H i₀) : ∀ v ∈ V i₀, τ s v ∈ V i₀ := by
  intro v boolean_component_weight
  have := is_unit_preserved_under_ring_map s i₀ v boolean_component_weight
  rwa [MulAction.mem_stabilizer_iff.mp s.2] at this

noncomputable def stabilizer_representation : Representation ℂ (MulAction.stabilizer H i₀) (V i₀) where
  toFun s := (τ s).restrict (stabilizer_preserves_subspace V τ is_unit_preserved_under_ring_map i₀ s)
  map_one' := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp
  map_mul' s t := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp [Module.End.mul_apply]

theorem stabilizer_rep_eq_operator (s : MulAction.stabilizer H i₀) :
    stabilizer_representation V τ is_unit_preserved_under_ring_map i₀ s = block_component V hind htop i₀ (τ s) := by
  refine LinearMap.ext fun v => ?_
  exact (proj_of_mem_representation_decomposition V hind htop (stabilizer_preserves_subspace V τ is_unit_preserved_under_ring_map i₀ s v v.2)).symm

include hind htop in
theorem character_induction_transitive (pred_trace : ∀ i, ∃ x : H, x • i₀ = i) (g : H) :
    τ.character g = induced_function (MulAction.stabilizer H i₀) (stabilizer_representation V τ is_unit_preserved_under_ring_map i₀).character g := by
  set S := MulAction.stabilizer H i₀
  set T : I → ℂ := fun i => LinearMap.trace ℂ (V i) (block_component V hind htop i (τ g))
  have hF : ∀ x : H, ∀ h : x⁻¹ * g * x ∈ S,
      (stabilizer_representation V τ is_unit_preserved_under_ring_map i₀).character ⟨_, h⟩ = T (x • i₀) := by
    intro x h
    show LinearMap.trace ℂ (V i₀) (stabilizer_representation V τ is_unit_preserved_under_ring_map i₀ ⟨x⁻¹ * g * x, h⟩) =
        LinearMap.trace ℂ (V (x • i₀)) (block_component V hind htop (x • i₀) (τ g))
    rw [stabilizer_rep_eq_operator V hind htop, trace_conjugation_invariance V hind htop τ is_unit_preserved_under_ring_map]
  have hF0 : ∀ x : H, x⁻¹ * g * x ∉ S → T (x • i₀) = 0 := by
    intro x h
    have hg : g • (x • i₀) ≠ x • i₀ := by
      intro e
      apply h
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, e, inv_smul_smul]
    simp only [T, block_of_group_action_vanishes V hind htop τ is_unit_preserved_under_ring_map hg, map_zero]
  have hcard : ∀ i : I, (Finset.univ.filter fun x : H => x • i₀ = i).card = Nat.card S := by
    intro i
    obtain ⟨y, rfl⟩ := pred_trace i
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun x => ⟨y⁻¹ * x.1, by
          rw [MulAction.mem_stabilizer_iff, mul_smul, x.2, inv_smul_smul]⟩
        invFun := fun s => ⟨y * s.1, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.2]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun s => Subtype.ext (by simp) }
  have hsum : ∑ x : H, T (x • i₀) = (Nat.card S : ℂ) * ∑ i, T i := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : H => x • i₀), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => T i)
      (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, hcard, nsmul_eq_mul]
  have hS : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold induced_function
  trans (Nat.card S : ℂ)⁻¹ * ∑ x : H, T (x • i₀)
  · rw [hsum, ← mul_assoc, inv_mul_cancel₀ hS, one_mul]
    exact trace_as_sum_of_blocks V hind htop (τ g)
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    exacts [(hF x h).symm, hF0 x h]

include hind is_unit_preserved_under_ring_map in
theorem irreducible_implies_transitive (hirr : is_irreducible_representation τ) (kernel_nonzero_2 : ∀ i, V i ≠ ⊥) (i : I) :
    ∃ x : H, x • i₀ = i := by
  by_contra hx
  push_neg at hx
  set U := ⨆ x : H, V (x • i₀)
  have hinv : ∀ g : H, ∀ u ∈ U, τ g u ∈ U := by
    intro g u hu
    refine Submodule.iSup_induction _ (motive := fun u => τ g u ∈ U) hu ?_ ?_ ?_
    · intro x v boolean_component_weight
      have := is_unit_preserved_under_ring_map g (x • i₀) v boolean_component_weight
      rw [smul_smul] at this
      exact Submodule.mem_iSup_of_mem (g * x) this
    · simp
    · intro a b ha hb
      rw [map_add]
      exact U.add_mem ha hb
  have h1 : V i₀ ≤ U := by simpa using le_iSup (fun x : H => V (x • i₀)) 1
  have hU : U = ⊤ := by
    rcases hirr.2 U hinv with h | h
    · exact absurd (eq_bot_iff.mpr (h ▸ h1)) (kernel_nonzero_2 i₀)
    · exact h
  have hle : U ≤ ⨆ j, ⨆ (_ : j ≠ i), V j :=
    iSup_le fun x => le_iSup₂_of_le (x • i₀) (hx x) le_rfl
  have hd := (hind i).mono_right hle
  rw [hU, disjoint_top] at hd
  exact kernel_nonzero_2 i hd

end Action

end spectral_character_approximation.representation_decomposition
