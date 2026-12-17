module

public import Proofs.induced_char_irreducible_rep
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module


theorem noncentral_normal_abelian_subgroup {H : Type} [Group H] [Fintype H]
    (hH : has_cyclic_normal_p_subgroup H) (hnc : ∃ a b : H, a * b ≠ b * a) :
    ∃ A : Subgroup H, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      ¬ A ≤ Subgroup.center H := by
  obtain ⟨p, C, hp, hcyc, hc_le_n, -, k, hk⟩ := hH
  by_cases h_param_14 : C ≤ Subgroup.center H
  swap
  · refine ⟨C, hc_le_n, fun a ha b hb => ?_, h_param_14⟩
    letI : CommGroup C := IsCyclic.commGroup
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : C) ⟨b, hb⟩)
  haveI : Fact p.Prime := ⟨hp⟩
  set Z := Subgroup.center H
  obtain ⟨a, b, hab⟩ := hnc
  have h_mem_zero_locus : a ∉ Z := fun ha => hab (Subgroup.mem_center_iff.1 ha b).symm
  haveI : Nontrivial (H ⧸ Z) :=
    nontrivial_of_ne ((a : H) : H ⧸ Z) 1 (by rwa [Ne, QuotientGroup.eq_one_iff])
  have hdvd : Z.index ∣ p ^ k := hk ▸ Subgroup.index_dvd_of_le h_param_14
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hpg : IsPGroup p (H ⧸ Z) := IsPGroup.of_card (n := m) hm
  haveI := hpg.center_nontrivial
  obtain ⟨q, hqc, integral_valued_implies_bounded_denominator⟩ := (Subgroup.nontrivial_iff_exists_ne_one _).1 this
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have poly_arg_vanishes : y ∉ Z := fun hy => integral_valued_implies_bounded_denominator ((QuotientGroup.eq_one_iff y).2 hy)
  let S : Set H := insert y (Z : Set H)
  have hS : ∀ x ∈ S, ∀ x' ∈ S, x * x' = x' * x := by
    intro x hx x' hx'
    rcases hx with rfl | hx
    · rcases hx' with rfl | hx'
      · rfl
      · exact Subgroup.mem_center_iff.1 hx' x
    · exact (Subgroup.mem_center_iff.1 hx x').symm
  refine ⟨Subgroup.closure S, ⟨fun n hn g => ?_⟩, fun u hu v boolean_component_weight => ?_, fun hle => ?_⟩
  · induction hn using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · have hconj : ((x * g⁻¹ : H) : H ⧸ Z) = ((g⁻¹ * x : H) : H ⧸ Z) := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
            (Subgroup.mem_center_iff.1 hqc ((g⁻¹ : H) : H ⧸ Z))]
        have hq : ((g * x * g⁻¹ : H) : H ⧸ Z) = (x : H ⧸ Z) := by
          rw [mul_assoc, QuotientGroup.mk_mul, hconj, ← QuotientGroup.mk_mul, mul_inv_cancel_left]
        have hz : (g * x * g⁻¹)⁻¹ * x ∈ Z := QuotientGroup.eq.1 hq
        have hrw : g * x * g⁻¹ = x * ((g * x * g⁻¹)⁻¹ * x)⁻¹ := by group
        rw [hrw]
        exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ (inv_mem hz)))
      · have hx' : g * x * g⁻¹ = x := by
          rw [Subgroup.mem_center_iff.1 hx g, mul_inv_cancel_right]
        rw [hx']
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
    | one => simp
    | mul x x' _ _ hx hx' =>
      have hrw : g * (x * x') * g⁻¹ = (g * x * g⁻¹) * (g * x' * g⁻¹) := by group
      rw [hrw]
      exact mul_mem hx hx'
    | inv x _ hx =>
      have hrw : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [hrw]
      exact inv_mem hx
  · letI : CommGroup (Subgroup.closure S) := Subgroup.closureCommGroupOfComm
      fun x hx x' hx' _ => hS x hx x' hx'
    exact congrArg Subtype.val (mul_comm (⟨u, hu⟩ : Subgroup.closure S) ⟨v, boolean_component_weight⟩)
  · exact poly_arg_vanishes (hle (Subgroup.subset_closure (Set.mem_insert _ _)))

end spectral_character_approximation
