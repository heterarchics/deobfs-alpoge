module
public import Proofs.bounded_height_diophantine

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private theorem measurable_existential_coset {k : ℕ} {ι : Type} [Finite ι] (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : coset_union_set {x | ∃ l, x - c l ∈ H l} := by
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, c ∘ e.symm, H ∘ e.symm, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨e l, by simpa using hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨e.symm l, hl⟩

private theorem measurable_empty_set {k : ℕ} : coset_union_set (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem measurable_single_coset {k : ℕ} (c : Fin k → ℤ) (H : AddSubgroup (Fin k → ℤ)) :
    coset_union_set {x | x - c ∈ H} :=
  ⟨1, fun _ => c, fun _ => H, by ext x; simp⟩

private theorem measurable_finite_union {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, coset_union_set (E i)) : coset_union_set (⋃ i, E i) := by
  choose m c H q_exists using hE
  have hU : ⋃ i, E i = {x | ∃ p : (Σ i, Fin (m i)), x - c p.1 p.2 ∈ H p.1 p.2} := by
    ext x
    simp only [Set.mem_iUnion, q_exists, Set.mem_ofPred_eq, Sigma.exists]
  rw [hU]
  exact measurable_existential_coset (fun p : (Σ i, Fin (m i)) => c p.1 p.2)
    (fun p : (Σ i, Fin (m i)) => H p.1 p.2)

private theorem measurable_intersection_cosets {k : ℕ} {ι : Type} (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : coset_union_set {x | ∀ i, x - c i ∈ H i} := by
  by_cases h : ∃ x₀, ∀ i, x₀ - c i ∈ H i
  · obtain ⟨x₀, hx₀⟩ := h
    have hC : {x | ∀ i, x - c i ∈ H i} = {x | x - x₀ ∈ ⨅ i, H i} := by
      ext x
      simp only [Set.mem_ofPred_eq, AddSubgroup.mem_iInf]
      refine forall_congr' fun i => ?_
      have hx : x - c i = (x - x₀) + (x₀ - c i) := by abel
      rw [hx]
      exact add_mem_cancel_right (hx₀ i)
    rw [hC]
    exact measurable_single_coset x₀ _
  · have hC : {x | ∀ i, x - c i ∈ H i} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    rw [hC]
    exact measurable_empty_set

private theorem measurable_finite_intersection_height_and_lattice_definitions {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, coset_union_set (E i)) : coset_union_set (⋂ i, E i) := by
  choose m c H q_exists using hE
  have hI : ⋂ i, E i = ⋃ f : (∀ i, Fin (m i)), {x | ∀ i, x - c i (f i) ∈ H i (f i)} := by
    ext x
    simp only [Set.mem_iInter, q_exists, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact Classical.skolem
  rw [hI]
  exact measurable_finite_union _ fun f => measurable_intersection_cosets _ _

private def annihilator_subgroup_height_and_lattice_definitions {G : Type} [CommGroup G] {k m : ℕ} (γ : Fin m → Fin k → G) :
    AddSubgroup (Fin k → ℤ) where
  carrier := {n | ∀ l, ∏ i, γ l i ^ n i = 1}
  zero_mem' := by
    intro l
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro l
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ha l, hb l, mul_one]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro l
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, ha l, inv_one]

private theorem annihilator_subgroup_iff {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (n : Fin k → ℤ) :
    n ∈ annihilator_subgroup_height_and_lattice_definitions γ ↔ ∀ l, ∏ i, γ l i ^ n i = 1 :=
  Iff.rfl

private theorem solution_set_is_subgroup {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (c : Fin m → G) :
    coset_union_set {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} := by
  by_cases h : ∃ n₀ : Fin k → ℤ, ∀ l, ∏ i, γ l i ^ n₀ i = c l
  · obtain ⟨n₀, hn₀⟩ := h
    have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} =
        {n | n - n₀ ∈ annihilator_subgroup_height_and_lattice_definitions γ} := by
      ext n
      simp only [Set.mem_ofPred_eq, annihilator_subgroup_iff]
      refine forall_congr' fun l => ?_
      simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hn₀ l,
        mul_inv_eq_one]
    rw [hC]
    exact measurable_single_coset n₀ _
  · have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hn => h ⟨n, hn⟩
    rw [hC]
    exact measurable_empty_set

theorem integer_linear_system_closure_height_and_lattice_definitions_2 : integer_linear_system_closure_height_and_lattice_definitions_3 := by
  unfold integer_linear_system_closure_height_and_lattice_definitions_3
  refine ⟨?_, ?_, ?_⟩
  · intro G _ k m γ c
    exact solution_set_is_subgroup γ c
  · intro k ι _ E hE
    exact measurable_finite_union E hE
  · intro k ι _ E hE
    exact measurable_finite_intersection_height_and_lattice_definitions E hE

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
