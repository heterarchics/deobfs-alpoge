module
public import Proofs.bounded_height_diophantine

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

variable {ι : Type*}

private def same_color_block_graph (p : ι → ℕ) (𝓑 : Finset (Finset ι)) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => p i = p j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I

private def has_conflicting_neighbor (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  ∃ j, (same_color_block_graph p 𝓑).Reachable i j ∧ ∃ I ∈ 𝓑, j ∈ I ∧ ∃ k ∈ I, p k ≠ p j

private def is_special_vertex (p : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : Prop :=
  p i ≠ 1 ∧ ¬has_conflicting_neighbor p 𝓑 i

private def min_energy_in_component (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (i : ι) : ℕ :=
  sInf (e '' {j | (same_color_block_graph p 𝓑).Reachable i j})

open Classical in
private def adjusted_energy (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (m₀ P : ℕ) (i : ι) : ℕ :=
  if is_special_vertex p 𝓑 i then P * ((min_energy_in_component p e 𝓑 i - m₀) / P) else 0

variable {p e : ι → ℕ} {𝓑 : Finset (Finset ι)}

private theorem adj_implies_same_color_and_block {i j : ι} (h : (same_color_block_graph p 𝓑).Adj i j) :
    p i = p j ∧ i ≠ j ∧ ∃ I ∈ 𝓑, i ∈ I ∧ j ∈ I := by
  rcases (SimpleGraph.fromRel_adj _ _ _).1 h with
    ⟨kernel_nonzero, ⟨hp, I, hI, hi, hj⟩ | ⟨hp, I, hI, hj, hi⟩⟩
  · exact ⟨hp, kernel_nonzero, I, hI, hi, hj⟩
  · exact ⟨hp.symm, kernel_nonzero, I, hI, hi, hj⟩

private theorem reachable_implies_same_color {i j : ι} (h : (same_color_block_graph p 𝓑).Reachable i j) :
    p i = p j := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (adj_implies_same_color_and_block hadj).1.trans ih

private theorem same_color_block_implies_reachable {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hp : p i = p j) : (same_color_block_graph p 𝓑).Reachable i j := by
  by_cases hij : i = j
  · exact hij ▸ SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨hij, Or.inl ⟨hp, I, hI, hi, hj⟩⟩)

private theorem walk_energy_bound {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (w : (same_color_block_graph p 𝓑).Walk u v) : p u ≠ 1 → e u ≤ e v + w.length * B := by
  induction w with
  | nil => intro _; simp
  | cons hadj w ih =>
    intro hp
    obtain ⟨hpe, kernel_nonzero, I, hI, ha, hb⟩ := adj_implies_same_color_and_block hadj
    have h1 := (hB I hI _ ha _ hb kernel_nonzero hp).2 hpe
    have h2 := ih fun h => hp (hpe.trans h)
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    omega

private theorem reachable_energy_bound [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {u v : ι} (h : (same_color_block_graph p 𝓑).Reachable u v) (hp : p u ≠ 1) :
    e u ≤ e v + (Fintype.card ι - 1) * B := by
  obtain ⟨w, hw⟩ := h.exists_isPath
  have hlen := hw.length_lt
  calc e u ≤ e v + w.length * B := walk_energy_bound hB w hp
    _ ≤ e v + (Fintype.card ι - 1) * B := by
      gcongr
      omega

private theorem special_conflict_energy_bound [Fintype ι] {B : ℕ}
    (hB : ∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B))
    {i : ι} (hp : p i ≠ 1) (ha : has_conflicting_neighbor p 𝓑 i) : e i < Fintype.card ι * B := by
  obtain ⟨j, hij, I, hI, hj, k, hk, hpk⟩ := ha
  have hpj : p j ≠ 1 := (reachable_implies_same_color hij) ▸ hp
  have hjk : j ≠ k := fun h => hpk (h ▸ rfl)
  have h1 := (hB I hI j hj k hk hjk hpj).1 (Ne.symm hpk)
  have h2 := reachable_energy_bound hB hij hp
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h3 := Nat.succ_mul (Fintype.card ι - 1) B
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hc] at h3
  omega

private theorem component_invariants {i j : ι} (h : (same_color_block_graph p 𝓑).Reachable i j) :
    min_energy_in_component p e 𝓑 i = min_energy_in_component p e 𝓑 j ∧ (has_conflicting_neighbor p 𝓑 i ↔ has_conflicting_neighbor p 𝓑 j) := by
  refine ⟨?_, ⟨fun ⟨x, hx, hr⟩ => ⟨x, h.symm.trans hx, hr⟩,
    fun ⟨x, hx, hr⟩ => ⟨x, h.trans hx, hr⟩⟩⟩
  have hs : {x | (same_color_block_graph p 𝓑).Reachable i x} = {x | (same_color_block_graph p 𝓑).Reachable j x} :=
    Set.ext fun x => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  simp only [min_energy_in_component, hs]

private theorem adjusted_energy_constant_on_component {m₀ P : ℕ} {i j : ι} (h : (same_color_block_graph p 𝓑).Reachable i j) :
    adjusted_energy p e 𝓑 m₀ P i = adjusted_energy p e 𝓑 m₀ P j := by
  obtain ⟨exists_orthogonal_nilpotent_element, h_self_nhds⟩ := component_invariants (e := e) h
  have hl : is_special_vertex p 𝓑 i ↔ is_special_vertex p 𝓑 j := by
    rw [is_special_vertex, is_special_vertex, reachable_implies_same_color h, h_self_nhds]
  by_cases hi : is_special_vertex p 𝓑 i
  · simp only [adjusted_energy, hi, hl.1 hi, ↓reduceIte, exists_orthogonal_nilpotent_element]
  · simp only [adjusted_energy, hi, mt hl.2 hi, ↓reduceIte]

private theorem min_energy_achieved (i : ι) :
    (∃ j, (same_color_block_graph p 𝓑).Reachable i j ∧ e j = min_energy_in_component p e 𝓑 i) ∧
      ∀ j, (same_color_block_graph p 𝓑).Reachable i j → min_energy_in_component p e 𝓑 i ≤ e j := by
  refine ⟨?_, fun j hj => Nat.sInf_le ⟨j, hj, rfl⟩⟩
  obtain ⟨j, hj, poly_subst_rename⟩ := Nat.sInf_mem (s := e '' {j | (same_color_block_graph p 𝓑).Reachable i j})
    ⟨e i, i, SimpleGraph.Reachable.refl _, rfl⟩
  exact ⟨j, hj, poly_subst_rename⟩

private theorem adjusted_energy_divisibility_and_bounds {m₀ P : ℕ} (hP : 0 < P) (i : ι) :
    P ∣ adjusted_energy p e 𝓑 m₀ P i ∧ adjusted_energy p e 𝓑 m₀ P i ≤ min_energy_in_component p e 𝓑 i - m₀ ∧
      (is_special_vertex p 𝓑 i → min_energy_in_component p e 𝓑 i - m₀ < adjusted_energy p e 𝓑 m₀ P i + P) ∧
      (¬is_special_vertex p 𝓑 i → adjusted_energy p e 𝓑 m₀ P i = 0) := by
  by_cases hi : is_special_vertex p 𝓑 i
  · have boolean_component_weight : adjusted_energy p e 𝓑 m₀ P i = P * ((min_energy_in_component p e 𝓑 i - m₀) / P) := by
      simp only [adjusted_energy, hi, ↓reduceIte]
    rw [boolean_component_weight]
    have h1 := Nat.div_add_mod (min_energy_in_component p e 𝓑 i - m₀) P
    have h2 := Nat.mod_lt (min_energy_in_component p e 𝓑 i - m₀) hP
    exact ⟨Dvd.intro _ rfl, Nat.mul_div_le _ _, fun _ => by omega, fun h => absurd hi h⟩
  · have boolean_component_weight : adjusted_energy p e 𝓑 m₀ P i = 0 := by simp only [adjusted_energy, hi, ↓reduceIte]
    rw [boolean_component_weight]
    exact ⟨dvd_zero _, Nat.zero_le _, fun h => absurd h hi, fun _ => rfl⟩

private theorem special_block_color_constancy {I : Finset ι} (hI : I ∈ 𝓑) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (hl : is_special_vertex p 𝓑 i) : p j = p i ∧ (same_color_block_graph p 𝓑).Reachable i j := by
  have hpj : p j = p i := by
    by_contra h
    exact hl.2 ⟨i, SimpleGraph.Reachable.refl _, I, hI, hi, j, hj, h⟩
  exact ⟨hpj, same_color_block_implies_reachable hI hi hj hpj.symm⟩

public theorem exponent_reduction_mod_p_preserves_structure : exponent_reduction_property := by
  intro ι _ _ p e 𝓑 B m₀ P hP hB
  have hle : ∀ i, adjusted_energy p e 𝓑 m₀ P i ≤ e i := fun i =>
    (adjusted_energy_divisibility_and_bounds (e := e) (m₀ := m₀) hP i).2.1.trans
      ((Nat.sub_le _ _).trans ((min_energy_achieved i).2 i (SimpleGraph.Reachable.refl _)))
  refine ⟨fun i => e i - adjusted_energy p e 𝓑 m₀ P i, fun i => ⟨Nat.sub_le _ _, ?_, fun hlt => ?_⟩,
    fun i hp => ?_, fun I hI => ?_⟩ <;> dsimp only at *
  · rw [Nat.sub_sub_self (hle i)]
    exact (adjusted_energy_divisibility_and_bounds hP i).1
  · obtain ⟨-, h2, -, h4⟩ := adjusted_energy_divisibility_and_bounds (e := e) (m₀ := m₀) hP i
    have hl : is_special_vertex p 𝓑 i := by
      by_contra h
      have := h4 h
      omega
    have exists_orthogonal_nilpotent_element := (min_energy_achieved (p := p) (e := e) (𝓑 := 𝓑) i).2 i (SimpleGraph.Reachable.refl _)
    exact ⟨by omega, hl.1⟩
  · by_cases ha : has_conflicting_neighbor p 𝓑 i
    · have h1 := special_conflict_energy_bound hB hp ha
      have h2 := (adjusted_energy_divisibility_and_bounds (e := e) (m₀ := m₀) hP i).2.2.2 fun h => h.2 ha
      omega
    · have hl : is_special_vertex p 𝓑 i := ⟨hp, ha⟩
      obtain ⟨-, -, h3, -⟩ := adjusted_energy_divisibility_and_bounds (e := e) (m₀ := m₀) hP i
      have h3 := h3 hl
      obtain ⟨j, hj, poly_subst_rename⟩ := (min_energy_achieved (e := e) i).1
      have h4 := reachable_energy_bound hB hj hp
      have h5 : (Fintype.card ι - 1) * B ≤ Fintype.card ι * B :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
  · by_cases ideal_restriction_norm_bound : ∃ i ∈ I, is_special_vertex p 𝓑 i
    · obtain ⟨i₀, hi₀, hl₀⟩ := ideal_restriction_norm_bound
      refine ⟨adjusted_energy p e 𝓑 m₀ P i₀, fun i hi => ⟨?_, fun _ j hj => ?_⟩⟩
      · rw [adjusted_energy_constant_on_component (special_block_color_constancy hI hi₀ hi hl₀).2]
        have := hle i
        omega
      · rw [(special_block_color_constancy hI hi₀ hj hl₀).1, (special_block_color_constancy hI hi₀ hi hl₀).1]
    · refine ⟨0, fun i hi => ⟨?_, fun h => absurd h (lt_irrefl 0)⟩⟩
      rw [(adjusted_energy_divisibility_and_bounds (e := e) (m₀ := m₀) hP i).2.2.2 fun hl => ideal_restriction_norm_bound ⟨i, hi, hl⟩]
      simp

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
