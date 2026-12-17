import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.invertible_matrix_existence

open Module reduced_basis_valuation
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

section Norm

variable (hν : has_orthogonal_basis b ν ⊤)
include hν

theorem nat_smul (c : Ω) (v : V) : ν (c • v) = b c * ν v := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.smul c (by rw [hs]; trivial)

theorem valuation_add_le_max_valuation_nonarchimedean_properties (v w : V) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.c_plus_8_le_C (by rw [hs]; trivial) (by rw [hs]; trivial)

theorem valuation_zero_valuation_nonarchimedean_properties : ν 0 = 0 := by
  obtain ⟨n, f, hs, hf⟩ := hν
  exact hf.witt_map_zero

theorem valuation_neg_valuation_nonarchimedean_properties (v : V) : ν (-v) = ν v := by
  rw [← neg_one_smul Ω v, nat_smul hν, Valuation.map_neg, map_one, one_mul]

theorem valuation_sub_le_max_valuation_nonarchimedean_properties (v w : V) : ν (v - w) ≤ max (ν v) (ν w) := by
  rw [sub_eq_add_neg, ← valuation_neg_valuation_nonarchimedean_properties hν w]
  exact valuation_add_le_max_valuation_nonarchimedean_properties hν v (-w)

theorem valuation_add_eq_when_dominant {v w : V} (h : ν w < ν v) : ν (v + w) = ν v := by
  refine le_antisymm ((valuation_add_le_max_valuation_nonarchimedean_properties hν v w).trans (max_eq_left h.le).le) ?_
  have h1 : ν v ≤ max (ν (v + w)) (ν w) := by
    simpa [valuation_neg_valuation_nonarchimedean_properties hν] using valuation_add_le_max_valuation_nonarchimedean_properties hν (v + w) (-w)
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.2 h)

theorem norm_sum_le_sup {ι : Type} (s : Finset ι) (x : ι → V) {R : ℝ≥0} (h : ∀ i ∈ s, ν (x i) ≤ R) :
    ν (∑ i ∈ s, x i) ≤ R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_zero_valuation_nonarchimedean_properties hν]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (valuation_add_le_max_valuation_nonarchimedean_properties hν _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem fin_sum_truncation {ι : Type} (s : Finset ι) (x : ι → V) {R : ℝ≥0} (hR : 0 < R) (h : ∀ i ∈ s, ν (x i) < R) :
    ν (∑ i ∈ s, x i) < R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [valuation_zero_valuation_nonarchimedean_properties hν] using hR
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (valuation_add_le_max_valuation_nonarchimedean_properties hν _ _) (max_lt (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

end Norm
theorem fin_sup_eq_max_castSucc_last {m : ℕ} (f : Fin (m + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i : Fin m => f i.castSucc) (f (Fin.last m)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast j => exact (Finset.le_sup (f := fun i : Fin m => f i.castSucc) (Finset.mem_univ j)).trans (le_max_left _ _)
  · exact max_le (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))

theorem orthogonal_basis.norm_monotone_add_span {m : ℕ} {w : V} {g : Fin m → V} (h : orthogonal_basis b ν (Fin.cons w g : Fin (m + 1) → V))
    {v : V} (frame_derivative_formula : v ∈ Submodule.span Ω (Set.range g)) : ν w ≤ ν (w + v) := by
  obtain ⟨β, rfl⟩ := orthogonal_basis.basis_image_in_span v frame_derivative_formula
  have hs : w + ∑ i, β i • g i = ∑ i, (Fin.cons 1 β : Fin (m + 1) → Ω) i • (Fin.cons w g : Fin (m + 1) → V) i := by
    rw [Fin.sum_univ_succ]
    simp
  have h0 : ν w = 1 := by simpa using h.apply 0
  rw [hs, h, h0]
  simpa using Finset.le_sup (f := fun i => b ((Fin.cons 1 β : Fin (m + 1) → Ω) i)) (Finset.mem_univ 0)

theorem norm_condition_singleton (hν : has_orthogonal_basis b ν ⊤) {w : V} (hw : ν w = 1) (g : Fin 0 → V) :
    orthogonal_basis b ν (Fin.cons w g : Fin 1 → V) := by
  intro a
  rw [Fin.sum_univ_one]
  simp [nat_smul hν, hw]

variable (L Ω) in
def house_subadditive_house_and_aeval_bounds_2 {ι : Type} [Fintype ι] (Q : ι → V) (l : ι → L) : V := ∑ i, algebraMap L Ω (l i) • Q i

theorem weighted_comb_additive {ι : Type} [Fintype ι] (Q : ι → V) (l l' : ι → L) :
    house_subadditive_house_and_aeval_bounds_2 L Ω Q (l + l') = house_subadditive_house_and_aeval_bounds_2 L Ω Q l + house_subadditive_house_and_aeval_bounds_2 L Ω Q l' := by
  simp [house_subadditive_house_and_aeval_bounds_2, add_smul, Finset.sum_add_distrib]

theorem weighted_comb_smul {ι : Type} [Fintype ι] (Q : ι → V) (c : L) (l : ι → L) :
    house_subadditive_house_and_aeval_bounds_2 L Ω Q (c • l) = algebraMap L Ω c • house_subadditive_house_and_aeval_bounds_2 L Ω Q l := by
  simp [house_subadditive_house_and_aeval_bounds_2, Finset.smul_sum, mul_smul]

theorem weighted_comb_single {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → V) (i : ι) :
    house_subadditive_house_and_aeval_bounds_2 L Ω Q (Pi.single i 1) = Q i := by
  simp [house_subadditive_house_and_aeval_bounds_2, Pi.single_apply]

theorem extend_norm_condition_via_submodule (hν : has_orthogonal_basis b ν ⊤) (hs : valuation_lattice_structure Ω V V b) (hL : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    {ι : Type} [Fintype ι] (Q : ι → V) (hQ : ∀ i, ν (Q i) ≤ 1)
    (hgen : ∀ v, ν v ≤ 1 → ∃ c : ι → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • Q i)
    {m : ℕ} (g : Fin m → V) (hg : orthogonal_basis b ν g) (hm : m < finrank Ω V) :
    ∃ S : Submodule L (ι → L), S ≠ ⊤ ∧
      ∀ l ∉ S, orthogonal_basis b ν (Fin.snoc g (house_subadditive_house_and_aeval_bounds_2 L Ω Q l) : Fin (m + 1) → V) := by
  classical
  have hh : ∀ l : ι → L, ν (house_subadditive_house_and_aeval_bounds_2 L Ω Q l) ≤ 1 := fun l =>
    norm_sum_le_sup hν _ _ fun i _ => by rw [nat_smul hν]; exact mul_le_one' (hL _) (hQ i)
  let S : Submodule L (ι → L) :=
    { carrier := {l | ∃ c : Fin m → Ω, (∀ i, b (c i) ≤ 1) ∧ ν (house_subadditive_house_and_aeval_bounds_2 L Ω Q l - ∑ i, c i • g i) < 1}
      add_mem' := by
        rintro l l' ⟨c, hc, hl⟩ ⟨c', hc', hl'⟩
        refine ⟨c + c', fun i => (Valuation.map_add b _ _).trans (max_le (hc i) (hc' i)), ?_⟩
        have : house_subadditive_house_and_aeval_bounds_2 L Ω Q (l + l') - ∑ i, (c + c') i • g i =
            (house_subadditive_house_and_aeval_bounds_2 L Ω Q l - ∑ i, c i • g i) + (house_subadditive_house_and_aeval_bounds_2 L Ω Q l' - ∑ i, c' i • g i) := by
          rw [weighted_comb_additive]; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
        rw [this]
        exact lt_of_le_of_lt (valuation_add_le_max_valuation_nonarchimedean_properties hν _ _) (max_lt hl hl')
      zero_mem' := ⟨0, fun _ => by simp, by simp [house_subadditive_house_and_aeval_bounds_2, valuation_zero_valuation_nonarchimedean_properties hν]⟩
      smul_mem' := by
        rintro μ l ⟨c, hc, hl⟩
        refine ⟨fun i => algebraMap L Ω μ * c i, fun i => by rw [map_mul]; exact mul_le_one' (hL μ) (hc i), ?_⟩
        have : house_subadditive_house_and_aeval_bounds_2 L Ω Q (μ • l) - ∑ i, (algebraMap L Ω μ * c i) • g i =
            algebraMap L Ω μ • (house_subadditive_house_and_aeval_bounds_2 L Ω Q l - ∑ i, c i • g i) := by
          rw [weighted_comb_smul, smul_sub, Finset.smul_sum]; simp only [mul_smul]
        rw [this, nat_smul hν]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hL μ)) hl }
  refine ⟨S, ?_, ?_⟩
  · intro hS
    have hC : ∀ i, ∃ c : Fin m → Ω, (∀ j, b (c j) ≤ 1) ∧ ν (Q i - ∑ j, c j • g j) < 1 := by
      intro i
      have : (Pi.single i 1 : ι → L) ∈ S := hS ▸ Submodule.mem_top
      obtain ⟨c, hc, h⟩ := this
      exact ⟨c, hc, by rwa [weighted_comb_single] at h⟩
    choose C spectrum_map_comp implication_chain_2 using hC
    have kernel_nonzero : Submodule.span Ω (Set.range g) ≠ ⊤ := by
      intro h
      have h1 : finrank Ω (Submodule.span Ω (Set.range g)) ≤ m := by
        simpa [Set.finrank] using finrank_range_le_card (R := Ω) g
      rw [h, finrank_top] at h1
      omega
    obtain ⟨r1, s1, e, e', h_deformation, span_ne_bot, h_witness_3⟩ := hs.sub ν ⊤ (Submodule.span Ω (Set.range g)) hν le_top
    have hsub : Set.range (Fin.append e e') ⊆ Set.range e ∪ Set.range e' := by
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left j => exact Or.inl ⟨j, by simp⟩
      | right j => exact Or.inr ⟨j, by simp⟩
    have hs1 : 0 < s1 := by
      by_contra h0
      have h0 : s1 = 0 := by omega
      subst h0
      apply kernel_nonzero
      rw [← h_deformation, eq_top_iff, ← span_ne_bot]
      refine Submodule.span_mono (hsub.trans ?_)
      simp
    let ring_int_embedding : Fin s1 := ⟨0, hs1⟩
    have hu : ν (e' ring_int_embedding) = 1 := by simpa using h_witness_3.apply (Fin.natAdd r1 ring_int_embedding)
    have tail_span : ∀ w ∈ Submodule.span Ω (Set.range g), 1 ≤ ν (e' ring_int_embedding - w) := by
      intro w hw
      rw [← h_deformation] at hw
      obtain ⟨β, rfl⟩ := orthogonal_basis.basis_image_in_span w hw
      have : e' ring_int_embedding - ∑ j, β j • e j =
          ∑ i, (Fin.append (-β) (Pi.single ring_int_embedding 1) : Fin (r1 + s1) → Ω) i • Fin.append e e' i := by
        rw [Fin.sum_univ_add]
        simp [Pi.single_apply]
        abel
      rw [this, h_witness_3]
      simpa using Finset.le_sup (f := fun i => b ((Fin.append (-β) (Pi.single ring_int_embedding 1) : Fin (r1 + s1) → Ω) i))
        (Finset.mem_univ (Fin.natAdd r1 ring_int_embedding))
    obtain ⟨d, hd, hdu⟩ := hgen _ hu.le
    have hw : ∑ i, d i • ∑ j, C i j • g j ∈ Submodule.span Ω (Set.range g) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hlt : ν (e' ring_int_embedding - ∑ i, d i • ∑ j, C i j • g j) < 1 := by
      have : e' ring_int_embedding - ∑ i, d i • ∑ j, C i j • g j = ∑ i, d i • (Q i - ∑ j, C i j • g j) := by
        conv_lhs => rw [hdu]
        simp [smul_sub, Finset.sum_sub_distrib]
      rw [this]
      exact fin_sum_truncation hν _ _ one_pos fun i _ => by
        rw [nat_smul hν]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hd i)) (implication_chain_2 i)
    exact absurd (tail_span _ hw) (not_le.2 hlt)
  · intro l hl a
    set h := house_subadditive_house_and_aeval_bounds_2 L Ω Q l
    have hnot : ∀ c : Fin m → Ω, (∀ i, b (c i) ≤ 1) → 1 ≤ ν (h - ∑ i, c i • g i) :=
      fun c hc => not_lt.1 fun hlt => hl ⟨c, hc, hlt⟩
    have norm_le_one_2 : ν h = 1 := le_antisymm (hh l) (by simpa using hnot 0 (fun _ => by simp))
    rw [Fin.sum_univ_castSucc, fin_sup_eq_max_castSucc_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set x := ∑ i : Fin m, a i.castSucc • g i
    have hx : ν x = Finset.univ.sup fun i : Fin m => b (a i.castSucc) := hg _
    rw [← hx]
    by_cases ha0 : a (Fin.last m) = 0
    · simp [ha0]
    by_cases hlt : b (a (Fin.last m)) < ν x
    · rw [valuation_add_eq_when_dominant hν (by rwa [nat_smul hν, norm_le_one_2, mul_one]), max_eq_left hlt.le]
    replace hlt := not_lt.1 hlt
    have hpos : 0 < b (a (Fin.last m)) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff b).2 ha0
    set c : Fin m → Ω := fun i => -(a i.castSucc / a (Fin.last m))
    have hc : ∀ i, b (c i) ≤ 1 := fun i => by
      simp only [c, Valuation.map_neg, map_div₀]
      rw [div_le_one₀ hpos]
      refine le_trans ?_ hlt
      rw [hx]
      exact Finset.le_sup (f := fun i : Fin m => b (a i.castSucc)) (Finset.mem_univ i)
    have heq : x + a (Fin.last m) • h = a (Fin.last m) • (h - ∑ i, c i • g i) := by
      simp only [c, x, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
      rw [smul_add, Finset.smul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ ha0]
    have h1 : ν (h - ∑ i, c i • g i) = 1 := by
      refine le_antisymm ((valuation_sub_le_max_valuation_nonarchimedean_properties hν _ _).trans (max_le norm_le_one_2.le ?_)) (hnot c hc)
      rw [hg]
      exact Finset.sup_le fun i _ => hc i
    rw [heq, nat_smul hν, h1, mul_one, max_eq_right hlt]

theorem unit_exists_in_ring (hν : has_orthogonal_basis b ν ⊤) {p : V} (hp : p ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ ν (c • p) = 1 := by
  obtain ⟨n, f, hs, hf⟩ := hν
  obtain ⟨α, rfl⟩ := orthogonal_basis.basis_image_in_span p (by rw [hs]; trivial)
  have kernel_nonzero : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (by simp) hp
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero (fun i => b (α i))
  have hsup : ν (∑ i, α i • f i) = b (α j) := by rw [hf, hj]
  have h_mem_biunion : α j ≠ 0 := by
    intro h0
    apply hp
    have cubic_diophantine_bound_for_helper_fn : ∀ i, α i = 0 := fun i => by
      have := Finset.le_sup (f := fun i => b (α i)) (Finset.mem_univ i)
      rw [hj, h0, map_zero] at this
      exact (Valuation.zero_iff b).1 (le_antisymm this zero_le)
    simp [cubic_diophantine_bound_for_helper_fn]
  refine ⟨(α j)⁻¹, inv_ne_zero h_mem_biunion, ?_⟩
  rw [hf.smul _ (by rw [hs]; trivial), hsup, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff b).2 h_mem_biunion)]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.invertible_matrix_existence
