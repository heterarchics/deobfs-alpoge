module

public import Proofs.ultrafilter_prime_limit
public import Proofs.place_type_minkowski

@[expose] public section

open Filter Topology

namespace entropy_decomposition_determinant.measure_minkowski_constructions
namespace ultrafilter_growth_data
variable {R : ultrafilter_growth_data} {Q Q' : (ℕ → ℕ) → Prop}

def good_hypothesis (R : ultrafilter_growth_data) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.density_zero_filter, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P

namespace good_hypothesis

theorem mono (h : R.good_hypothesis Q) (imp : ∀ P, Q P → Q' P) : R.good_hypothesis Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩

theorem ramsey_and (h : R.good_hypothesis Q) (h' : R.good_hypothesis Q') : R.good_hypothesis fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩

theorem ramsey_of_always (h : ∀ P, Q P) : R.good_hypothesis Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem ramsey_imp_const_ramsey_property_combinatorics_2 {p : Prop} (h : p → R.good_hypothesis Q) : R.good_hypothesis fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact ramsey_of_always fun _ hp' => absurd hp' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.good_hypothesis (Q t)) :
    R.good_hypothesis fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ramsey_of_always fun _ => isEmptyElim
  obtain ⟨item, surjective_cover⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, density_zero_filter, sub⟩ := R.measurable_selection_2 (fun m => A (item m)) fun m => hA _
  refine ⟨_, density_zero_filter, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := surjective_cover t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi

theorem ramsey_all_set_countable {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.good_hypothesis (Q t)) :
    R.good_hypothesis fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩

theorem almost_every_nonempty (h : R.good_hypothesis Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.shift_join i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, shift_join, density_zero_filter, sub⟩ := R.measurable_selection_2 (fun _ => A) fun _ => hA
  refine ⟨𝒢, shift_join, density_zero_filter, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end good_hypothesis

theorem prime_sequence_limit_property {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.density_zero_filter_primes, q p) : R.good_hypothesis fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.filter_equiv_sigma_reindex.1 h).and R.eventually_snd_in_set, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
  have prime : (P i).Prime := (R.shifted_submodule_membership hi.2 left_kernel_of_one_minus_eps).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩

theorem membership_implies_limit : R.good_hypothesis fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i := ⟨_, R.eventually_snd_in_set, fun _ h => h⟩

theorem finite_partition_membership {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) : (place_type_measure_minkowski_constructions.fin P).valid_encoding_structure_conditional_midpoint_protocol R := by
  have left_kernel_of_one_minus_eps := ultrafilter_J_tendsto_atTop (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, left_kernel_of_one_minus_eps] with i hi left_kernel_of_one_minus_eps using (R.shifted_submodule_membership hi left_kernel_of_one_minus_eps).1.two_le
  · filter_upwards [h, left_kernel_of_one_minus_eps] with i hi left_kernel_of_one_minus_eps
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [place_type_measure_minkowski_constructions.u, card_le_pow_self, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.shifted_submodule_membership hi left_kernel_of_one_minus_eps).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num

theorem fin_property_is_limit : R.good_hypothesis fun P => (place_type_measure_minkowski_constructions.fin P).valid_encoding_structure_conditional_midpoint_protocol R := membership_implies_limit.mono fun _ => finite_partition_membership

end ultrafilter_growth_data
end entropy_decomposition_determinant.measure_minkowski_constructions
