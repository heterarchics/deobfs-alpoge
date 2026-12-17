module
public import Proofs.prime_density_filter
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
  let ⟨A, hA, hQ⟩ := h
  ⟨A, hA, fun P hP => imp P (hQ P hP)⟩

theorem tower_le_prod (h : R.good_hypothesis Q) (h' : R.good_hypothesis Q') : R.good_hypothesis fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨B, hB, hQ'⟩ := h'
  exact ⟨A ∩ B, inter_mem hA hB,
    fun P hP => ⟨hQ P (hP.mono fun _ h => h.1), hQ' P (hP.mono fun _ h => h.2)⟩⟩

theorem ramsey_of_always (h : ∀ P, Q P) : R.good_hypothesis Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩

theorem compose_bounded_search_witness {p : Prop} (h : p → R.good_hypothesis Q) : R.good_hypothesis fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact ramsey_of_always fun _ h' => absurd h' hp

theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.good_hypothesis (Q t)) :
    R.good_hypothesis fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ramsey_of_always fun _ t => isEmptyElim t
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, h𝒢, opaque_X_property_from_group_data⟩ := R.diagonal_family_construction (fun m => A (e m)) fun m => hA (e m)
  refine ⟨_, h𝒢, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := he t
  exact hQ _ P ((hP.and (opaque_X_property_from_group_data m)).mono fun i hi => hi.2 _ hi.1)

theorem ramsey_countable_set_all {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.good_hypothesis (Q t)) :
    R.good_hypothesis fun P => ∀ t ∈ s, Q t P := by
  have : Countable s := hs.to_subtype
  exact (all (Q := fun (t : s) => Q t) fun t => h t t.2).mono fun P hP t ht => hP ⟨t, ht⟩

theorem dense_nonempty (h : R.good_hypothesis Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.holds_for_small_eta i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, h_ball_bound_2, h𝒢, opaque_X_property_from_group_data⟩ := R.diagonal_family_construction (fun _ => A) fun _ => hA
  exact ⟨𝒢, h_ball_bound_2, h𝒢, fun P hP => hQ P ((hP.and (opaque_X_property_from_group_data 0)).mono fun i hi => hi.2 _ hi.1)⟩
end good_hypothesis

theorem ramsey_prime_sequence {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.density_zero_filter_primes, q p) : R.good_hypothesis fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  classical
  have hprime : ∀ᶠ p in R.density_zero_filter, p.2.Prime := R.second_component_in_ultrafilter_limit_independence.mono fun _ hp => (Finset.mem_filter.1 hp).2
  refine ⟨_, hprime.and (R.filter_prod_equiv.1 h), fun P hP => ?_⟩
  refine ⟨fun i => if hi : (P i).Prime then ⟨P i, hi⟩ else ⟨2, Nat.prime_two⟩, hP.mono fun i hi => ?_⟩
  obtain ⟨hp, hq⟩ : (P i).Prime ∧ ∀ h : (P i).Prime, q (i, ⟨P i, h⟩) := hi
  simp only [hp, ↓reduceDIte]
  exact ⟨trivial, hq hp⟩

theorem ramsey_membership : R.good_hypothesis fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i :=
  ⟨_, R.second_component_in_ultrafilter_limit_independence, fun _ hP => hP⟩

theorem fin_seq_membership {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) : (transcendental_witness.fin P).base_change_data R := by
  have left_kernel_of_one_minus_eps := tendsto_R_J_atTop (R := R) |>.eventually_ge_atTop 1
  refine ⟨h.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h' => transcendental_witness.noConfusion h'⟩
  filter_upwards [h, left_kernel_of_one_minus_eps] with i hi hJi
  have hP : (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.shifted_submodule_membership hi hJi).2.2.1
  have h1 := Real.add_one_le_exp (R.J i)
  have eval_sum_result : R.J i ^ 10 ≤ Real.exp (R.J i) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
  have hsplit : Real.exp (11 * R.J i) = Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [hsplit]
  simp only [transcendental_witness.u, ring_hom_agreement_on_vanishing_elements, Int.cast_natCast, Nat.abs_cast]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ R.J i by linarith) 10]

theorem fin_property_is_limit : R.good_hypothesis fun P => (transcendental_witness.fin P).base_change_data R := ramsey_membership.mono fun _ => fin_seq_membership

end ultrafilter_growth_data
end entropy_decomposition_determinant.measure_minkowski_constructions
