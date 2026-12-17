module

public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, saturation_set → Λ α}

open Classical in
theorem family_independence_from_indexed (hT : mutually_independent T) {Δ : σ → Type} {A : ∀ α, saturation_set → Δ α}
    (hA : ∀ α, measurable_wrt (A α) (T α)) : mutually_independent A := by
  refine ⟨fun α => (hT.1 α).pair_relation_base (hA α), fun c => ?_⟩
  let S : ∀ α, Finset (Λ α) := fun α => Finset.univ.filter fun v => ∃ ω, T α ω = v ∧ A α ω = c α
  have hS : ∀ α ω, A α ω = c α ↔ T α ω ∈ S α := by
    intro α ω
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, rfl, h⟩
    · intro h
      obtain ⟨ω', h1, h2⟩ := (Finset.mem_filter.1 h).2
      exact (hA α ω' ω h1).symm.trans h2
  have hloc : Loc fun ω α => T α ω := Loc.iInf_mem_x hT.1
  have e1 : probability_x (fun ω => ∀ α, A α ω = c α) = probability_x (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) := by
    refine probability_congr fun ω => ?_
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun α => hS α ω
  have e2 : probability_x (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) =
      ∑ v ∈ Fintype.piFinset S, ∏ α, probability_x (fun ω => T α ω = v α) := by
    rw [loc_expectation_finite_sum hloc (· ∈ Fintype.piFinset S) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hT.2 v]
    exact probability_congr fun ω => funext_iff
  have g_inverse_lipschitz : ∀ α, probability_x (fun ω => A α ω = c α) = ∑ u ∈ S α, probability_x (fun ω => T α ω = u) := by
    intro α
    rw [probability_congr fun ω => hS α ω]
    rw [loc_expectation_finite_sum (hT.1 α) (· ∈ S α) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [e1, e2, Finset.prod_congr rfl fun α _ => g_inverse_lipschitz α, Finset.prod_univ_sum]

theorem independence_of_independent_families (hT : mutually_independent T) {Δ Δ' : σ → Type} {A : ∀ α, saturation_set → Δ α} {B : ∀ α, saturation_set → Δ' α}
    (hA : ∀ α, measurable_wrt (A α) (T α)) (hB : ∀ α, measurable_wrt (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have hAB : ∀ α, measurable_wrt (pair_height_add (A α) (B α)) (T α) := fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h)
  have iA := family_independence_from_indexed hT hA
  have identity_in_set := family_independence_from_indexed hT hB
  have fintype_instance := family_independence_from_indexed hT hAB
  refine ⟨Loc.iInf_mem_x iA.1, Loc.iInf_mem_x identity_in_set.1, fun a b => ?_⟩
  have e1 : probability_x (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      probability_x (fun ω => ∀ α, pair_height_add (A α) (B α) ω = (a α, b α)) := by
    refine probability_congr fun ω => ?_
    simp only [funext_iff, Prod.mk.injEq, pair_height_add]
    exact forall_and.symm
  have e2 : probability_x (fun ω => (fun α => A α ω) = a) = probability_x (fun ω => ∀ α, A α ω = a α) :=
    probability_congr fun ω => funext_iff
  have g_inverse_lipschitz : probability_x (fun ω => (fun α => B α ω) = b) = probability_x (fun ω => ∀ α, B α ω = b α) :=
    probability_congr fun ω => funext_iff
  rw [e1, e2, g_inverse_lipschitz, fintype_instance.2, iA.2, identity_in_set.2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← (hi α).2.2]
  refine probability_congr fun ω => ?_
  simp only [pair_height_add, Prod.mk.injEq]

theorem independence_of_split_components {Λ₀ Λ₁ Λ₂ : Type} [Fintype Λ₀] [Fintype Λ₁] [Fintype Λ₂] {M : saturation_set → Λ₀}
    (hM : proper_analytic_action_data M) (e : Λ₀ ≃ Λ₁ × Λ₂) : Indep (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2) := by
  have h := equiv_preserves_valid_config hM e
  have h' : proper_analytic_action_data (pair_height_add (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2)) := by
    simpa [pair_height_add] using h
  exact (indep_pair_iff_probabilistic_independence_bounds_3.1 h').2.2

theorem loc_implies_indep_trivial {Γ₀ h_delta_5 : Type} (c : Γ₀) {B : saturation_set → h_delta_5} (hB : Loc B) : Indep (fun _ : saturation_set => c) B := by
  refine ⟨⟨∅, fun _ _ _ => rfl⟩, hB, fun a b => ?_⟩
  by_cases h : c = a
  · subst h
    rw [probability_of_true_event (A := fun _ : saturation_set => c = c) fun _ => rfl, one_mul]
    exact probability_congr fun ω => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rw [probability_of_false_event (A := fun _ : saturation_set => c = a) fun _ => h, zero_mul]
    exact probability_of_false_event fun ω h' => h h'.1

theorem independence_of_sum_injections {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, saturation_set → Γ j} {Z' : ∀ j, saturation_set → Δ j}
    (hP : mutually_independent fun j => pair_height_add (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    mutually_independent (fun x : ι ⊕ ι => Sum.rec (motive := fun x => saturation_set → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · cases x with
    | inl j => exact (hi j).1
    | inr j => exact (hi j).2.1
  · have e1 : probability_x (fun ω => ∀ x : ι ⊕ ι, Sum.rec (motive := fun x => saturation_set → Sum.elim Γ Δ x) Z Z' x ω = c x) =
        probability_x (fun ω => ∀ j, pair_height_add (Z j) (Z' j) ω = (c (Sum.inl j), c (Sum.inr j))) := by
      refine probability_congr fun ω => ?_
      simp only [Sum.forall, pair_height_add]
      exact ⟨fun h j => Prod.ext (h.1 j) (h.2 j),
        fun h => ⟨fun a => congrArg Prod.fst (h a), fun b => congrArg Prod.snd (h b)⟩⟩
    have e2 := hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))
    simp only at e2
    refine e1.trans (e2.trans ?_)
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (probability_congr fun ω => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩).trans
      ((hi j).2.2 (c (Sum.inl j)) (c (Sum.inr j)))

end additive_combinatorics_sieve
