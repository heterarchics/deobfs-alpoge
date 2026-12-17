module

public import Proofs.ultrafilter_limit_independence_2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
open ultrafilter_growth_data entropy_asymptotic_bounds

variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] [DecidableEq σ]

def mixed_remainder_quotient_map (Q : ℕ → ℕ) (T X : indexed_integer_family_abbrev) : indexed_integer_family_abbrev := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem loc_preservation_under_truncation (Q : ℕ → ℕ) {T X : indexed_integer_family_abbrev} (h_lattice_le_t : ∀ i, Loc (T i)) (box_dim : ∀ i, Loc (X i))
    (i : ℕ) : Loc (mixed_remainder_quotient_map Q T X i) :=
  ((h_lattice_le_t i).pair_height_add (box_dim i)).comp fun p : ℤ × ℤ => (Q i : ℤ) * (p.1 / Q i) + p.2 % Q i

theorem truncation_congruence_kernel_distance_bounds (Q : ℕ → ℕ) (T X : indexed_integer_family_abbrev) (i ω) :
    X i ω ≡ mixed_remainder_quotient_map Q T X i ω [ZMOD Q i] := by
  simp [mixed_remainder_quotient_map, Int.ModEq]

theorem equiv_preserved_under_truncation {Q : ℕ → ℕ} {X X₂ : indexed_integer_family_abbrev} (h : R.SubmoduleRelation Q X₂ X) (T : indexed_integer_family_abbrev) :
    R.SubmoduleRelation Q X₂ (mixed_remainder_quotient_map Q T X) := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr ⟨(·.trans (truncation_congruence_kernel_distance_bounds Q T X i ω)), (·.trans (truncation_congruence_kernel_distance_bounds Q T X i ω).symm)⟩

theorem equiv_preserved_under_truncation_both {Q : ℕ → ℕ} {X X₂ : indexed_integer_family_abbrev} (h : R.SubmoduleRelation Q X₂ X) (T : indexed_integer_family_abbrev) :
    R.disagreement_measure_negligible (mixed_remainder_quotient_map Q T X₂) (mixed_remainder_quotient_map Q T X) := by
  refine h.mono (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω e => hω ?_
  simp only [mixed_remainder_quotient_map, e.eq]

theorem congruence_reflexive (Q : ℕ → ℕ) (X : indexed_integer_family_abbrev) : R.SubmoduleRelation Q X X :=
  R.zero_is_small.congr' (Eventually.of_forall fun i => by simp [Int.ModEq])

theorem congruence_symmetric {Q : ℕ → ℕ} {X X₂ : indexed_integer_family_abbrev} (h : R.SubmoduleRelation Q X X₂) : R.SubmoduleRelation Q X₂ X := by
  refine h.congr' (Eventually.of_forall fun i => ?_)
  congr 1; ext ω
  exact not_congr Int.modEq_comm

theorem congruence_transitive {Q : ℕ → ℕ} {X Y Z : indexed_integer_family_abbrev} (h : R.SubmoduleRelation Q X Y) (h' : R.SubmoduleRelation Q Y Z) :
    R.SubmoduleRelation Q X Z := by
  refine (h.add h').mono (fun _ => measureReal_nonneg) fun i =>
    (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc hω
  exact hω (hc.1.trans hc.2)

theorem indep_fun_composition_kernel_distance_bounds_3 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : saturation_set → ℤ}
    {g : saturation_set → ι → ℤ} {g' : saturation_set → γ} (h : IndepFun f g e7_structure) (F : (ι → ℤ) → γ)
    (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' e7_structure := by
  obtain rfl : g' = F ∘ g := funext e
  exact h.comp measurable_id (measurable_of_countable F)

theorem truncation_preserves_independence_and_convergence {τ : Type} [Fintype τ] {X T : indexed_integer_family_abbrev} {x} {V : τ → indexed_integer_family_abbrev} (hX : R.equidistribution_bound_probabilistic_independence_bounds X x)
    (hT : R.equidistribution_bound_probabilistic_independence_bounds T x) (l : ∀ β i, Loc (V β i)) (h_sieve_params : R.joint_independence X V)
    (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) e7_structure)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.equidistribution_bound_probabilistic_independence_bounds (mixed_remainder_quotient_map Q T X) x ∧ R.joint_independence (mixed_remainder_quotient_map Q T X) V := by
  have hd := summability_ratio_bound (R := R) (hQ.mono fun _ h => h.2)
  have h_lattice_le_t : ∀ i, Loc (T i) := hT.1 ()
  have box_dim : ∀ i, Loc (X i) := hX.1 ()
  rw [show mixed_remainder_quotient_map Q T X = ring_hom_agreement_on_vanishing_elements Q • (fun i ω => T i ω / Q i) + fun i ω => X i ω % Q i by
    funext i ω; simp only [mixed_remainder_quotient_map, Pi.add_apply, smul_apply_pointwise, ring_hom_agreement_on_vanishing_elements]]
  refine mixture_preserves_regularity (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i)
    (fun i => (h_lattice_le_t i).comp (· / (Q i : ℤ))) (fun i => (box_dim i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    ((((hT.implies_ultrafilter_limit_independence.add hd).add ((indep_implies_joint hX h_sieve_params).add hd))).mono'
      (Eventually.of_forall fun _ => divergence_nonneg_measure_minkowski_constructions _ _) (hQ.mono fun i h => ?_))
  exact division_modulus_divergence_bound (h_lattice_le_t i) (box_dim i) (entropy_decomposition_determinant.probabilistic_independence_bounds.Loc.iInf_mem_x fun β => l β i) (x i) h.1 (hi i)

theorem update_preserves_independence_kernel_distance_bounds {A : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence A z) (α : σ) {X : indexed_integer_family_abbrev}
    (hX : R.equidistribution_bound_probabilistic_independence_bounds X (z α)) (hi : R.joint_independence X fun β : {β // β ≠ α} => A β) :
    R.indexed_family_independence (Function.update A α X) z := by
  have h' := ((h.comp (Function.Embedding.subtype fun β => β ≠ α)).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h' using 1 <;> funext β <;> by_cases hβ : β = α
  all_goals first | (subst hβ; simp) | simp [hβ, Equiv.optionSubtypeNe_symm_of_ne hβ]

theorem update_preserves_independence_with_truncation {A : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence A z) (α : σ) {T : indexed_integer_family_abbrev}
    (hT : R.equidistribution_bound_probabilistic_independence_bounds T (z α)) (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) e7_structure) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.indexed_family_independence (Function.update A α (mixed_remainder_quotient_map Q T (A α))) z := by
  obtain ⟨hs, hn⟩ := truncation_preserves_independence_and_convergence (h.sum_satisfies α) hT (fun β : {β // β ≠ α} => h.1 β)
    (h.indep_of_indep_compl α Subtype.val fun β => β.2)
    (fun i => indep_fun_composition_kernel_distance_bounds_3 (hi i) (fun g => (g α, fun β : {β // β ≠ α} => g β)) fun _ => rfl) hQ
  exact update_preserves_independence_kernel_distance_bounds h α hs hn

theorem relation_preserved_under_local_equivalence_update {A : σ → indexed_integer_family_abbrev} {z} {α : σ} {X X' : indexed_integer_family_abbrev}
    (h : R.indexed_family_independence (Function.update A α X) z) (l : ∀ i, Loc (X' i)) (e : R.disagreement_measure_negligible X X') :
    R.indexed_family_independence (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β i => by
    by_cases hβ : β = α
    · subst hβ; simpa using l i
    · simpa [hβ] using h.1 β i
  refine h.transfer_ultrafilter_limit_independence l' (of_ultrafilter_limit_independence h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · subst hβ; simpa using e
  · simpa [hβ] using disagreement_measure_negligible.identity_2 (R := R) (A β)

omit [Fintype σ] in
theorem piecewise_unchanged_outside_support {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → indexed_integer_family_abbrev)
    (X : indexed_integer_family_abbrev) : s.piecewise (Function.update C α X) A = s.piecewise C A := by
  funext β
  by_cases hβ : β ∈ s
  · simp [hβ, Function.update_of_ne (ne_of_mem_of_not_mem hβ hα)]
  · simp [hβ]

theorem extend_relation_to_insert {A C : σ → indexed_integer_family_abbrev} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.indexed_family_independence (s.piecewise C A) z) {T : indexed_integer_family_abbrev} (hT : R.equidistribution_bound_probabilistic_independence_bounds T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) e7_structure) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : indexed_integer_family_abbrev}
    (box_dim : ∀ i, Loc (X i)) (hX : R.SubmoduleRelation Q (A α) X) :
    ∀ s ⊆ insert α t, R.indexed_family_independence (s.piecewise (Function.update C α (mixed_remainder_quotient_map Q T X)) A) z := by
  intro s hs
  by_cases hα : α ∈ s
  · have hs' : s.erase α ⊆ t := fun β hβ =>
      (Finset.mem_insert.1 (hs (Finset.mem_of_mem_erase hβ))).resolve_left
        (Finset.ne_of_mem_erase hβ)
    have hg := update_preserves_independence_with_truncation (h _ hs') α (by simpa using hT) (Q := Q)
      (fun i => indep_fun_composition_kernel_distance_bounds_3 (hi i)
        (fun g β => if β ∈ s.erase α then g (.inl β) else g (.inr β))
        fun ω => by funext β; by_cases hb : β ∈ s.erase α <;> simp [hb]) (by simpa using hQ)
    convert relation_preserved_under_local_equivalence_update hg (loc_preservation_under_truncation Q (hT.1 ()) box_dim)
      (equiv_preserved_under_truncation_both (by simpa using hX) T) using 2
    funext β
    by_cases hb : β = α
    · subst hb; simp [hα]
    · by_cases hbs : β ∈ s <;> simp [hb, hbs]
  · rw [piecewise_unchanged_outside_support hα]
    exact h s fun β hβ => (Finset.mem_insert.1 (hs hβ)).resolve_left fun e => hα (e ▸ hβ)

theorem existence_of_interpolating_function_kernel_distance_bounds {Z Z₂ : σ → indexed_integer_family_abbrev} {z} (h : R.indexed_family_independence Z z) (h₂ : R.indexed_family_independence Z₂ z)
    (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.SubmoduleRelation (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → indexed_integer_family_abbrev, (∀ α i, Loc (C α i)) ∧ (∀ α, R.SubmoduleRelation (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.indexed_family_independence (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.indexed_family_independence (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => congruence_reflexive _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rw [Finset.subset_empty.1 hs, Finset.piecewise_empty] <;> assumption
  | @insert α t hα ih =>
    obtain ⟨C, h_c_bound, C_map_subtype_commutes, h₁, h₂'⟩ := ih
    obtain ⟨T, hT, hTi⟩ := entropy_dual_neg (Z := Sum.elim C (Sum.elim Z Z₂))
      (by rintro (γ | γ | γ) i; exacts [h_c_bound γ i, h.1 γ i, h₂.1 γ i]) (h.2.1 α)
    refine ⟨Function.update C α (mixed_remainder_quotient_map (Q α) T (Z α)), fun β i => ?_, fun β => ?_,
      extend_relation_to_insert h₁ hT (fun i => indep_fun_composition_kernel_distance_bounds_3 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inl)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (congruence_reflexive _ _),
      extend_relation_to_insert h₂' hT (fun i => indep_fun_composition_kernel_distance_bounds_3 (hTi i)
        (fun g => Sum.elim (g ∘ .inl) (g ∘ .inr ∘ .inr)) fun ω => by funext β; rcases β <;> rfl)
        (hQ α) (h.1 α) (congruence_symmetric (hc α))⟩
    · by_cases hb : β = α
      · subst hb; simpa using loc_preservation_under_truncation (Q β) (hT.1 ()) (h.1 β) i
      · simpa [hb] using h_c_bound β i
    · by_cases hb : β = α
      · subst hb; simpa using equiv_preserved_under_truncation (congruence_reflexive (R := R) (Q β) (Z β)) T
      · simpa [hb] using C_map_subtype_commutes β

end entropy_decomposition_determinant.measure_minkowski_constructions.kernel_distance_bounds
