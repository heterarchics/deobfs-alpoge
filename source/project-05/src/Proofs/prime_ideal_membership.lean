module
public import Proofs.valuation_ring_specialization
public import Proofs.ideal_vanishing_reduction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial main_induction_scheme Pointwise

namespace torsion_and_empty_locus
variable (S : number_field_setup)

theorem aeval_rep_vanishes_iff {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.pointed_stalk_hom L}
    {x : Fin (S.r + 1) → L} (h : P.compatibility_condition_extension_data_boundedness x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := h.membership_iff_range_subset (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩)
  simpa [gluing_data_structure_derivation_height_main.pointed_stalk_hom.is_pull_family] using this

theorem property_via_algebraic_point (h_cond_3 : prime_difference_in_submodule) (h_t_mem_invariant : S.G.valuation_transfer_property_derivation_height_main_3) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : aeval_scaling_coefficients σ) {Γ Γ₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)}
    (h_gamma_2 : Γ₀.FG) (log_height_division_bound : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)}
    (h_homogeneous_in_set : ∀ q, (∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra S.E K] [Algebra S.k K] [IsScalarTower S.k S.E K] (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) :
    def_approximation_property_valuation_approximation_2 Γ σ o I := by
  classical
  by_cases kernel_nonzero : ∃ s₀, lift_preservation_proofs Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (kernel_nonzero ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := kernel_nonzero
  have hmem : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, (∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (h_homogeneous_in_set q h)
  have h_inr_eq_one : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have coeff_norm_bound : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.system_aeval_vanishing S.homogeneous i
  have hIn : S.ω.base_point_condition o ξ := ⟨ho, h_inr_eq_one, coeff_norm_bound⟩
  obtain ⟨P₀, hP₀⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous coeff_norm_bound ⟨o, ho, by rw [h_inr_eq_one]; exact one_ne_zero⟩
  have hspec : ∀ P, lift_preservation_proofs Γ σ o I P → P ∈ S.frobenius_twisted_vector P₀ := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing (E := S.E) hP₀ h3 h_inr_eq_one h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have hgen : S.is_denominator P₀ := ⟨o, ξ, hIn, hP₀, hadj⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : S.vanishing_condition_transcendence_setup {p ∈ S.frobenius_twisted_vector P₀ | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P₀ := by
    intro q e hq h
    rw [aeval_rep_vanishes_iff S hP₀ hq]
    refine hmem q fun P x h1 h2 h3 h4 h5 => ?_
    have hP := h P ⟨hspec P ⟨h1, h2, x, h3, h4, h5⟩, log_height_division_bound P h1⟩
    rwa [aeval_rep_vanishes_iff S h3 hq, MvPolynomial.aeval_def, Algebra.algebraMap_self] at hP
  have main_bound_applied := h_cond_3 S K P₀ h_t_mem_invariant hgen Γ₀ h_gamma_2 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hstab : ∀ b ∈ S.stabilizer_subgroup_transcendence_setup P₀, ∀ p ∈ S.frobenius_twisted_vector P₀, b + p ∈ S.frobenius_twisted_vector P₀ := by
    intro b hb p hp
    have h := Set.vadd_mem_vadd_set (a := b) hp
    rwa [AddAction.mem_stabilizer_iff.1 hb, vadd_eq_add] at h
  have h_is_pull_family_4 : gluing_data_structure_derivation_height_main.pointed_stalk_hom.is_pull_family P₀ σ := (hP₀.membership_iff_range_subset hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.membership_iff_range_subset hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have hspec_applied := hspec s₀ hs₀
  let H : AddSubgroup (S.G.pointed_stalk_hom S.E) :=
    { carrier := {b | b ∈ Γ ∧ s₀ + b ∈ S.frobenius_twisted_vector P₀}
      zero_mem' := ⟨Γ.zero_mem, by simpa using hspec_applied⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := hstab _ (main_bound_applied _ ha.2 _ hspec_applied) _ hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := hstab _ (main_bound_applied _ hspec_applied _ ha.2) _ hspec_applied
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have left_cancellation_x : ∀ P : S.G.pointed_stalk_hom S.E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [left_cancellation_x] at h2
    have h2' : P₀.structure_equivalence_under_substitution S.E P := h2
    refine ⟨by simpa [left_cancellation_x] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2' (σ i) e he (h_is_pull_family_4 i)
  · show s₀ + (P - s₀) ∈ S.frobenius_twisted_vector P₀
    rw [left_cancellation_x]
    exact hspec P hP

theorem property_via_prime_ideal (h_cond_3 : prime_difference_in_submodule) (h_t_mem_invariant : S.G.valuation_transfer_property_derivation_height_main_3) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : aeval_scaling_coefficients σ) {Γ Γ₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)}
    (h_gamma_2 : Γ₀.FG) (log_height_division_bound : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (h_homogeneous_in_set : ∀ q, (∀ P x, P ∈ Γ → P.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    def_approximation_property_valuation_approximation_2 Γ σ o I := by
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let ξ : Fin (S.r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A (FractionRing A)).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine property_via_algebraic_point S h_cond_3 h_t_mem_invariant hσ h_gamma_2 log_height_division_bound ho h_homogeneous_in_set ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin S.E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end torsion_and_empty_locus

theorem main_result_92 : torsion_and_empty_locus := by
  intro h_cond_3 k _ _ r ι ι' ρ hρ ω G hS h_span_ideal h_t_mem_invariant E _ _ _ σ hσ Γ Γ₀ h_gamma_2 log_height_division_bound
  classical
  let S : number_field_setup :=
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hS, closed := h_span_ideal, E := E }
  have hcov : ∀ o, ω.Λ o = ∅ → def_approximation_property_valuation_approximation_2 Γ σ o ⊥ := fun o ho =>
    prime_ideal_property_reduction (fun I _ h_homogeneous_in_set => torsion_and_empty_locus.property_via_prime_ideal S h_cond_3 h_t_mem_invariant hσ h_gamma_2 log_height_division_bound ho I h_homogeneous_in_set) ⊥
  let s : Finset (G.pointed_stalk_hom E × AddSubgroup (G.pointed_stalk_hom E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨h_mem_iff_2, h_stabilizer_comap⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (P : ω.pointed_stalk_hom E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨h_mem_iff_2, h_stabilizer_comap, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end valuation_height_bounds_4.derivation_height_main
