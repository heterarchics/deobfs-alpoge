module
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
open MvPolynomial Pointwise

theorem difference_in_stability_subgroup (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) {matrix_transform_vanishing valuation_dominance_algebraic_independence : S.G.pointed_stalk_hom Ω} {ξ η : Fin (S.r + 1) → Ω} (h_meromorphic_entries : matrix_transform_vanishing.compatibility_condition_extension_data_boundedness ξ)
    (hQW : valuation_dominance_algebraic_independence.compatibility_condition_extension_data_boundedness η) (h_in_or_inv : ∀ l, ξ l ∈ A) (h_trace_eq : ∀ l, η l ∈ A) {H : AddSubgroup (S.G.pointed_stalk_hom S.E)}
    (hH : S.frobenius_twisted_vector (matrix_transform_vanishing - valuation_dominance_algebraic_independence) = H) (hstab : H ≤ S.stabilizer_subgroup_transcendence_setup matrix_transform_vanishing) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : aeval_scaling_coefficients σ) (h_is_pull_family_3 : matrix_transform_vanishing.is_pull_family σ) {P Q : S.G.pointed_stalk_hom S.E}
    (hP : P.compatibility_condition_extension_data_boundedness fun l => φ ⟨ξ l, h_in_or_inv l⟩) (hQ : Q.compatibility_condition_extension_data_boundedness fun l => φ ⟨η l, h_trace_eq l⟩) :
    P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).is_pull_family σ := by
  classical
  have h_mv_poly_bound : ∀ (t : Fin (S.r + 1) → A) (q : MvPolynomial (Fin (S.r + 1)) S.E),
      aeval (fun l => (t l : Ω)) q = 0 → aeval (fun l => φ (t l)) q = 0 := by
    intro t q hq
    have h2 : A.val (aeval t q) = aeval (fun l => (t l : Ω)) q :=
      DFunLike.congr_fun (MvPolynomial.comp_aeval t A.val) q
    have h1 : aeval t q = 0 := Subtype.val_injective (by
      change A.val (aeval t q) = A.val 0
      rw [h2, hq, map_zero])
    have h3 : φ (aeval t q) = aeval (fun l => φ (t l)) q := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ) q
    rw [← h3, h1, map_zero]
  have hspec : ∀ {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] (X : S.G.pointed_stalk_hom K) (p : S.G.pointed_stalk_hom S.E)
      (t : Fin (S.r + 1) → K) (s : Fin (S.r + 1) → S.E), X.compatibility_condition_extension_data_boundedness t → p.compatibility_condition_extension_data_boundedness s →
      (∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval t q = 0 → aeval s q = 0) → X.structure_equivalence_under_substitution S.E p := by
    intro K _ _ _ X p t s hX hp h q e hq h0
    have h_choose_q : aeval_scaling_coefficients (fun _ : Unit => q) := fun _ => ⟨e, hq⟩
    have h1 := (hX.membership_iff_range_subset h_choose_q).1 (fun _ => h0) ()
    exact (hp.membership_iff_range_subset h_choose_q).2 (fun _ => h q h1) ()
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := S.nonvanishing_extension_lemma A.val Subtype.val_injective φ
  have hPJ : (matrix_transform_vanishing, P) ∈ J := (left_kernel_of_one_minus_eps _ _).2 ⟨fun l => ⟨ξ l, h_in_or_inv l⟩, h_meromorphic_entries, hP⟩
  have qj_le_mu : (valuation_dominance_algebraic_independence, Q) ∈ J := (left_kernel_of_one_minus_eps _ _).2 ⟨fun l => ⟨η l, h_trace_eq l⟩, hQW, hQ⟩
  obtain ⟨t, h_delta_le_t, kernel_membership⟩ := (left_kernel_of_one_minus_eps _ _).1 (J.sub_mem hPJ qj_le_mu)
  have hPQ : P - Q ∈ H := by
    have h : P - Q ∈ S.frobenius_twisted_vector (matrix_transform_vanishing - valuation_dominance_algebraic_independence) := hspec _ _ _ _ h_delta_le_t kernel_membership fun q hq => h_mv_poly_bound t q hq
    rwa [hH] at h
  refine ⟨hPQ, fun b hb => ?_⟩
  have h_frobenius_vanishing : P ∈ S.frobenius_twisted_vector matrix_transform_vanishing :=
    hspec _ _ _ _ h_meromorphic_entries hP fun q hq => h_mv_poly_bound (fun l => ⟨ξ l, h_in_or_inv l⟩) q hq
  have hc : b - (P - Q) ∈ H := H.sub_mem hb hPQ
  have hbs : (b - (P - Q)) +ᵥ S.frobenius_twisted_vector matrix_transform_vanishing = S.frobenius_twisted_vector matrix_transform_vanishing := AddAction.mem_stabilizer_iff.1 (hstab hc)
  have hQb : Q + b ∈ S.frobenius_twisted_vector matrix_transform_vanishing := by
    have h : b - (P - Q) + P = Q + b := by abel
    rw [← hbs, ← h]
    exact Set.vadd_mem_vadd_set h_frobenius_vanishing
  intro i
  obtain ⟨e, he⟩ := hσ i
  have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_is_pull_family_3 i)
  rwa [aeval_map_algebraMap] at h

end valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
