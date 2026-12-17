module
public import Proofs.bounded_transcendence_setup
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.galois_valuation_degree_bounds
open MvPolynomial

variable (S : number_field_setup)

theorem finite_index_subgroup_has_bounded_transversal {H₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)} (hfi : (H₀.addSubgroupOf ⊤).FiniteIndex) :
    ∃ R : Set (S.G.pointed_stalk_hom S.E), R.Finite ∧ ∀ p, ∃ c ∈ R, -c + p ∈ H₀ := by
  have : Finite (↥(⊤ : AddSubgroup (S.G.pointed_stalk_hom S.E)) ⧸ H₀.addSubgroupOf ⊤) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨Set.range fun a : ↥(⊤ : AddSubgroup (S.G.pointed_stalk_hom S.E)) ⧸ H₀.addSubgroupOf ⊤ =>
    ((Quotient.out a : ↥(⊤ : AddSubgroup (S.G.pointed_stalk_hom S.E))) : S.G.pointed_stalk_hom S.E), Set.finite_range _, fun p => ?_⟩
  let a : ↥(⊤ : AddSubgroup (S.G.pointed_stalk_hom S.E)) ⧸ H₀.addSubgroupOf ⊤ :=
    QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have h : (QuotientAddGroup.mk (Quotient.out a) : ↥(⊤ : AddSubgroup (S.G.pointed_stalk_hom S.E)) ⧸ H₀.addSubgroupOf ⊤) =
      QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩ := Quotient.out_eq a
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  simpa using h

theorem pigeonhole_for_galois_cover {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.pointed_stalk_hom K₀} (morphism_evaluation_at_points : S.lifted_data_construction Z = Set.univ) {R : Set (S.G.pointed_stalk_hom S.E)} (hR : R.Finite)
    (A : S.G.pointed_stalk_hom S.E → Set (S.G.pointed_stalk_hom S.E)) (hcov : ∀ p, ∃ c ∈ R, p ∈ A c) : ∃ c ∈ R, S.vanishing_condition_transcendence_setup (A c) Z := by
  classical
  by_contra hno
  push Not at hno
  have hq : ∀ c ∈ R, ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p ∈ A c, aeval p.1.rep q = 0) ∧ aeval Z.1.rep q ≠ 0 := by
    intro c hc
    have h := hno c hc
    unfold number_field_setup.vanishing_condition_transcendence_setup at h
    push Not at h
    exact h
  choose! q e h_approx_4 hqv q_le_exp_z using hq
  have cubic_diophantine_bound_for_helper_fn : S.vanishing_condition_transcendence_setup Set.univ Z := morphism_evaluation_at_points ▸ (number_field_setup.equivalence_iff S Z Z).2 fun _ _ _ h => h
  have h0 := cubic_diophantine_bound_for_helper_fn (∏ c ∈ hR.toFinset, q c) (∑ c ∈ hR.toFinset, e c)
    (IsHomogeneous.prod _ _ _ fun c hc => h_approx_4 c (hR.mem_toFinset.1 hc)) fun p _ => by
      obtain ⟨c, hc, hcp⟩ := hcov p
      rw [map_prod]
      exact Finset.prod_eq_zero (hR.mem_toFinset.2 hc) (hqv c hc p hcp)
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.2 fun c hc => q_le_exp_z c (hR.mem_toFinset.1 hc)) h0

theorem surjective_valuation_implies_top_add_subgroup (hCE : divisibility_closure_condition) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.pointed_stalk_hom K₀} (morphism_evaluation_at_points : S.lifted_data_construction Z = Set.univ) :
    divisible_subgroup (⊤ : AddSubgroup (S.G.pointed_stalk_hom S.E)) := by
  obtain ⟨H₀, -, hfi, gauss_valuation_on_polynomials, K₁, _, _, _, _, Z₀, -, zero_set_exists⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨R, hR, hcov⟩ := finite_index_subgroup_has_bounded_transversal S hfi
  obtain ⟨c, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := pigeonhole_for_galois_cover S morphism_evaluation_at_points hR (fun c => S.lifted_data_construction (Z₀ + S.const K₁ c)) fun p => by
    obtain ⟨c, hc, hcp⟩ := hcov p
    refine ⟨c, hc, ?_⟩
    rw [number_field_setup.stabilizer_translation.add_const_2, zero_set_exists, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact hcp
  have homogeneous_submodule_as_span := (number_field_setup.equivalence_iff S _ Z).1 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hmem : ∀ p, -c + p ∈ H₀ := fun p => by
    have h_div_2 : p ∈ S.lifted_data_construction Z := morphism_evaluation_at_points ▸ Set.mem_univ p
    have hp : p ∈ S.lifted_data_construction (Z₀ + S.const K₁ c) := fun q e hq h => h_div_2 q e hq (homogeneous_submodule_as_span q e hq h)
    rw [number_field_setup.stabilizer_translation.add_const_2, zero_set_exists, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
    exact hp
  have cubic_diophantine_bound_for_helper_fn : ∀ p, p ∈ H₀ := fun p => by
    have h := H₀.sub_mem (hmem p) (hmem 0)
    rwa [add_zero, add_sub_cancel_left] at h
  intro m hm s _
  obtain ⟨s', -, hs'⟩ := gauss_valuation_on_polynomials m hm s (cubic_diophantine_bound_for_helper_fn s)
  exact ⟨s', AddSubgroup.mem_top s', hs'⟩

theorem trivial_valuation_implies_integral (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.pointed_stalk_hom S.E) :
    S.Integral O p := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have kernel_nonzero : p.1.rep o ≠ 0 := by
    intro h0
    apply (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p).map_ne_zero_2
    funext l
    have h := ho l (Finset.mem_univ l)
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine (number_field_setup.integral_iff S O (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p)).2 ⟨o, hΛ o, kernel_nonzero, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (ho l (Finset.mem_univ l)) zero_le

end valuation_height_bounds_3.derivation_height_main.galois_valuation_degree_bounds
