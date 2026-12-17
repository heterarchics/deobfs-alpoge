import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace extended_polynomial_valuation_conditions
open AlgebraicGeometry CategoryTheory geometric_setup_field_extension_valuation TopologicalSpace

lemma topology_is_noetherian_space (Φ : geometric_setup_field_extension_valuation) : NoetherianSpace Φ.T := by
  have : IsLocallyNoetherian Φ.T := LocallyOfFiniteType.isLocallyNoetherian Φ.b
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : IsNoetherian Φ.T := {}
  infer_instance

lemma geometric_setup_space_is_compact (Φ : geometric_setup_field_extension_valuation) : CompactSpace Φ.X := by
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  exact QuasiCompact.compactSpace_of_compactSpace Φ.π

lemma radical_membership_from_basic_open_cover {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (x : Γ(X, U))
    (s : Set Γ(X, U)) (h : ∀ z ∈ X.basicOpen x, ∃ b ∈ s, z ∈ X.basicOpen b) :
    x ∈ (Ideal.span s).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hp, hpp⟩
  by_contra hx
  let q : Spec Γ(X, U) := (⟨p, hpp⟩ : PrimeSpectrum Γ(X, U))
  have hq : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen x := by
    rw [hU.fromSpec_preimage_basicOpen]; exact hx
  obtain ⟨b, hb, hz⟩ := h _ hq
  have hq' : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen b := hz
  rw [hU.fromSpec_preimage_basicOpen] at hq'
  exact hq' (hp (Ideal.subset_span hb))

lemma exists_preimage_with_same_U (hS : delta_image_ideal_properties) (hC : open_set_characterization) (Φ : geometric_setup_field_extension_valuation) (χ : Φ.reduction_problem_data) :
    ∃ P : Φ.finite_derivation_data, P.U = χ.U := by
  have : NoetherianSpace Φ.T := topology_is_noetherian_space Φ
  have hft : Algebra.FiniteType χ.A χ.B := by
    obtain ⟨n, P, -⟩ := χ.derivation_is_jacobian_2
    exact P.toGenerators.finiteType
  obtain ⟨n, u, hu, left_kernel_of_one_minus_eps⟩ := hS _ _ χ.δ hft χ.nodal
  have hmem : ∀ b ∈ Ideal.span (Set.range χ.δ),
      ∃ c : Fin n → χ.B, ∑ l, c l * χ.δ (u l) = b := by
    intro b hb
    rw [← left_kernel_of_one_minus_eps] at hb
    exact Ideal.mem_span_range_iff_exists_fun.mp hb
  choose γ hγ using fun l => hmem _ (hu l)
  let S : Set Φ.T := {τ | Φ.fiber_slope_condition τ}
  have hSo : IsOpen S := (hC Φ).2.1
  let G : Set χ.A := {a | (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) ⊆ S ∧
    algebraMap χ.A χ.B a ∈ Ideal.span (Set.range χ.δ)}
  have hcov : S ∩ χ.V ⊆ ⋃ a ∈ G, (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) := by
    rintro τ ⟨h_tau_in_s, h_bound_90⟩
    obtain ⟨f, hf, hτ⟩ :=
      χ.is_affine_open_3.exists_basicOpen_le (V := χ.V ⊓ ⟨S, hSo⟩) ⟨τ, h_bound_90, h_tau_in_s⟩ h_bound_90
    have bilinear_form_action_on_f_i : (Φ.T.basicOpen f : Set Φ.T) ⊆ S := fun t ht => (hf ht).2
    have delta_bound_hypothesis : algebraMap χ.A χ.B f ∈ (Ideal.span (Set.range χ.δ)).radical := by
      apply radical_membership_from_basic_open_cover χ.affine
      intro z hz
      change z ∈ Φ.X.basicOpen (Φ.π.appLE χ.V χ.U χ.le f) at hz
      rw [Scheme.basicOpen_appLE] at hz
      obtain ⟨h_mem_u, hzf⟩ := hz
      have aeval_homogeneous_scaling_span_integrality_transcendence : Φ.slope_condition z := bilinear_form_action_on_f_i hzf z rfl
      obtain ⟨b, hb⟩ := ((hC Φ).2.2 χ z h_mem_u).mp aeval_homogeneous_scaling_span_integrality_transcendence
      exact ⟨_, ⟨b, rfl⟩, hb⟩
    obtain ⟨k, hk⟩ := delta_bound_hypothesis
    refine Set.mem_biUnion (x := f ^ (k + 1)) ⟨?_, ?_⟩ ?_
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact bilinear_form_action_on_f_i
    · convert Ideal.mul_mem_right (algebraMap χ.A χ.B f) _ hk using 1
      exact (map_pow (algebraMap χ.A χ.B) f (k + 1)).trans (pow_succ _ _)
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact hτ
  obtain ⟨g, h_g_dominates, hgf, alg_elem_in_bot_over_alg_closed⟩ := (NoetherianSpace.isCompact (S ∩ χ.V)).elim_finite_subcover_image
    (fun a _ => (Φ.T.basicOpen (U := χ.V) a).isOpen) hcov
  have tau_maps_into_o : ∀ a : χ.A, ∃ c : Fin n → χ.B,
      a ∈ G → ∑ l, c l * χ.δ (u l) = algebraMap χ.A χ.B a := by
    intro a
    by_cases ha : a ∈ G
    · obtain ⟨c, hc⟩ := hmem _ ha.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose h hh using tau_maps_into_o
  refine ⟨{
    toreduction_problem_data := χ
    n := n
    u := u
    γ := γ
    g := g
    h := h
    finite := hgf
    eq := fun l => (hγ l).symm
    eq' := fun a ha => (hh a (h_g_dominates ha)).symm
    smooth := ?_ }, rfl⟩
  intro τ hτ
  constructor
  · intro hs
    obtain ⟨a, ha, comm_cond⟩ := Set.mem_iUnion₂.mp (alg_elem_in_bot_over_alg_closed ⟨hs, hτ⟩)
    exact ⟨a, ha, comm_cond⟩
  · rintro ⟨a, ha, comm_cond⟩
    exact (h_g_dominates ha).1 comm_cond

end extended_polynomial_valuation_conditions

theorem main_theorem_holds_5 : three_hypotheses_to_transcendence_basis_data := by
  intro _ hS hC Φ
  have := extended_polynomial_valuation_conditions.geometric_setup_space_is_compact Φ
  have hP : ∀ y : Φ.X, ∃ P : Φ.finite_derivation_data, y ∈ P.U := by
    intro y
    obtain ⟨χ, hy⟩ := Φ.elim_2 y
    obtain ⟨P, hP⟩ := extended_polynomial_valuation_conditions.exists_preimage_with_same_U hS hC Φ χ
    exact ⟨P, hP ▸ hy⟩
  choose P hP using hP
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((P y).U : Set Φ.X))
    (fun y => (P y).U.isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hP y⟩)
  refine ⟨t.card, fun j => P (t.equivFin.symm j), eq_top_iff.mpr fun z _ => ?_⟩
  obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using hz⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
