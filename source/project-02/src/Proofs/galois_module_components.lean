import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace galois_move_module_component

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem move_preserves_module_component (k : main_prop_structure) [alg_closed_char_zero_with_transcendental_ext Ω F] {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (j : FieldIsomorphism Ω F F)
    {g : F} (hg : j.σ g = g) {β : S.dependent_pair_type} (h : g ∈ M.computable_with_exp_bound β) : g ∈ (M.move j).computable_with_exp_bound β := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : j.σ.symm g = g := by rw [RingEquiv.symm_apply_eq]; exact hg.symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hx' : g ∈ (x.map_3 j).R := (k.def_X.valuation_ring_char Ω F _ g).mpr (h1 (x.map_3 j) hx)
    change g ∈ x.R.comap j.σ.symm.toRingHom at hx'
    rw [ValuationSubring.mem_comap] at hx'
    refine (k.def_X.valuation_ring_char Ω F x g).mp ?_
    have hs' : j.σ.symm.toRingHom g = g := hs
    rwa [hs'] at hx'
  · show M.v β.1 (j.σ g) ≤ 1
    rw [hg]; exact h2
  · show M.v (S.H_dominates_image β).1 (j.σ g) ≤ 1
    rw [hg]; exact h3

end galois_move_module_component

theorem galois_move_module_component : implication_to_covering := by
  intro k witness_equality_extension finite_chart_decomposition frame_chart L Ω F _ _ _ _ _ _ t h X Φ
  obtain ⟨C, -⟩ := k.family L Ω F t h X
  obtain ⟨⟨C', -, -, hfix⟩, -⟩ := witness_equality_extension L Ω F t h C Φ
  obtain ⟨a, ha0, homogeneous_lift_valuation_coefficient_matrix_encoding⟩ := frame_chart L Ω F t h X Φ
  obtain ⟨s, hs⟩ := (k.local_existence_main h).finite C'.N (fun b => b.1 a = 1) ⟨a, ha0, fun b hb => hb⟩
  have hfm : ∀ b : ring_hom_data L t, ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms X b.1 M ∧ tendsto_cubic_bound M Φ :=
    fun b => by
      obtain ⟨S, M, h1, h2, -⟩ := finite_chart_decomposition L Ω F t h X b Φ
      exact ⟨S, M, h1, h2⟩
  choose S₀ M₀ h_continuous_bound using hfm
  have intertwining_structured_decomposition_partition_3 : ∀ (b : ring_hom_data L t) (i : (S₀ b).ι), Nonempty (valuation_subring_data_reduced_basis_valuation L ((S₀ b).K i)) := fun b i =>
    @Infinite.nonempty _ (k.def_X.infinitely_many_valuations_2 L ((S₀ b).K i))
  let R₀ : ∀ b : ring_hom_data L t, Finset (S₀ b).dependent_pair_type := fun b =>
    (S₀ b).count_in_N ∪ Finset.univ.image fun i => (⟨i, (intertwining_structured_decomposition_partition_3 b i).some⟩ : (S₀ b).dependent_pair_type)
  let Z : Finset (F → L) := s.biUnion fun b => (R₀ b).image fun β u => (M₀ b).ev β u
  have key : ∀ b : ring_hom_data L t, ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), good_model b.1 M ∧ tendsto_cubic_bound M Φ ∧
      (b.1 a = 1 → Subsingleton S.ι ∧ ∀ i, valuation_subring_condition_Frame b.1 (M.v i) X.x) ∧
      (Subsingleton S.ι ∨ ∃ R : Set S.dependent_pair_type, (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ S.count_in_N, β ∈ R) ∧
        ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, M.ev β u = ζ u) := by
    intro b
    by_cases hb : b.1 a = 1
    · obtain ⟨S, M, h1, h2, h3, h4⟩ := homogeneous_lift_valuation_coefficient_matrix_encoding b hb
      exact ⟨S, M, h1.pre, h2, fun _ => ⟨h3, fun i => (h4 _).mpr ⟨i, rfl⟩⟩, Or.inl h3⟩
    · obtain ⟨b', h_resolve_left_2, h_c_prime_3⟩ := (hs b).resolve_left hb
      obtain ⟨γ, hγ⟩ := (k.local_existence_main h).conj C'.N b' b fun x hx => (h_c_prime_3 x hx).symm
      let j : FieldIsomorphism Ω F F := ⟨C'.ρ γ, γ.toRingEquiv, fun c => C'.aeval_intertwining γ c⟩
      have hL : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c := fun c => by
        have hm : algebraMap L Ω c ∈ C'.N.1 :=
          C'.N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
        exact γ.commutes ⟨_, hm⟩
      have hpre := k.loc.move L Ω F t h X b' (S₀ b') (M₀ b') (h_continuous_bound b').1.pre F j hL
      have hb1 : b'.1.comap j.τ.toRingHom = b.1 :=
        Valuation.ext fun x => by rw [Valuation.comap_apply]; exact (hγ x).symm
      have h_fix_on_phi : ∀ u ∈ Φ, j.σ u = u := fun u hu => hfix γ u hu
      refine ⟨S₀ b', (M₀ b').move j, hb1 ▸ hpre, fun u hu β => ?_, fun h' => absurd h' hb,
        Or.inr ⟨(R₀ b' : Set (S₀ b').dependent_pair_type), fun i => ?_, fun β hβ => ?_, fun β hβ => ?_⟩⟩
      · rcases (h_continuous_bound b').2 u hu β with h1 | h1
        · exact Or.inl (galois_move_module_component.move_preserves_module_component k _ j (h_fix_on_phi u hu) h1)
        · exact Or.inr (galois_move_module_component.move_preserves_module_component k _ j (by rw [map_inv₀, h_fix_on_phi u hu]) h1)
      · exact ⟨⟨i, (intertwining_structured_decomposition_partition_3 b' i).some⟩, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hβ)
      · refine ⟨fun u => (M₀ b').ev β u, Finset.mem_biUnion.mpr
          ⟨b', h_resolve_left_2, Finset.mem_image.mpr ⟨β, Finset.mem_coe.mp hβ, rfl⟩⟩, fun u hu => ?_⟩
        show β.2.val ((M₀ b').red β.1 (j.σ u)) = _
        rw [h_fix_on_phi u hu]
        rfl
  choose S M hM using key
  exact ⟨⟨S, M⟩, fun b => (hM b).1, fun b => (hM b).2.1, ⟨a, ha0, fun b hb => (hM b).2.2.1 hb⟩,
    ⟨Z, fun b => (hM b).2.2.2⟩⟩

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
