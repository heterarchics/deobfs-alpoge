import Proofs.algebraic_independence_adjoin
import Proofs.group_action_lie_algebra

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial group_action_lie_algebra
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exists_approximation_with_small_disagreement {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.filter_structure_irreducible_component_dimension_3 X (F.theta_specialization θ)) {V : Set A}
    (hV : F.ring_like_structure_on_relation X (F.theta_specialization θ) V) : ∃ δ D K, graded_finite_generation D K ∧ definable_set_via_polynomials X θ K δ V := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨_, ⟨s, hs, rfl⟩, exists_orthogonal_nilpotent_element⟩ := hN.wf {Y | ∃ s : Finset (A → ℂ), ↑s ⊆ T ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  choose k P h1 _ h3 using fun f : s => hT (hs f.2)
  obtain ⟨r, e, b, hb, H⟩ := modular_form_submodule.bounded_adjoin_degree_over_subfield (Finset.univ.biUnion fun f => (P f).coeffs)
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨Finset.univ.sup k, _, _, ⟨r, b, _, hb, a1, a2, rfl⟩, Set.range P, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨k f, Finset.le_sup (Finset.mem_univ f), h1 f⟩, fun m => ?_⟩
    by_cases h0 : (P f).coeff m = 0
    · rw [h0]
      exact IntermediateField.zero_mem _
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, coeff_mem_coeffs m h0⟩)
  · ext τ
    refine and_congr_right fun hτ => ⟨?_, fun h f hf => ?_⟩
    · rintro h _ ⟨f, rfl⟩
      exact (congrFun (h3 f) τ).symm.trans (h f (hs f.2))
    · exact (exists_orthogonal_nilpotent_element ⟨insert f s, by simpa [Set.insert_subset_iff, hf] using hs, rfl⟩
        (fun x hx => ⟨hx.1, fun f' hf' => hx.2 f' (Finset.mem_insert_of_mem hf')⟩)
        ⟨hτ, fun f' hf' => (congrFun (h3 ⟨f', hf'⟩) τ).trans (h _ ⟨_, rfl⟩)⟩).2 f (Finset.mem_insert_self f s)

theorem main_bound (f : symplectic_structure) {M N : ℕ} {𝒯} {c C ω : ℝ} (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Over Γ M)
    (h_main_bound_2 : ∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)) (hS : lie_lattice_approximation_property g c C) {S : Set (triplet_structure g)} (h : def_is_adelic_cover M S N)
    (hω : C * N ^ 2 ≤ ω) : lattice_invariant_set Γ ω (jet_universe_contains_special_set Γ S) := by
  obtain ⟨𝔥, τ, hA, hD, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := h_main_bound_2 τ hA.1
  obtain ⟨hcj, -, h_prod_bound⟩ := f.equivariance_axiom g _ ((f.gram_det_bounds g).2.1 γ).1
  obtain ⟨witness_lie, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_prod_bound 𝔥 witness_lie h'
  obtain ⟨-, -, hadm, hws, -⟩ := hτ τ hA.1
  rw [← funext ((f.gram_det_bounds g).1 γ.1)] at hadm hws
  obtain ⟨h_dom, hdom, -⟩ := (f.lie_decomp_2 g _).2.1 witness_lie (hadm hA)
  have hD' := hden γ rfl N hD
  obtain ⟨v, hb, boolean_component_weight⟩ := hS witness_lie _ N hγ h_dom hD'
  have hs : ∀ (q : fin_g_coproduct g × fin_g_coproduct g) i j, primrec_fst_of_tuple v (single q.1 q.2 1) i j = v (i, j) q := fun q i j => by
    rw [primrec_fst_of_tuple, Matrix.of_apply, Finset.sum_eq_single q (fun q' _ h => by
      rw [single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm), mul_zero]) (by simp)]
    simp
  refine ⟨γ⁻¹, witness_lie, ?_, fun A hA' => ?_⟩
  · rw [orbit_closure_under_level f.gram_det_bounds hl hΓ fun _ h => h.1, hdom, ← hws, ← ((f.lie_decomp_2 g τ).2.1 𝔥 hA).2.1, Set.image_image,
      Set.image_congr fun x hx => action_inverse_cancels_orbit_closure_filter f.gram_det_bounds γ hx.1, Set.image_id']
  · have h1 := ((f.gram_matrix_det g witness_lie _ h_dom).2.2.2.2.2 N v ⟨hD'.1, boolean_component_weight⟩).2.1 (toR A) (Submodule.subset_span ⟨A, hA', rfl⟩)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hD'.1.ne'
    have e : A = ∑ q : fin_g_coproduct g × fin_g_coproduct g, (A q.1 q.2 / N) • omega_is_good (primrec_fst_of_tuple v (single q.1 q.2 1)) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [primrec_fst_of_tuple, toR, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 : ∑ q : fin_g_coproduct g × fin_g_coproduct g, (v (i, j) q : ℚ) * A q.1 q.2 = N * A i j := by exact_mod_cast h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, omega_is_good, Matrix.map_apply, hs, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
        mul_comm (A _ _), h3]
      rw [mul_div_cancel_left₀ _ hN]
    rw [e]
    refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(boolean_component_weight _).1, _, rfl, fun i j => ?_⟩)
    rw [hs]
    exact (hb _ _).trans hω

end approximation_growth_bounds
