import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem nonempty_valuation_ring {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hC : conjecture_bundle_reduced_basis_valuation) (hA : combined_axioms_bundle)
    (ht : transcendental_extension_setup L t) : Nonempty (ring_hom_data L t) := by
  obtain ⟨_, π, hπ, -⟩ := (hA.mean L Ω t ht).nonempty_extension_existence_valuation_ideal_multiplicative_properties finite_intermediate_fields.app_bot
  obtain ⟨P⟩ := (hC.infinitely_many_valuations_2 L (finite_intermediate_fields.app_bot (L := L) (t := t)).1).nonempty
  exact ⟨(hπ P).choose⟩

theorem inverse_bounded {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hA : combined_axioms_bundle) (ht : transcendental_extension_setup L t)
    (T : Finset Ω) : ∃ θ : ring_hom_data L t → ℝ≥0, (∀ b, 1 ≤ θ b) ∧ finite_dg_structure (fun b => neg_log (θ b)) ∧ ∀ b, ∀ a ∈ T, b.1 a ≤ θ b := by
  have hM := hA.mean L Ω t ht
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => le_rfl, by simp only [valuation_one_eq_zero_reduced_basis_valuation]; exact zero_satisfies_reduced_basis_valuation, by simp⟩
  | insert a T _ ih =>
    obtain ⟨θ, h1, h2, h3⟩ := ih
    by_cases ha : a = 0
    · exact ⟨θ, h1, h2, by simpa [ha] using h3⟩
    refine ⟨fun b => max (θ b) (b.1 a), fun b => le_max_of_le_left (h1 b), ?_, fun b c hc => ?_⟩
    · convert hM.map₂ min _ _ (by simp) h2 (hM.product a ha).1 using 2 with b
      have p1 : 0 < θ b := one_pos.trans_le (h1 b)
      have p2 : 0 < b.1 a := zero_lt_iff.mpr (by simpa using ha)
      beta_reduce
      rcases le_total (θ b) (b.1 a) with h | h
      · rw [max_eq_right h, min_eq_right (valuation_antitone_reduced_basis_valuation_2 p1 h)]
      · rw [max_eq_left h, min_eq_left (valuation_antitone_reduced_basis_valuation_2 p2 h)]
    · rcases Finset.mem_insert.mp hc with rfl | hc
      · exact le_max_right _ _
      · exact le_max_of_le_left (h3 b c hc)

theorem conjecture_11_holds : base_implies_local_height_decrement := by
  intro ⟨hC, hA⟩ h_witness_91 h_eval_eq_15 h_extra_35 h_gen_result L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S₀ S a Z hW h_k_g_snd
  have := hx.closed
  have hD := h_gen_result L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨hS, hmul, -⟩ := h_extra_35 Ω F
  obtain ⟨n0, n1, homogeneous_submodule_as_span, hpos, hw⟩ := hW
  obtain ⟨ring_hom_2, u1, -, witt_vector_generator_root_height_bounds_3_2, -⟩ := h_eval_eq_15 Ω F (monomial_weight Ω S₀) Z
  have u4 := witt_vector_generator_root_height_bounds_3_2 (by rw [h_k_g_snd.card hC]; exact hw)
  have hex : ∀ P : Z, ∃ c : F → Ω, ring_hom_2 (∑ s ∈ S₀, c s • s) = Pi.single P 1 := fun P => by
    obtain ⟨e, he, h⟩ : Pi.single P 1 ∈ (bounded_element_submodule Ω (monomial_weight Ω S₀)).map ring_hom_2 := by rw [u4]; trivial
    rw [← homogeneous_submodule_as_span] at he
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp he
    exact ⟨c, h⟩
  choose c hc using hex
  obtain ⟨θ, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := inverse_bounded hA ht (Finset.univ.biUnion fun P : Z => S₀.image (c P))
  refine ⟨-(Z.card * step_mean fun b => neg_log (θ b)), fun R N N' nR hP s1 s2 ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e1 := (hL.add _ _ _ hP.1 (integral_closure_is_integral_element n1) s1).1
  have e2 := (hL.add _ _ _ (integral_closure_is_integral_element n0) (integral_closure_is_integral_element nR) s2).1
  rw [(hL.cl S n1).1] at e1
  rw [(hL.cl S₀ n0).1, (hL.cl R nR).1] at e2
  have integral_congr_2 := (hP.1.add (integral_closure_is_integral_element n1)).congr s1
  have hP' : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B N' := ⟨integral_congr_2, hP.2.trans (by
    rw [hL.deg _ integral_congr_2, hL.deg _ hP.1, e1, divisor_data.add_is_additive]; exact_mod_cast by omega)⟩
  have := hC.h_finite_dim_7 Ω F (E N)
  have nat_equiv_unit_finsupp : U = bounded_element_submodule Ω (E N) :=
    Submodule.eq_of_le_of_finrank_eq ((hD _ hP).2 ν U hI).1 (by exact_mod_cast hr.trans (hD _ hP).1.symm)
  have h_extended_model := ((hD _ hP').2 ν' U' hI').1
  obtain ⟨ev, period_matrix_col0, between_points_inequality, -, -⟩ := h_eval_eq_15 Ω F (E N') Z
  have norm_at_infty : ∀ P : Z, has_nat_size (l (norm_of_finset K R) P) := fun P => hL.size _ (integral_closure_is_integral_element nR) P
  have key : ∀ (b : ring_hom_data L t) (z : Z → Ω), ∃ φ ∈ U', ev φ = z ∧ ν' b φ ≤ θ b * const_map_witt_vector_valuation_filtration_2 (fun P : Z => l (norm_of_finset K R) P) b z := by
    intro b z
    have hr : ∀ P : Z, ∃ r ∈ R, b.1 (P.1.val (r * P.1.frame_K_of_other_place ^ monomial_weight Ω R P)) = l (norm_of_finset K R) P b := fun P => by
      obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset R) ⟨⟨_, nR.choose_spec.1⟩, Finset.mem_univ _⟩
        fun i => b.1 (P.1.val (i / P.1.frame_K_of_other_place ^ low (fun s : R => (s : F)) P.1))
      exact ⟨r, r.2, by rw [(hL.cl R nR).2, center_subring, h, ((hS R nR).2.2 P).1, zpow_neg, div_eq_mul_inv]⟩
    choose r r1 r2 using hr
    have real_inequality_convexity : ∀ P : Z, P.1.val (r P * P.1.frame_K_of_other_place ^ monomial_weight Ω R P) ≠ 0 := fun P h => by
      have := (norm_at_infty P).to_nat_primrec b
      rw [← r2, h, map_zero] at this
      exact lt_irrefl _ this
    have energy_vector := hI'.1.1 b
    have m : ∀ P : Z, (∑ s ∈ S₀, c P s • s) * r P ∈ U' ∧ ν' b ((∑ s ∈ S₀, c P s • s) * r P) ≤ θ b := fun P => by
      have q : ∀ s ∈ S₀, c P s • s * r P ∈ U' ∧ ν' b (c P s • s * r P) ≤ θ b := fun s hs => by
        obtain ⟨q_bracket_bound, pm_identity⟩ := hH _ (Finset.mem_coe.mpr (Finset.mul_mem_mul hs (r1 P)))
        rw [smul_mul_assoc, nu_is_homogeneous energy_vector _ q_bracket_bound]
        exact ⟨U'.smul_mem _ q_bracket_bound, (mul_le_of_le_one_right' (pm_identity b)).trans (bound_on_bind_one_pow_lie_lattice_entry_bounds b _ (Finset.mem_biUnion.mpr
          ⟨P, Finset.mem_univ _, Finset.mem_image_of_mem _ hs⟩))⟩
      rw [Finset.sum_mul]
      exact ⟨sum_mem fun s hs => (q s hs).1, norm_sum_le_bound energy_vector _ q⟩
    refine ⟨∑ P : Z, (z P / P.1.val (r P * P.1.frame_K_of_other_place ^ monomial_weight Ω R P)) • ((∑ s ∈ S₀, c P s • s) * r P),
      sum_mem fun P _ => U'.smul_mem _ (m P).1, ?_, norm_sum_le_bound energy_vector _ fun P _ => ⟨U'.smul_mem _ (m P).1, ?_⟩⟩
    · ext Q
      have q : ∀ P : Z, ev ((∑ s ∈ S₀, c P s • s) * r P) Q =
          (Pi.single P 1 : Z → Ω) Q * Q.1.val (r P * Q.1.frame_K_of_other_place ^ monomial_weight Ω R Q) := fun P => by
        have m0 : ∑ s ∈ S₀, c P s • s ∈ bounded_element_submodule Ω (monomial_weight Ω S₀) := sum_mem fun s hs => Submodule.smul_mem _ _ ((hS S₀ n0).1 s hs)
        rw [period_matrix_col0 _ (h_extended_model (m P).1), e2, valuation_mul_divisor_sum hC m0 ((hS R nR).1 _ (r1 P)), ← u1 _ m0, hc]
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single Q]
      · rw [map_smul, Pi.smul_apply, q, Pi.single_eq_same, one_mul, smul_eq_mul, div_mul_cancel₀ _ (real_inequality_convexity Q)]
      · intro P _ h
        rw [map_smul, Pi.smul_apply, q, Pi.single_eq_of_ne' h, zero_mul, smul_zero]
      · simp
    · rw [nu_is_homogeneous energy_vector _ (m P).1, map_div₀, r2, mul_comm]
      exact mul_le_mul' (m P).2 (Finset.le_sup (f := fun P : Z => b.1 (z P) / l (norm_of_finset K R) P b) (Finset.mem_univ P))
  obtain ⟨b₀⟩ := nonempty_valuation_ring hC hA ht
  have surjective_cover : U'.map ev = ⊤ := eq_top_iff.mpr fun z _ => let ⟨φ, h, e, _⟩ := key b₀ z; ⟨φ, h, e⟩
  have eval2_hom_from_base : bounded_element_submodule Ω (E N') ⊓ LinearMap.ker ev = U.map (LinearMap.mulLeft Ω a) := by
    have : E N' - ∑ P ∈ Z, Finsupp.single P 1 = E N - property_closed_under_division Ω a := by rw [e1, ← h_k_g_snd.2.2]; abel
    rw [between_points_inequality, this, nat_equiv_unit_finsupp]
    ext φ
    refine ⟨fun h => ⟨a⁻¹ * φ, (hmul a _ h_k_g_snd.1 _).mp ?_, mul_inv_cancel_left₀ h_k_g_snd.1 φ⟩, ?_⟩
    · rwa [mul_inv_cancel_left₀ h_k_g_snd.1]
    · rintro ⟨ψ, h, rfl⟩
      exact (hmul a _ h_k_g_snd.1 _).mpr h
  have h_commutation_product_eq : U' = bounded_element_submodule Ω (E N') := le_antisymm h_extended_model fun ψ hψ => by
    obtain ⟨φ, h, e, -⟩ := key b₀ (ev ψ)
    have : ψ - φ ∈ bounded_element_submodule Ω (E N') ⊓ LinearMap.ker ev := ⟨sub_mem hψ (h_extended_model h), by simp [e]⟩
    rw [eval2_hom_from_base] at this
    obtain ⟨χ, h1, h2⟩ := this
    have := add_mem (hm χ h1).1 h
    rwa [show a * χ = ψ - φ from h2, sub_add_cancel] at this
  refine ⟨by rw [h_commutation_product_eq]; exact (hD _ hP').1, ?_⟩
  rw [← h_commutation_product_eq] at eval2_hom_from_base
  obtain ⟨q_bracket_bound, pm_identity⟩ := (hA.degree L Ω t ht F (Z → Ω) F).derivation_quotient_well_defined_derivation_quotient_extension ν' ev U' hI'.1
  obtain ⟨g1, g2⟩ := h_witness_91 L Ω t ht Z _ norm_at_infty
  rw [surjective_cover] at q_bracket_bound pm_identity
  have ceiling_quotient_formula := (hA.degree L Ω t ht (Z → Ω) (Z → Ω) F).map_le _ (fun b => derivation_quotient_rule_derivation_quotient_extension (ν' b) ev U') LinearMap.id ⊤ θ g1
    (by rw [Submodule.map_id]; exact q_bracket_bound) (fun b => one_pos.trans_le (t1 b)) t2 fun b z _ => by
      obtain ⟨φ, h, rfl, e⟩ := key b z
      exact (seminorm_map_le_original ev h).trans e
  rw [LinearMap.ker_id, inf_bot_eq, norm_bot_eq_zero hA ht, Submodule.map_id, pm_identity, g2, eval2_hom_from_base, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.sum_coe_sort Z fun P => step_mean fun b => neg_log (l (norm_of_finset K R) P b)] at ceiling_quotient_formula
  have degree_formula_local_embedding_approximation := bounded_norm_injective_inequality hA ht (ν' := ν') (LinearMap.mulLeft Ω a) hI.1 (bounded_submodule_sub hA ht hI'.1 (eval2_hom_from_base ▸ inf_le_left))
    (fun b v frame_derivative_formula => (hm v frame_derivative_formula).2 b) fun v _ h => (mul_eq_zero.mp h).resolve_left h_k_g_snd.1
  linarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
