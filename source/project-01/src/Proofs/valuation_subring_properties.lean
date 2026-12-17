import Proofs.spanning_set_filtration
import Proofs.ring_hom_equivalence
import Proofs.valuation_inequality_char_zero
set_option autoImplicit false

namespace derivation_approximation_framework.dvr_transcendence_basis_embedding.matrix_reduction_relation
open IntermediateField Set transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J reduction_valuation_roth Submodule Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent p_basis_structure approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus to_matrix)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem m_theorem {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  { charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective with
    fg := h
    reg := fun _ p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
noncomputable def residue_ring_hom_residue_ring_homomorphism {K : Type} [Field K] (V : ValuationSubring K) : V →+* lattice_structure V := IsLocalRing.residue V
theorem valuation_map_eq_val {K : Type} [Field K] {V : ValuationSubring K} {a : K} (h : a ∈ V) : reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism V) a (real_span_lie V a) := ⟨h, (dif_pos h : real_span_lie V a = residue_ring_hom_residue_ring_homomorphism V ⟨a, h⟩).symm⟩
theorem valuation_map_unique {K : Type} [Field K] {V : ValuationSubring K} {a : K} {b : lattice_structure V} (h : reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism V) a b) : real_span_lie V a = b := (valuation_map_eq_val h.1).2.symm.trans h.2

theorem span_extension_criterion_span_transcendence_basis_valuation {W : unit_congruence_pair dual_algebraic_closure_Q} (red : GoodValuationFamily W) {S σ : Type} [Field S] [Algebra dual_algebraic_closure_Q S] [good_ring dual_algebraic_closure_Q S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation dual_algebraic_closure_Q S S}
    (f : tangent_space_structure w Δ) {A : S} {r : ℕ} {G H N : Submodule dual_algebraic_closure_Q S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (gt_implies_trivial_gt : transcendence_bounded_freeness.char_zero_reduction_valuation.good_basis_data W w 1 G {r + 1} (fun _ => H) U)
    (a : A * ∏ j, h j ∈ G) (b : A ^ (r + 1) * (∏ j, h j) ^ r * wronskian_2x2 Δ h ∈ H) : A * wronskian_2x2 Δ h ∈ N := by
  by_cases z : wronskian_2x2 Δ h = 0
  · rw [z, mul_zero]
    exact zero_mem N
  have : good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q := m_theorem (fg_top_iff.2 inferInstance)
  have : approximation_transfer_3.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
  obtain ⟨nat_index_eq, -, pair_two_eq_add, pair_three_eq_mul⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W red dual_algebraic_closure_Q S
  have e1 : ∀ᶠ p in approximation_transfer_3, p.Prime ∧ r + 1 ≤ p := Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left (eventually_ge_atTop _))
  obtain ⟨p, ⟨⟨pp, l⟩, ⟨o⟩, _, _⟩, ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩, ⟨ev_negation_identity, existence_of_z_v_t_pi⟩, m1, rho_inv_mul_eq_one, implication_chain_14⟩ := ((e1.and nat_index_eq).and (((pair_two_eq_add {A * wronskian_2x2 Δ h} (finite_singleton _)).and
    (pair_three_eq_mul _ N (fg_span_singleton (A * wronskian_2x2 Δ h)) fN).1).and ((((transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (to_finsupp_monomial_lemmas f).1, (to_finsupp_monomial_lemmas f).2⟩).and gt_implies_trivial_gt).and
      ((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (wronskian_2x2 Δ h)⁻¹)))))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨D, fr, d⟩ := ev_negation_identity
  obtain ⟨C, c⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main _ _ _ σ _ D pp fr
  have J : reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism _) (wronskian_2x2 Δ h) (to_matrix D (real_span_lie (W S (j + (r + 1))) ∘ h)) := reduction_structure_residue_map_module_structure.det fun a b => (valuation_map_eq_val (d a _ (rho_inv_mul_eq_one b)).1).imp fun _ q => q.trans (d a _ (rho_inv_mul_eq_one b)).2.symm
  have T : reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism _) (∏ i, h i) (∏ i, (real_span_lie (W S (j + (r + 1))) ∘ h) i) := reduction_structure_residue_map_module_structure.prod_2 fun i => valuation_map_eq_val (rho_inv_mul_eq_one i)
  have galois_sum_bound := J.mul (valuation_map_eq_val implication_chain_14)
  rw [mul_inv_cancel₀ z] at galois_sum_bound
  obtain ⟨C', c', e⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.non_degeneracy_transfer_matrix_transcendence _ _ _ σ _ D pp fr C _ c (left_ne_zero_of_mul_eq_one (galois_sum_bound.2.symm.trans (map_one _)))
  have monotone_in_exponent_height_place_bounds_3 : ∀ (X : Submodule dual_algebraic_closure_Q S) a b, a ∈ X → reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism _) a b → b ∈ d_minus (W dual_algebraic_closure_Q (j + (r + 1))) (W S (j + (r + 1))) X := fun X a b m q =>
    subset_span ⟨a, m, valuation_map_unique q⟩
  have x := existence_of_z_v_t_pi C c j _ (Finset.mem_singleton_self _) (by rw [one_mul]) _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (monotone_in_exponent_height_place_bounds_3 _ _ _ a ((valuation_map_eq_val m1).mul T)) j)
    (monotone_in_exponent_height_place_bounds_3 _ _ _ b ((((valuation_map_eq_val m1).pow (r + 1)).mul (T.pow r)).mul J)))
  have y : C' ((∏ i, (real_span_lie (W S (j + (r + 1))) ∘ h) i) ^ (j + r)) = 1 := (congrArg C' (Finset.prod_pow _ _ _).symm).trans
    ((c'.mon fun _ => ⟨j + r, (j + r).lt_succ_self⟩).trans (ite_eq_left fun _ => rfl))
  rw [show ∀ a T J : lattice_structure (W S (j + (r + 1))), (a * T) ^ j * (a ^ (r + 1) * T ^ r * J) = a ^ (j + (r + 1)) * T ^ (j + r) * J from fun _ _ _ => by ring,
    e, c'.lin, y, mul_one, ← valuation_map_unique ((valuation_map_eq_val m1).mul J)] at x
  exact existence_of_t_and_pi.2.2 (field_extension_valuation_closure.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem local_hom_preserves_valuation (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (lim : pair_containment_implies) (res : all_embeddings_extend) {L S σ : Type} [Field L] [Field S] [Algebra dual_algebraic_closure_Q L] [Algebra dual_algebraic_closure_Q S] [Fintype σ] [DecidableEq σ]
    {O : ValuationSubring L} {φ : O →+* S} (coeff_map_sum : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : dual_algebraic_closure_Q, reduction_structure_residue_map_module_structure φ (algebraMap dual_algebraic_closure_Q L c) (algebraMap dual_algebraic_closure_Q S c))
    (i : σ) : valuation_approximation_condition_wronskian_bound_scaling_valuation dual_algebraic_closure_Q φ i := by
  intro u E w Δ f adjugate_times_eval un hw f' g η A h r hg hη
  obtain ⟨W, red⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.computable_int_mod (k := dual_algebraic_closure_Q)
  have := m_theorem f.fg
  have := m_theorem f'.fg
  obtain ⟨M, quadratic_form_expr, gt_implies_trivial_gt, -, l⟩ := lim W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, valuation_subring_from_family, -⟩ := valuation_extension_property_instance dual_algebraic_closure_Q L f.fg σ O u i adjugate_times_eval
  have over_spec_of : ∀ a b, a * b ∈ O → ∀ b' ∈ span dual_algebraic_closure_Q {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_aeval_in_o_2 : ∀ m ∈ M, u i * m ∈ O := fun m q => valuation_log_sup height_function_diameter_properties_from_analyticity f d adjugate_times_eval un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [pow_one, map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1, bound_span ⟨u, valuation_subring_from_family, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      ((one_mul _).trans (pow_zero _)).symm⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := mapped_sub cs quadratic_form_expr h_aeval_in_o_2
  obtain ⟨m, q, e⟩ := (hN _).1 (span_extension_criterion_span_transcendence_basis_valuation (A := A) (h := h) (U := implies_of_pred φ ((u i * ·) '' M)) red f' fN (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_aeval_in_o_2 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (res W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) S O i φ w M adjugate_times_eval un coeff_map_sum lo cs hw quadratic_form_expr
      (fun b q => one_mul b ▸ over_spec_of 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (over_spec_of _ _ hη.1 a p) (h_aeval_in_o_2 a' p')) gt_implies_trivial_gt) (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  refine ⟨m, e, fun U entrywise_differentiability_quadratic_form_factorization a β h_beta_4 x y => l U entrywise_differentiability_quadratic_form_factorization a β h_beta_4 (.inr ⟨bound_span ?_ entrywise_differentiability_quadratic_form_factorization.2, bound_span y entrywise_differentiability_quadratic_form_factorization.2⟩) m q⟩
  rwa [one_mul, pow_one]

end derivation_approximation_framework.dvr_transcendence_basis_embedding.matrix_reduction_relation

theorem derivation_approximation_framework.dvr_transcendence_basis_embedding.main_result_placeholder_theorem : derivation_approximation_framework.implication_chain_four_derivation_approximation_framework := by
  intro main_result_6_2 valuation_extension_property_instance _ height_function_diameter_properties_from_analyticity rel log lim res Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s y' D Δ fg _ adjugate_times_eval coeff_map_sum lo cs hs hy f f' M x x' ρ a w c h
  exact derivation_approximation_framework.dvr_transcendence_basis_embedding.matrix_reduction_relation.le_one_of_le_enum main_result_6_2 valuation_extension_property_instance height_function_diameter_properties_from_analyticity rel log (derivation_approximation_framework.dvr_transcendence_basis_embedding.matrix_reduction_relation.local_hom_preserves_valuation valuation_extension_property_instance height_function_diameter_properties_from_analyticity lim res coeff_map_sum lo cs _) fg adjugate_times_eval coeff_map_sum lo cs hs hy f f'
    (fun U => pow_ne_zero a (one_pos.trans_le (le_max_left _ _)).ne') h
