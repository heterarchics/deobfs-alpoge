import Proofs.valuation_transfer_reindex
import Proofs.valuation_subring_properties
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_transfer_reindexing
open IntermediateField Set transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J reduction_valuation_roth Submodule Filter derivation_approximation_framework.dvr_transcendence_basis_embedding.matrix_reduction_relation
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (dual_basis_structure_galois_valuation_descent p_basis_structure approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus to_matrix)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem derivation_membership_criterion_valuation_transfer_reindexing {W : unit_congruence_pair dual_algebraic_closure_Q} (red : GoodValuationFamily W) {S σ : Type} [Field S] [Algebra dual_algebraic_closure_Q S] [good_ring dual_algebraic_closure_Q S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation dual_algebraic_closure_Q S S}
    (f : tangent_space_structure w Δ) {A : S} {n r : ℕ} {G H N : Submodule dual_algebraic_closure_Q S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (gt_implies_trivial_gt : transcendence_bounded_freeness.char_zero_reduction_valuation.good_basis_data W w n G {r} (fun _ => H) U)
    (z : wronskian_2x2 Δ h ≠ 0) (n0 : 0 < n) (fin_n_vector : r % n = 1 % n) {P : MvPolynomial σ dual_algebraic_closure_Q} {γ : σ →₀ ℕ} (hγ : γ ∈ P.support) (a : (A * ∏ j, h j) ^ n ∈ G)
    (b : (A * ∏ j, h j) ^ r * MvPolynomial.aeval h P / (∏ i, h i ^ (γ i + 1)) * wronskian_2x2 Δ h ∈ H) : A * wronskian_2x2 Δ h ∈ N := by
  have h0 : ∀ i, h i ≠ 0 := fun i e => z (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _))
  obtain ⟨c, c1, b⟩ : ∃ c : (σ →₀ ℕ) → dual_algebraic_closure_Q, c γ = 1 ∧ (A * ∏ j, h j) ^ r * (∑ α ∈ P.support, algebraMap dual_algebraic_closure_Q S (c α) * ∏ i, h i ^ α i) *
      (∏ i, (h i)⁻¹ ^ (γ i + 1)) * wronskian_2x2 Δ h ∈ H := by
    refine ⟨fun α => (P.coeff γ)⁻¹ * P.coeff α, inv_mul_cancel₀ (MvPolynomial.mem_support_iff.1 hγ), ?_⟩
    convert H.smul_mem (P.coeff γ)⁻¹ b using 1
    simp only [map_mul, mul_assoc (algebraMap dual_algebraic_closure_Q S _), ← Finset.mul_sum, inv_pow, Finset.prod_inv_distrib]
    rw [Algebra.smul_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    ring
  have : good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q := m_theorem (fg_top_iff.2 inferInstance)
  obtain ⟨nat_index_eq, -, pair_two_eq_add, pair_three_eq_mul⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W red dual_algebraic_closure_Q S
  have e0 : ∃ᶠ p in approximation_transfer_3, p.Prime ∧ p ≡ 1 [MOD n] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one n0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in approximation_transfer_3, r ≤ p ∧ P.totalDegree < p := mem_inf_of_left ((eventually_ge_atTop _).and (eventually_gt_atTop _))
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨l, l'⟩, ⟨o⟩, _, _⟩, ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩, ⟨ev_negation_identity, existence_of_z_v_t_pi⟩, ⟨m1, rho_inv_mul_eq_one, implication_chain_14⟩, galois_division_valuation, transfer_integral_closure⟩ := (e0.and_eventually ((e1.and nat_index_eq).and (((pair_two_eq_add {A * wronskian_2x2 Δ h} (finite_singleton _)).and
    (pair_three_eq_mul _ N (fg_span_singleton (A * wronskian_2x2 Δ h)) fN).1).and ((((transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_preserves_trace_and_discriminant_foundations_2 W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (to_finsupp_monomial_lemmas f).1, (to_finsupp_monomial_lemmas f).2⟩).and gt_implies_trivial_gt).and
      (((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (wronskian_2x2 Δ h)⁻¹))).and
        ((eventually_all.2 fun j => red.mem S (h j)⁻¹).and ((eventually_all_finset P.support).2 fun α _ => red.mem S (algebraMap dual_algebraic_closure_Q S (c α))))))))).exists
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l).1 (Nat.ModEq.trans fin_n_vector p1.symm)
  replace hj : p = n * j + r := by omega
  obtain ⟨D, fr, d⟩ := ev_negation_identity
  obtain ⟨C, cc⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.existence_of_constant_main _ _ _ σ _ D pp fr
  have J : reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism _) (wronskian_2x2 Δ h) (to_matrix D (real_span_lie (W S p) ∘ h)) := reduction_structure_residue_map_module_structure.det fun a b => (valuation_map_eq_val (d a _ (rho_inv_mul_eq_one b)).1).imp fun _ q => q.trans (d a _ (rho_inv_mul_eq_one b)).2.symm
  have T : reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism _) (∏ i, h i) (∏ i, (real_span_lie (W S p) ∘ h) i) := reduction_structure_residue_map_module_structure.prod_2 fun i => valuation_map_eq_val (rho_inv_mul_eq_one i)
  have I : reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism _) (∏ i, (h i)⁻¹ ^ (γ i + 1)) (∏ i, real_span_lie (W S p) (h i)⁻¹ ^ (γ i + 1)) := reduction_structure_residue_map_module_structure.prod_2 fun i => (valuation_map_eq_val (galois_division_valuation i)).pow _
  have Y : reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism (W S p)) (∑ α ∈ P.support, algebraMap dual_algebraic_closure_Q S (c α) * ∏ i, h i ^ α i)
      (∑ α ∈ P.support, algebraMap (lattice_structure (W dual_algebraic_closure_Q p)) _ (real_span_lie (W dual_algebraic_closure_Q p) (c α)) * ∏ i, (real_span_lie (W S p) ∘ h) i ^ α i) := by
    rw [← Finset.sum_attach, ← Finset.sum_attach P.support]
    exact Finset.sum_hom_rel (r := reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism (W S p))) ⟨zero_mem _, map_zero _⟩ fun α _ _ => reduction_structure_residue_map_module_structure.add
      (reduction_structure_residue_map_module_structure.mul ((valuation_map_eq_val (transfer_integral_closure _ α.2)).imp fun _ q => q.trans (o.monotone_in_exponent_height_place_bounds_3.2 _).symm) (reduction_structure_residue_map_module_structure.prod_2 fun i => (valuation_map_eq_val (rho_inv_mul_eq_one i)).pow _))
  have galois_sum_bound := J.mul (valuation_map_eq_val implication_chain_14)
  rw [mul_inv_cancel₀ z] at galois_sum_bound
  obtain ⟨C', c', e⟩ := transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.non_degeneracy_transfer_matrix_transcendence _ _ _ σ _ D pp fr C _ cc (left_ne_zero_of_mul_eq_one (galois_sum_bound.2.symm.trans (map_one _)))
  have monotone_in_exponent_height_place_bounds_3 : ∀ (X : Submodule dual_algebraic_closure_Q S) a b, a ∈ X → reduction_structure_residue_map_module_structure (residue_ring_hom_residue_ring_homomorphism _) a b → b ∈ d_minus (W dual_algebraic_closure_Q p) (W S p) X := fun X a b m q => subset_span ⟨a, m, valuation_map_unique q⟩
  have x := existence_of_z_v_t_pi C cc j _ (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (monotone_in_exponent_height_place_bounds_3 _ _ _ a (((valuation_map_eq_val m1).mul T).pow n)) j)
    (monotone_in_exponent_height_place_bounds_3 _ _ _ b ((((((valuation_map_eq_val m1).mul T).pow r).mul Y).mul I).mul J)))
  have := Fact.mk pp
  have y := mono (k := lattice_structure (W dual_algebraic_closure_Q p)) (fun c => surjective_frobenius _ p c) c'.lin c'.mon pp.pos (u' := fun i => real_span_lie (W S p) (h i)⁻¹) (fun i => by
      have := (valuation_map_eq_val (rho_inv_mul_eq_one i)).mul (valuation_map_eq_val (galois_division_valuation i))
      rw [mul_inv_cancel₀ (h0 i)] at this
      exact this.2.symm.trans (map_one _)) (fun α => real_span_lie (W dual_algebraic_closure_Q p) (c α)) hγ ((congrArg _ c1).trans (valuation_map_unique reduction_structure_residue_map_module_structure.one_2))
    fun α hα i => ((MvPolynomial.monomial_le_degreeOf i hα).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans_lt l'
  rw [show ∀ a T Y I J : lattice_structure (W S p), ((a * T) ^ n) ^ j * ((a * T) ^ r * Y * I * J) = a ^ (n * j + r) * (T ^ (n * j + r) * Y * I) * J from fun _ _ _ _ _ => by ring,
    ← hj, e, c'.lin, y, mul_one, ← valuation_map_unique ((valuation_map_eq_val m1).mul J)] at x
  exact existence_of_t_and_pi.2.2 (field_extension_valuation_closure.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem unique_additive_map {S σ σ' : Type} [Field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {p : ℕ} {u : σ → S} {C : S →+ S}
    (c : p_basis_structure p u C) : p_basis_structure p (u ∘ ε) C := ⟨fun g => gen_well_defined_on_span ε (c.gen g), c.lin, monomial_C_invariance_under_equiv ε c.mon⟩
theorem property_under_equivariant_reindexing {W : unit_congruence_pair dual_algebraic_closure_Q} {S σ σ' : Type} [Field S] [Algebra dual_algebraic_closure_Q S] [good_ring dual_algebraic_closure_Q S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {w : σ → S}
    {n : ℕ} {G : Submodule dual_algebraic_closure_Q S} {I : Finset ℕ} {H : ℕ → Submodule dual_algebraic_closure_Q S} {U : Set S} (gt_implies_trivial_gt : transcendence_bounded_freeness.char_zero_reduction_valuation.good_basis_data W (w ∘ ε) n G I H U) : transcendence_bounded_freeness.char_zero_reduction_valuation.good_basis_data W w n G I H U := by
  refine Eventually.mono gt_implies_trivial_gt ?_
  intro p h _ C c
  exact h C (unique_additive_map (u := real_span_lie (W S p) ∘ w) ε c)

theorem valuation_transfer_main_result (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (lim : derivation_approximation_framework.pair_containment_implies) (hres : derivation_approximation_framework.all_embeddings_extend) : main_transfer_statement_valuation_transfer_reindexing := by
  intro L S σ σ' _ _ _ _ _ _ _ _ O φ i ε u E w Δ coeff_map_sum lo cs f adjugate_times_eval un hw f' v P A n r g η z n0 fin_n_vector γ hγ hg hη
  obtain ⟨W, red⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.computable_int_mod (k := dual_algebraic_closure_Q)
  have := m_theorem f.fg
  have := m_theorem f'.fg
  obtain ⟨M, quadratic_form_expr, gt_implies_trivial_gt, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, valuation_subring_from_family, -⟩ := valuation_extension_property_instance dual_algebraic_closure_Q L f.fg σ O u i adjugate_times_eval
  have over_spec_of : ∀ a b, a * b ∈ O → ∀ b' ∈ span dual_algebraic_closure_Q {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_aeval_in_o_2 : ∀ m ∈ M, u i * m ∈ O := fun m q => valuation_log_sup height_function_diameter_properties_from_analyticity f d adjugate_times_eval un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', bound_span ⟨u, valuation_subring_from_family, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := mapped_sub cs quadratic_form_expr h_aeval_in_o_2
  have derivation_valuation_product_estimate := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M adjugate_times_eval un coeff_map_sum lo cs hw quadratic_form_expr
      (fun b q => one_mul b ▸ over_spec_of 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (over_spec_of _ _ hη.1 a p) (h_aeval_in_o_2 a' p')) gt_implies_trivial_gt
  obtain ⟨m, q, e⟩ := (hN _).1 (derivation_membership_criterion_valuation_transfer_reindexing (A := A) (h := v) (U := implies_of_pred φ ((u i * ·) '' M)) (G := span dual_algebraic_closure_Q (implies_of_pred φ (span dual_algebraic_closure_Q {g} : Submodule dual_algebraic_closure_Q L)))
    (H := span dual_algebraic_closure_Q (implies_of_pred φ ((u i * ·) '' (span dual_algebraic_closure_Q {η} : Submodule dual_algebraic_closure_Q L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_aeval_in_o_2 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (property_under_equivariant_reindexing ε derivation_valuation_product_estimate) z n0 fin_n_vector hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  exact ⟨m, e, fun U entrywise_differentiability_quadratic_form_factorization a β h_beta_4 x y => l U entrywise_differentiability_quadratic_form_factorization a β h_beta_4 (.inr ⟨bound_span x entrywise_differentiability_quadratic_form_factorization.2, bound_span y entrywise_differentiability_quadratic_form_factorization.2⟩) m q⟩

theorem teichmuller_product (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (rel : derivation_approximation_framework.poly_property_implication) (log : derivation_approximation_framework.godel_class_exists) (lim : derivation_approximation_framework.pair_containment_implies) (hres : derivation_approximation_framework.all_embeddings_extend) : derivation_approximation_framework.filtration_from_valuation_bound :=
  main_theorem_assembly_valuation_transfer_reindexing main_result_6_2 height_function_diameter_properties_from_analyticity rel log (valuation_transfer_main_result valuation_extension_property_instance height_function_diameter_properties_from_analyticity lim hres)
end derivation_approximation_framework.valuation_transfer_reindexing
