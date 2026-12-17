import Proofs.equiv_polynomial_axioms
import Proofs.mv_poly_subst_adjoin

set_option autoImplicit false
noncomputable section

open MvPolynomial derivation_frame_existence derivation_frame_existence.primcodable_structure
open Filter hiding map

namespace ideal_saturation_main_theorems.E
theorem main_implication_chain_main_implication_chain_5_6 : auxiliary_data_spectral_sl2_analytic → environment_bundle → complex_equivalence_condition → valuation_ring_transfer_property → valuation_bound_asymptotic → field_embedding_compatibility_main_implication_chain_5 → prop_valuation_transfer_condition → distance_completeness case_a_positive_b_positive_interpolation := by
  rintro o option_elim_commutes_with_ring_hom gi log2_color_count matrix_product_identity_with_ratios tr fib ⟨s, N, n, d, a, b, e, T, G, y, g₀⟩
  by_cases h : ∀ e, approximation_sequence n d a b e G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ u => (hk (u k le_rfl)).elim⟩
  by_cases a_anticommutes_with_b : 0 < a ∧ 0 < b
  swap
  · exact ⟨0, fun _ u => (a_anticommutes_with_b u).elim⟩
  by_cases gc : coefficient_set_matrix_factorization (zero_adjoined_range y) (N - (n + 1)) e (matrix_determinant_polynomial_ideal_saturation_main_theorems G)
  swap
  · exact ⟨0, fun _ _ _ u => (gc u).elim⟩
  have holds_commutation_under_algebra_map := (gi s N n d a b G (h 0).2.1).2 h
  obtain ⟨K, _, _, _, z, rfl, top⟩ := mv_poly_subst_adjoin.gen y
  have en : ∀ S : Set K, 0 ∈ S → Set.range z ⊆ S → zero_adjoined_range (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' S := by
    rintro S s0 l _ (rfl | ⟨i, rfl⟩)
    · exact ⟨0, s0, map_zero _⟩
    · exact ⟨z i, l ⟨i, rfl⟩, rfl⟩
  obtain ⟨F, G_composition⟩ : ∃ F : approximate_eigen_valuation s N K, map (algebraMap K ℂ) F = matrix_determinant_polynomial_ideal_saturation_main_theorems G := by
    choose c _ hc using fun α => en Set.univ trivial (Set.subset_univ _) (gc.1 α)
    refine ⟨∑ α ∈ (matrix_determinant_polynomial_ideal_saturation_main_theorems G).support, monomial α (c α), ?_⟩
    simp only [map_sum, map_monomial, hc]
    exact (as_sum _).symm
  suffices ∀ᶠ k in atTop, ∀ E, ∃ p ≤ k, ∃ τ : Fin p → ℂ, complex_interpolation_data_existence E k (algebraMap K ℂ ∘ z) τ ∧ row_op_closed_property k (matrix_determinant_polynomial_ideal_saturation_main_theorems G) (algebraMap K ℂ ∘ z) τ from
    this.exists.imp fun k u E _ _ _ => u E
  rw [← G_composition] at holds_commutation_under_algebra_map gc ⊢
  have g_at_base := ((o.h_invariance_props s N n d a b K F).2 ℂ _).1 holds_commutation_under_algebra_map
  obtain ⟨p, m, τ, π, g, forall_measurable, pair_zero_eq_eq, ga, fr⟩ := fib s N n d a b K F {Set.range z} a_anticommutes_with_b.1 a_anticommutes_with_b.2 g_at_base (Set.finite_singleton _) fun T t O _ l => by
    subst t
    exact ⟨F, 1, (log2_color_count s N _ d e K ℂ _ F g_at_base.additive_map_vanishes_on_closure).2 O _ (en O (zero_mem O) l) gc, (o.matrix_substitution_polynomial s N _ _).1.symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ := ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e1 : matrix_substitution_polynomial (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (matrix_substitution_polynomial g.val (map (algebraMap K _) F)) := by
    rw [((o.matrix_substitution_polynomial s N _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((option_elim_commutes_with_ring_hom.sized _ ℂ (algebraMap K ℂ ∘ z) _).2 (mv_poly_subst_adjoin.adjoin_algebraic_of_algebraically_independent (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ mv_poly_subst_adjoin.mem_2 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (mv_poly_subst_adjoin.fin _)).2 (Set.forall_mem_range (p := fun c => ∀ᶠ b in atTop, polynomial_data_structure b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
    ((option_elim_commutes_with_ring_hom.sized _ ℂ (algebraMap K ℂ ∘ τ) _).2 (mv_poly_subst_adjoin.adjoin_algebraic_of_algebraically_independent ψ (fun a => hψ ▸ mv_poly_subst_adjoin.mem_2 ψ a.2) (ga α))).1)
  filter_upwards [eventually_ge_atTop p, matrix_product_identity_with_ratios _ K p m z τ π top forall_measurable pair_zero_eq_eq fun O o => by simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O o,
    a1, a2] with k l c u v E
  exact ⟨p, l, _, (tr _ K ℂ _ E k p z _).2 ⟨τ, rfl, c E⟩, g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e1, coeff_map]; exact v _ ⟨α, rfl⟩⟩
end ideal_saturation_main_theorems.E
