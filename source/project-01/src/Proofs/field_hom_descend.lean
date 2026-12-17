import Proofs.transcendence_witness
import Proofs.ring_hom_evaluation_commute
import Proofs.separating_algebra_transitivity
import Proofs.alg_dependence_transcendence
import Proofs.countable_field_embeddings

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.countable_field_embeddings
open MvPolynomial IntermediateField Set
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound polynomial_data_structure)
open reduction_valuation_roth (witt_ideal)

theorem computability_descends_field_hom {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K}
    (h : graded_data_structure m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f)) : graded_data_structure m κ ξ η f := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, (map_ne_zero φ).1 c, fun o => ⟨(derivation_frame_existence.primcodable_structure.ring_hom_commutes.adjoin_algebraic_of_algebraically_independent φ _).1 ?_, (derivation_frame_existence.primcodable_structure.ring_hom_commutes.isomorphic_extension_criterion φ).1 ?_⟩, fun o => (derivation_frame_existence.primcodable_structure.ring_hom_commutes.isomorphic_extension_criterion φ).1 ?_⟩
  · rw [Sum.comp_elim]
    exact (d o).1
  · rw [Sum.comp_elim]
    exact (d o).2
  · rw [Sum.comp_elim]
    exact e o
theorem algebra_map_compat_matrix_transform_vanishing {K L : Type} [Field K] [Field L] (φ : K →+* L) {C : ℕ} (N : ℕ) (κ : Fin C → K) (e : ℕ → K) (i : ℕ) : scaled_y0 N (φ ∘ κ) (φ ∘ e) i = φ ∘ scaled_y0 N κ e i :=
  funext fun j => by simp [scaled_y0]

theorem core_with_complex_implies_trivial_core_countable_field_embeddings (up : transcendence_main_conjectures.ultrafilter_limit_structure_probabilistic_independence_bounds_2) : transcendence_main_conjectures.core_with_complex_implies_trivial_core_transcendence_main_conjectures := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f _ l fourier_transform_sum_a_identity Ω _ _ ρ e matrix_factorization_consequence id => ?_⟩
  obtain ⟨top, tb, ind, hy, alg_closed_val_extension_root⟩ := fourier_transform_sum_a_identity
  obtain ⟨F, _, _, cl, mv_poly_zero_coeff, bound_card_product_function_space, hS⟩ := small ((countable_range κ).union (countable_range (ρ ∘ e)))
  obtain ⟨_, _⟩ := tow F k K
  obtain ⟨_, _⟩ := tow F k L
  choose infinite_place_coefficient_data matrix_property using fun i => hS (Or.inl (mem_range_self i))
  obtain ⟨Ω₀, _, h_algebra_instance_2, ρ₀, e₀, e_anticommutation⟩ := step_indicator_diff_orthogonal_pair_lattice_steps ρ (algebraMap F k) e fun n => hS (Or.inr (mem_range_self n))
  clear hS
  obtain rfl : κ = algebraMap F k ∘ infinite_place_coefficient_data := funext fun i => (matrix_property i).symm
  obtain ⟨K₀, _, _, iK, h_complexity_nn, rfl, universal_membership_in_submodule, -⟩ := gen F η
  obtain ⟨L₀, _, _, iL, poly_family, rfl, -, h_gen_result_2⟩ := gen F ξ
  have e1 : ∀ (W : IntermediateField F L) i, (algebraMap k L ∘ algebraMap F k ∘ infinite_place_coefficient_data) i ∈ W := fun W i => by
    have := W.algebraMap_mem (infinite_place_coefficient_data i)
    rwa [IsScalarTower.algebraMap_apply F k L] at this
  obtain ⟨j₀, hj⟩ := factorization_into_roots ((j.restrictScalars F).comp iK) iL universal_membership_in_submodule fun o => ratio_in_adjoin_field (hy.2.2.2.1 o).2 _ (Sum.rec (e1 _) fun i => ⟨poly_family i, rfl⟩)
  choose f₀ integer_valued_index_function using fun o => ratio_in_adjoin_field (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (e1 _) fun i => ⟨h_complexity_nn i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (integer_valued_index_function o)).symm
  have hy₀ : graded_data_structure m (algebraMap F L₀ ∘ infinite_place_coefficient_data) poly_family (j₀ ∘ h_complexity_nn) (j₀ ∘ f₀) := computability_descends_field_hom (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ infinite_place_coefficient_data = algebraMap k L ∘ algebraMap F k ∘ infinite_place_coefficient_data from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ h_complexity_nn = j ∘ iK ∘ h_complexity_nn from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have h_trans_basis_2 : IsTranscendenceBasis F (h_complexity_nn ∘ .inr) := transcendence_basis_criterion_countable_field_embeddings (algebraic_independence_descends (K := k) iK tb.1) universal_membership_in_submodule fun o =>
    is_algebraic_from_finite_set (y := Sum.elim (algebraMap F K₀ ∘ infinite_place_coefficient_data) (h_complexity_nn ∘ .inr)) ((derivation_frame_existence.primcodable_structure.ring_hom_commutes.adjoin_algebraic_of_algebraically_independent (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ infinite_place_coefficient_data = algebraMap F L₀ ∘ infinite_place_coefficient_data from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (infinite_place_coefficient_data i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : derivation_approximation_framework.independent_pair_structure k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans h_trans_basis_2.cardinalMk_eq_trdeg⟩
  have h_indep_6 : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := algebraic_independence_descends (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  have : CharZero Ω₀ := h_algebra_instance_2.charZero
  have e2 : ∀ i P, aeval (scaled_y0 N (algebraMap F k ∘ infinite_place_coefficient_data) (ρ ∘ e) i) (map (algebraMap F k) P) = algebraMap F k (aeval (scaled_y0 N infinite_place_coefficient_data (ρ₀ ∘ e₀) i) P) := fun i P => by
    rw [e_anticommutation, algebra_map_compat_matrix_transform_vanishing]
    exact aeval_commutes_with_algebra_map_countable_field_embeddings k (Algebra.ofId F k) _ P
  obtain ⟨n, hn, P, prime_count_in_interval, vec_val_pair, hP⟩ := H σ F K₀ L₀ j₀ m C N s r infinite_place_coefficient_data poly_family h_complexity_nn f₀ (pair_shift L₀) l ⟨universal_membership_in_submodule, h_trans_basis_2, h_indep_6, hy₀, fun o p => alg_closed_val_extension_root o (up F k K K₀ iK cl fr _ _ m _ p)⟩ Ω₀ ρ₀ e₀
    (derivation_approximation_framework.computable_field_resolution.separating_algebra_pullback h_algebra_instance_2.toRatAlgHom matrix_factorization_consequence) fun i P p => (map_eq_zero (algebraMap F k)).1 ((e2 i P).symm.trans (id i (show aeval (iL ∘ poly_family) (map (algebraMap F k) P) = 0 by
      rw [aeval_commutes_with_algebra_map_countable_field_embeddings, show aeval poly_family P = 0 from p, map_zero])))
  refine ⟨n, hn, map (algebraMap F k) P, fun p => prime_count_in_interval ((map_eq_zero iL).1 ((aeval_commutes_with_algebra_map_countable_field_embeddings k iL poly_family P).symm.trans p)), ?_, fun i p => (e2 i P).trans ?_⟩
  · exact (Finset.sup_mono (support_map_subset _ P)).trans vec_val_pair
  · exact (map_eq_zero _).2 (hP i p)
end transcendence_main_conjectures.countable_field_embeddings
