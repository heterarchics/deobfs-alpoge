import Proofs.bounded_degree_transcendence
import Proofs.field_hom_descend

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_degree_bounds
open MvPolynomial IntermediateField Set transcendence_main_conjectures.countable_field_embeddings
open derivation_frame_existence.primcodable_structure (scaled_val_at_bound polynomial_data_structure)
open reduction_valuation_roth (witt_ideal)
variable {F k K L L₀ : Type} [Field F] [Field k] [Field K] [Field L] [Field L₀] [CharZero F] [IsAlgClosed F] [Algebra F k] [Algebra k K] [Algebra k L] [Algebra F L] [IsScalarTower F k L]
  [Algebra F L₀] (iL : L₀ →ₐ[F] L) {j : K →ₐ[k] L} {m C N s r : ℕ} {infinite_place_coefficient_data : Fin C → F} {poly_family : Fin N → L₀} {f : Option (Fin r) → K}
omit [CharZero F] [IsAlgClosed F] in
theorem lift_mv_poly (W : IntermediateField F L) (i : Fin C) : (algebraMap k L ∘ algebraMap F k ∘ infinite_place_coefficient_data) i ∈ W := by
  have := W.algebraMap_mem (infinite_place_coefficient_data i)
  rwa [IsScalarTower.algebraMap_apply F k L] at this
theorem index_type_constructor (up : transcendence_main_conjectures.ultrafilter_limit_structure_probabilistic_independence_bounds_2) [Algebra F K] [IsScalarTower F k K] {K₀ : Type} [Field K₀] [Algebra F K₀] (iK : K₀ →ₐ[F] K) (j₀ : K₀ →ₐ[F] L₀) (hj : ∀ a, iL (j₀ a) = j (iK a))
    {h_complexity_nn : Fin s ⊕ Fin r → K₀} (universal_membership_in_submodule : adjoin F (range h_complexity_nn) = ⊤) (fourier_transform_sum_a_identity : transcendence_basis_witness m (algebraMap F k ∘ infinite_place_coefficient_data) (iL ∘ poly_family) j (iK ∘ h_complexity_nn) f) : ∃ f₀, transcendence_basis_witness m infinite_place_coefficient_data poly_family j₀ h_complexity_nn f₀ := by
  obtain ⟨top, tb, ind, hy, alg_closed_val_extension_root⟩ := fourier_transform_sum_a_identity
  choose f₀ integer_valued_index_function using fun o => ratio_in_adjoin_field (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (lift_mv_poly _) fun i => ⟨h_complexity_nn i, rfl⟩)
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
  exact ⟨f₀, universal_membership_in_submodule, h_trans_basis_2, h_indep_6, hy₀, fun o p => alg_closed_val_extension_root o (up F k K K₀ iK inferInstance fr _ _ m _ p)⟩
theorem eval_composed_with_w_nonzero (up : transcendence_main_conjectures.ultrafilter_limit_structure_probabilistic_independence_bounds_2) {η : Fin s ⊕ Fin r → K} (fourier_transform_sum_a_identity : transcendence_basis_witness m (algebraMap F k ∘ infinite_place_coefficient_data) (iL ∘ poly_family) j η f) : ∃ (W : IntermediateField F L₀) (h_complexity_nn : Fin s ⊕ Fin r → W) (f₀ : Option (Fin r) → W),
    transcendence_basis_witness m infinite_place_coefficient_data poly_family W.val h_complexity_nn f₀ ∧ (∀ o, iL (h_complexity_nn o) = j (η o)) ∧ (∀ a ∈ W, ∃ b, j b = iL a) ∧ ∀ P, P ∈ witt_ideal F h_complexity_nn ↔ map (algebraMap F k) P ∈ witt_ideal k η := by
  obtain ⟨_, _⟩ := tow F k K
  choose η₁ e using fun o => ratio_in_adjoin_field (fourier_transform_sum_a_identity.2.2.2.1.2.2.2.1 o).2 iL.fieldRange (Sum.rec (lift_mv_poly _) fun i => ⟨poly_family i, rfl⟩)
  obtain ⟨W, h_complexity_nn, rfl, universal_membership_in_submodule⟩ : ∃ (W : IntermediateField F L₀) (h_complexity_nn : Fin s ⊕ Fin r → W), η₁ = W.val ∘ h_complexity_nn ∧ adjoin F (range h_complexity_nn) = ⊤ := by
    refine ⟨adjoin F (range η₁), fun t => ⟨η₁ t, subset_adjoin F _ (mem_range_self t)⟩, rfl, ?_⟩
    apply IntermediateField.map_injective (adjoin F (range η₁)).val
    rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  obtain ⟨iK, hj⟩ := factorization_into_roots (iL.comp W.val) (j.restrictScalars F) universal_membership_in_submodule fun o => ⟨η o, (e o).symm⟩
  obtain rfl : η = iK ∘ h_complexity_nn := funext fun o => j.injective ((e o).symm.trans (hj (h_complexity_nn o)).symm)
  obtain ⟨f₀, d⟩ := index_type_constructor (j := j) iL up iK W.val (fun a => (hj a).symm) universal_membership_in_submodule fourier_transform_sum_a_identity
  refine ⟨W, h_complexity_nn, f₀, d, e, fun a l => ⟨iK ⟨a, l⟩, hj ⟨a, l⟩⟩, fun P => ?_⟩
  change aeval h_complexity_nn P = 0 ↔ aeval (iK ∘ h_complexity_nn) (map (algebraMap F k) P) = 0
  rw [aeval_commutes_with_algebra_map_countable_field_embeddings, _root_.map_eq_zero iK]

theorem complex_embeddable_implies_unconditional_coincidence (up : transcendence_main_conjectures.ultrafilter_limit_structure_probabilistic_independence_bounds_2) : transcendence_main_conjectures.complex_to_unconditional_coincidence := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f _ l fourier_transform_sum_a_identity => ?_⟩
  obtain ⟨F, _, _, cl, mv_poly_zero_coeff, bound_card_product_function_space, hS⟩ := small (countable_range fun p : Fin (c σ + 1) × Fin C => κ p.1 p.2)
  obtain ⟨_, _⟩ := tow F k L
  choose infinite_place_coefficient_data matrix_property using fun i t => hS (mem_range_self (i, t))
  clear hS
  obtain rfl : κ = fun i => algebraMap F k ∘ infinite_place_coefficient_data i := funext fun i => funext fun t => (matrix_property i t).symm
  obtain ⟨L₀, _, _, iL, poly_family, rfl, -, h_gen_result_2⟩ := gen F ξ
  choose W₀ h_complexity_nn f₀ d₀ e₁ e₂ e₃ using fun i => eval_composed_with_w_nonzero iL up (fourier_transform_sum_a_identity i)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  obtain ⟨i, j, n, e, q⟩ := H σ F L₀ m C N s r poly_family W₀ infinite_place_coefficient_data h_complexity_nn f₀ (pair_shift L₀) l d₀
  have le : ∀ {i j}, W₀ i = W₀ j → W i ≤ W j := fun {i j} e x h => by
    have u : adjoin k (range (η i)) ≤ (W j).comap (W i).val := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
      obtain ⟨b, p⟩ := e₂ j _ (e.le (h_complexity_nn i o).2)
      exact (show (W i).val (η i o) ∈ W j from p.trans (e₁ i o) ▸ b.2))
    exact u (x := ⟨x, h⟩) ((fourier_transform_sum_a_identity i).1.ge mem_top)
  refine ⟨i, j, n, le_antisymm (le e) (le e.symm), q.imp (fun h o => (e₁ i o).symm.trans ((congrArg iL (h o)).trans (e₁ j o))) fun h p => h (Ideal.ext fun P => ?_)⟩
  rw [e₃, e₃, p]
end transcendence_main_conjectures.valuation_degree_bounds
