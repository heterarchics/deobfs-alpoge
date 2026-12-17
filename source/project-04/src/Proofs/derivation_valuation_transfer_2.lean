import Proofs.valuation_submodule_constructions
import Proofs.alg_independence_galois
import Proofs.transcendence_basis_scaling
import Proofs.gauss_valuation_polynomial
import Proofs.valuation_adjoin_transfer
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.derivation_valuation_transfer.C
open Set derivation_approximation_framework transcendence_main_conjectures.C
theorem normalized_iterate_limit {k F M σ τ ι ι' κ κ' : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {E : σ → Derivation k M M}
    {E' : τ → Derivation F M M} {Θ tiling_type : M} {b : ι → M} {b' : ι' → M} {m : ℕ} {f : κ → M} (ε : κ' → κ) (h : gauge_maps_and_lattice_decompositions E' F tiling_type b' m f) (a : ∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ∀ x, cone_small_valuation E' O m (x * tiling_type ^ m) 1 → cone_small_valuation E O m (x * Θ ^ m) 1)
    (c : ∀ O, derivation_on_ideal_derivation_extension_algebraic F O → (∀ i, b i ∈ O) → ∀ i, b' i ∈ O) : gauge_maps_and_lattice_decompositions E F Θ b m (f ∘ ε) := fun O d j l => ⟨fun π u => by
  have := (h O d (ε j) l).1 π u
  rw [mul_right_comm] at this ⊢
  exact a O d _ this, fun n => a O d _ ((h O d (ε j) l).2 (c O d n))⟩
theorem ef (flt : transcendence_main_conjectures.C.inductive_transcendence_basis_property_valuation_submodule_constructions) (derivation_valuation_transfer_from_hypotheses : transcendence_main_conjectures.C.derivation_valuation_transfer_valuation_submodule_constructions) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) : transcendence_main_conjectures.C.relation_degree_field_existence := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E tsum_of_false_is_zero gen lift_to_zmod_p_pow _ μ l F _ _ _ _ scale_integer_matrix _ p _ ⟨le_E_j, v, g, tb, degree_bound_s, hg⟩ d B hp _ specialized_dimension
  have eval2_hom_from_base := gauss_valuation_construction_2.C.eval2_hom_from_base tsum_of_false_is_zero lift_to_zmod_p_pow
  have tr := gauss_valuation_construction_2.C.trace_and_rank_formula tsum_of_false_is_zero lift_to_zmod_p_pow
  have y_is_nonzero := gauss_valuation_construction_2.C.y_is_nonzero tsum_of_false_is_zero lift_to_zmod_p_pow
  have j_surjective (w : M) (h : σ → K) : transcendence_bounded_freeness.dual_pair_separation.J.wronskian_det_derivation_valuation_bounds_6 E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (transcendence_bounded_freeness.dual_pair_separation.J.wronskian_det_derivation_valuation_bounds_6 D h) := by
    rw [transcendence_bounded_freeness.dual_pair_separation.J.wronskian_det_derivation_valuation_bounds_6, gauss_valuation_construction_2.C.det_expansion_first_column_zero _ fun b => (eval2_hom_from_base none (h b)).trans (map_zero _), transcendence_bounded_freeness.dual_pair_separation.J.wronskian_det_derivation_valuation_bounds_6, RingHom.map_det]
    exact congrArg (_ * Matrix.det ·) (Matrix.ext fun a b => eval2_hom_from_base (some a) (h b))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨main_upper_bound_expression, _, eval_mv_poly_times_discriminant_power⟩ := fg_scalar_tower_transfer (F := F) special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q scale_integer_matrix lift_to_zmod_p_pow.fg (GT.algebraic_independence_finite_generation.fg_subfield_inheritance le_top lift_to_zmod_p_pow.fg)
  have membership_valuation_iff (o : Option σ) : g * o.elim 1 v ∈ C_valuation_submodule_constructions_2 D μ l := hg _ (by cases o <;> simp)
  have kl (o : Option σ) : uniform_derivation_bound D l (g * o.elim 1 v) := ((C_implies_main_result k K tsum_of_false_is_zero.fg σ z D tsum_of_false_is_zero).1 μ l).2.2.1 p _ (membership_valuation_iff o)
  suffices s : ∃ (f : Fin (d + 1) → M) (m : ℕ), 0 < m ∧ m ≤ (d + 4) * B ∧ IsTranscendenceBasis F f ∧ gauge_maps_and_lattice_decompositions E F (y ^ 2)⁻¹ (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) m f by
    obtain ⟨f, m, m0, le, arbitrary_element_extension, h⟩ := s
    refine ⟨l, _, (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) ∘ (Fintype.equivFin (Option σ)).symm, f, m, m0, le, fun i => Submodule.subset_span ⟨l, le_rfl, _, membership_valuation_iff _, rfl⟩, arbitrary_element_extension,
      fun O o j q => ⟨(h O o j q).1, fun n => (h O o j q).2 fun i => ?_⟩⟩
    simpa using n (Fintype.equivFin (Option σ) i)
  by_cases ins : ∀ a, algebraMap F M a ∈ range (algebraMap K M)
  · obtain ⟨_, _, _⟩ := carlson_lucks_image_in_E (k := k) ins
    obtain ⟨e, be⟩ := swap_zero_eval (is_algebraic_of_subset_adjoin (F := F) tb.isAlgebraic (IntermediateField.subset_adjoin F (range v))) (trdeg_decrement_in_tower tsum_of_false_is_zero.tb lift_to_zmod_p_pow.tb specialized_dimension)
    obtain ⟨v', e', h_teichmuller_rep, q, h⟩ := valuation_integral_closure_2.C.ext tsum_of_false_is_zero.tb be
    have t1 : Algebra.trdeg F M = Cardinal.mk (Option (Fin d)) := specialized_dimension.trans (by simp)
    obtain ⟨J, D', E', eisenstein_lambert_series, f', g', a, a'⟩ := pair_satisfies tsum_of_false_is_zero lift_to_zmod_p_pow eval2_hom_from_base tr j_surjective lifted_char_poly_eval rel h_teichmuller_rep e' (q ▸ be) h t1
    have analytic_function_properties : algebraMap K M J ≠ 0 := (map_ne_zero _).2 eisenstein_lambert_series
    have c0 : g / J ^ l ≠ 0 := div_ne_zero degree_bound_s (pow_ne_zero _ eisenstein_lambert_series)
    have uniform_deriv_bound (o : Option (Fin d)) : uniform_derivation_bound D' l (g / J ^ l * (o.map e).elim 1 v) := fun O o' π u => (a O o' _ _).1 (by
      rw [mul_right_comm, mul_right_comm (g / J ^ l), div_mul_cancel₀ _ (pow_ne_zero _ eisenstein_lambert_series)]
      exact kl _ O (valuation_subring_base_change o') π u)
    obtain ⟨pull_preserves_finite_type, mb'⟩ := (C_implies_main_result F K f'.fg _ _ D' f').2.1 _ (fun o : Option (Fin d) => g / J ^ l * (o.map e).elim 1 v) l le_E_j
    obtain ⟨m, le, m0, u, c, bu, c1, hc⟩ := hp F K f'.fg _ _ D' f' _ l eval_mv_poly_times_discriminant_power False.elim (Fintype.card_fin d) (fun _ => lt_max_of_lt_left one_pos) pull_preserves_finite_type ⟨le_E_j, v ∘ e, _, be, c0, by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [mb' uniform_deriv_bound none, mb' uniform_deriv_bound (some i)]⟩
    refine ⟨_, m, m0, le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), (scaled_transcendence_basis bu.1 c1 ((mul_comm y _ ▸ product_of_exponentials_bound tr eisenstein_lambert_series : Transcendental K (y * algebraMap K M J)).pow m0) t1).comp_equiv (finSuccEquiv d),
      normalized_iterate_limit _ ((derivation_valuation_transfer_from_hypotheses F K M _ _ D' _ E' f' (adjoin_scaled_y_is_top gen eisenstein_lambert_series) g' l le_E_j).2 _ _ _ (fun o : Option (Fin d) => c * o.elim 1 u) m m0 (Function.ne_iff.2 ⟨none, mul_ne_zero c0 one_ne_zero⟩) uniform_deriv_bound
        fun o => hc _ (by cases o <;> simp)) (fun O o x w => ?_) fun O _ n o => ?_⟩
    · have := (a' O o _ _).2 w
      rwa [mul_assoc, ← mul_pow, mul_pow y, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero 2 analytic_function_properties)] at this
    · refine mem_of_eq_of_mem ?_ (n (o.map e))
      simp only [map_mul, map_div₀, map_pow, mul_pow]
      field_simp
  obtain ⟨t, comap_uniformizer_surjectivity⟩ := not_forall.1 ins
  have tt := transcendental_not_in_base_field gen tr comap_uniformizer_surjectivity
  obtain ⟨e, be⟩ := swap_zero_eval (Y := algebraMap K M ∘ v) (is_algebraic_of_subset_adjoin (F := F) (extend_transcendence_basis_with_transcendental tb.1 tt lift_to_zmod_p_pow.tb.cardinalMk_eq_trdeg.ge).isAlgebraic
    (range_subset_iff.2 (Option.forall.2 ⟨IntermediateField.algebraMap_mem _ t, fun i => IntermediateField.subset_adjoin F _ (mem_range_self i)⟩))) specialized_dimension
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval F M main_upper_bound_expression _ _ be).1
  obtain ⟨c, c0, hc⟩ := (C_implies_main_result k M lift_to_zmod_p_pow.fg _ _ E lift_to_zmod_p_pow).2.2 F _ _ D' f'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero le_E_j.ne'
  obtain ⟨W, ψ, combined_map_first_component, hψ⟩ := extend_valuation_bound_existence tsum_of_false_is_zero gen lift_to_zmod_p_pow tr j_surjective height_function_diameter_properties_from_analyticity tb tt degree_bound_s l fun o O d n π u => by
    have := (derivation_valuation_transfer_from_hypotheses k K M σ z D y E tsum_of_false_is_zero gen lift_to_zmod_p_pow _ le_E_j).1 _ (kl o) O d n π u
    simpa only [to_lex_ordering le_E_j, Nat.add_sub_cancel] using this
  have quaternion_complex_linear_matrix : algebraMap K M g ≠ 0 := (map_ne_zero _).2 degree_bound_s
  obtain ⟨m, m0, le, f, arbitrary_element_extension, h⟩ := flt d B hp F M main_upper_bound_expression _ _ D' f' ((y ^ 2)⁻¹ * c) (fun o => algebraMap K M (g * (o.map e).elim 1 v) * y ^ (l + 1) * ψ) (W + 1) W.succ_pos eval_mv_poly_times_discriminant_power (Fintype.card_fin _)
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ y_is_nonzero)) c0) (fun o O d π u => by
      simp only [to_lex_ordering W.succ_pos, Nat.add_sub_cancel]
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact (hc O d _ _ _).2 ((hψ O d).2 _ π u)) (by
      convert be using 1
      funext i
      simp only [Option.map, Option.elim, map_mul, map_one, Function.comp]
      field_simp)
  exact ⟨f, m, m0, le, arbitrary_element_extension, normalized_iterate_limit id h (fun O o x w => (hc O o _ _ _).1 (by rwa [mul_pow, ← mul_assoc] at w)) fun O o n i => mul_mem (n _) ((hψ O o).1 n)⟩
end transcendence_main_conjectures.derivation_valuation_transfer.C
