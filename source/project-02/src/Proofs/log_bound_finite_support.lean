module
public import Proofs.ideal_sheaf_height_bounds
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry NumberField Module TopologicalSpace bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace log_bound_finite_support_2

private theorem top_form_generator_spans {k : Type} [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k)
    (hrank : Module.rank V.K Ω[V.K⁄k] = V.dim) {omega_singleton : ⋀[V.K]^V.dim Ω[V.K⁄k]} (h₀ : omega_singleton ≠ 0)
    (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : ∃ f : V.K, f • omega_singleton = ω := by
  have : Module.Finite V.K Ω[V.K⁄k] := Module.finite_of_rank_eq_nat hrank
  have hfin : finrank V.K (⋀[V.K]^V.dim Ω[V.K⁄k]) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_of_rank_eq hrank, Nat.choose_self]
  exact (finrank_eq_one_iff_of_nonzero' omega_singleton h₀).1 hfin ω

private theorem log_sup_norm_finite_support (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F]
    {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) :
    (Function.support fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (⨆ i, w.norm (x i))).Finite := by
  refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => ((hPL F).2.2.1 (x i) i.2).1).subset ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (x i))
  rw [Function.mem_support, ← hi] at hw
  have hx : x i ≠ 0 := fun h => hw (by rw [h, ((hPL F).1 w 0 0).2.2.2.1.2 rfl, Real.log_zero])
  exact Set.mem_iUnion.2 ⟨⟨i, hx⟩, fun h => hw (by rw [h, Real.log_one])⟩

private theorem log_bound_finite_support (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F]
    (N : ℕ+) : (Function.support fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (w.bound N)).Finite := by
  refine ((hPL F).2.2.1 ((N : ℕ) : F) (Nat.cast_ne_zero.2 N.ne_zero)).1.subset ?_
  intro w hw h
  apply hw
  change Real.log (w.bound N) = 0
  rw [show w.bound N = 1 by simp only [valuation_subring_data_reduced_basis_valuation.bound]; rw [h]; simp]
  exact Real.log_one

private theorem log_bound_nonneg_log_bound_finite_support (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F]
    (w : valuation_subring_data_reduced_basis_valuation F) (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hPL F).2.1 w N N).1

private theorem tsum_add_linear_combination {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    ∑ᶠ x, (f x + g x + c * h x + e x) = ∑ᶠ x, f x + ∑ᶠ x, g x + c * ∑ᶠ x, h x + ∑ᶠ x, e x := by
  have hch : (Function.support fun x => c * h x).Finite :=
    hh.subset fun x hx => right_ne_zero_of_mul hx
  have hfg : (Function.support fun x => f x + g x).Finite :=
    (hf.union hg).subset (Function.support_add _ _)
  rw [finsum_add_distrib ((hfg.union hch).subset (Function.support_add _ _)) he,
    finsum_add_distrib hfg hch, finsum_add_distrib hf hg, mul_finsum]

private theorem linear_combination_finite_support {α : Type} {f g h e : α → ℝ} (c : ℝ) (hf : f.support.Finite)
    (hg : g.support.Finite) (hh : h.support.Finite) (he : e.support.Finite) :
    (Function.support fun x => f x + g x + c * h x + e x).Finite := by
  refine ((hf.union hg).union (hh.union he)).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  exact hx (by simp [hn.1.1, hn.1.2, hn.2.1, hn.2.2])

end log_bound_finite_support_2

open log_bound_finite_support_2 in
theorem lift_preserves_property_via_opaque_chain : log_bound_finite_support_2 := by
  intro hPL h_w_le_lift h_w_le_truncation hCE hSB hHG complement_exists k_div_r_nonneg h_mem_ideal_2 sum_nonneg_3 h_closed_ball_prop h_finite_dim_field h_b_le_c_n v_dvd_p k _ _ V D hD a N ω hω r ε hε
  classical
  obtain ⟨-, K, omega_singleton, hK⟩ := hCE k (vector_space_to_module V)
  obtain ⟨D', h_dim_bound_6, term_kwfpno, h_41⟩ := h_mem_ideal_2 k (vector_space_to_module V) D hD
  obtain ⟨A, h_subgroup_le, h_third_component_11⟩ := sum_nonneg_3 k V
  obtain ⟨def_index_map, h_main_goal⟩ := h_w_le_lift k (vector_space_to_module V) K
  obtain ⟨discr_log_bound_height_bound_monomial_system, h_log_d_le_e⟩ := h_w_le_lift k (vector_space_to_module V) D'
  obtain ⟨lambda_slope, inverse_in_a_prime⟩ := h_w_le_lift k (vector_space_to_module V) A
  choose f hf using fun i => top_form_generator_spans (vector_space_to_module V) (k_div_r_nonneg k _) hK.1 (ω i)
  have cone_witt_cond : ∀ i x, formally_rational_at_point x (f i * (K.eqn x * D'.eqn x * A.eqn x ^ a)) := fun i =>
    h_finite_dim_field k V D K D' A omega_singleton a (f i) hK h_dim_bound_6 h_subgroup_le (by rw [hf i]; exact hω i)
  have h_closeds_exists : ∀ i : {i // f i ≠ 0}, ∃ (Z : Closeds V.X) (M : ℕ+), Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (vector_space_to_module V).pointed_stalk_hom F)
        (w : valuation_subring_data_reduced_basis_valuation F), P.pt ∉ Z → Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f i))) ≤
          def_index_map F P w + discr_log_bound_height_bound_monomial_system F P w + a * lambda_slope F P w + Real.log (w.bound M) := by
    intro i
    obtain ⟨Z, M, morphism_evaluation_at_points, hb⟩ := hSB k (vector_space_to_module V) (Fin 3) ![K, D', A] ![def_index_map, discr_log_bound_height_bound_monomial_system, lambda_slope]
      ![1, 1, (a : ℤ)] (f i) (by intro j; fin_cases j; exacts [h_main_goal, h_log_d_le_e, inverse_in_a_prime]) i.2
      (by
        intro x
        rw [Fin.prod_univ_three]
        change formally_rational_at_point x (f i * (K.eqn x ^ (1 : ℤ) * D'.eqn x ^ (1 : ℤ) * A.eqn x ^ (a : ℤ)))
        rw [zpow_one, zpow_one, zpow_natCast]
        exact cone_witt_cond i x)
    refine ⟨Z, M, morphism_evaluation_at_points, fun F _ _ _ P w hP => ?_⟩
    have hbw := hb F P w hP
    rw [Fin.sum_univ_three] at hbw
    refine hbw.trans_eq ?_
    change ((1 : ℤ) : ℝ) * def_index_map F P w + ((1 : ℤ) : ℝ) * discr_log_bound_height_bound_monomial_system F P w + ((a : ℤ) : ℝ) * lambda_slope F P w + _ = _
    push_cast
    ring
  choose definable_by_bounded_degree_polynomials bounded_integral_matrix h_coeff_bounded_3 hMs using h_closeds_exists
  obtain ⟨extension_defect, threshold_bound_indexing_construction, h_cubic⟩ := complement_exists k (vector_space_to_module V)
  obtain ⟨construct_step_element, h_mem_z_2, hu⟩ := extension_defect ((Set.range fun i : {i // f i ≠ 0} => f i) ∪
      Set.range fun i => V.coord i / V.coord 0) ((Set.finite_range _).union (Set.finite_range _))
    (by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact i.2 hi
      · exact div_ne_zero (V.elem_map_nonzero i) (V.elem_map_nonzero 0) hi)
  obtain ⟨threshold_bound_witness, proper_subgroup_bound, hKs⟩ := threshold_bound_indexing_construction K
  obtain ⟨integer_monoid_algebra, center_support_prop, hAs⟩ := threshold_bound_indexing_construction A
  obtain ⟨is_minimal_polynomial_divisor, dyadic_lattice_vanishing, h_support_subset_7, hB⟩ := h_b_le_c_n k V D D' discr_log_bound_height_bound_monomial_system hD h_dim_bound_6 h_log_d_le_e
  have hAx : ∀ x : V.X, ∃ b, x ∈ (V.local_deriv_bound b).1 ∧
      regular_and_invertible (V := vector_space_to_module V) x ((V.coord 0 / V.coord b) / A.eqn x) := fun x =>
    let ⟨b, hb⟩ := V.teichmuller_cover x
    ⟨b, hb, h_subgroup_le b x hb⟩
  have h_coord_eqn : ∀ (x : V.X) (b i : Fin (V.M + 1)), V.coord i / V.coord 0 * A.eqn x =
      V.coord i / V.coord b * ((V.coord 0 / V.coord b) / A.eqn x)⁻¹ := by
    intro x b i
    have := V.elem_map_nonzero 0
    have := V.elem_map_nonzero b
    have := A.divisor_eqn_nonzero x
    field_simp
  obtain ⟨restricted_product_properties, height_submodule_with_symplectic_action, symmetric_block_matrix_construction, h_restricted_prod, hH⟩ := hHG k (vector_space_to_module V) A lambda_slope (V.M + 1)
    (fun i => V.coord i / V.coord 0) inverse_in_a_prime
    (fun i x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      rw [pow_one, h_coord_eqn x b i]
      exact (stalk_image_subring x).mul_mem ((V.mem_local_ring_iff_aeval b x).1 hb i) hu.2.2)
    (fun x => by
      obtain ⟨b, hb, hu⟩ := hAx x
      refine ⟨b, ?_⟩
      rw [h_coord_eqn x b b, div_self (V.elem_map_nonzero b), one_mul]
      exact hu.one_inv_x)
  obtain ⟨bounded_degree_poly, obtain_mid, h_def_poly⟩ := h_cubic {i // f i ≠ 0} definable_by_bounded_degree_polynomials h_coeff_bounded_3
  obtain ⟨all_entries_in_trivial_subring, h_proper_analytic, entries_in_subring⟩ := v_dvd_p k (vector_space_to_module V) K A 1 (fun _ => D') ⟨omega_singleton, hK⟩ h_third_component_11
    (fun _ => term_kwfpno) r ε hε
  obtain ⟨Z, morphism_evaluation_at_points, h_le_to_nat⟩ := h_cubic (Fin 7) ![all_entries_in_trivial_subring, bounded_degree_poly, construct_step_element, threshold_bound_witness, integer_monoid_algebra, is_minimal_polynomial_divisor, restricted_product_properties]
    (by intro i; fin_cases i; exacts [h_proper_analytic, obtain_mid, h_mem_z_2, proper_subgroup_bound, center_support_prop, h_support_subset_7, h_restricted_prod])
  obtain ⟨C₁, hC₁⟩ := entries_in_subring def_index_map lambda_slope (fun _ => discr_log_bound_height_bound_monomial_system) h_main_goal inverse_in_a_prime (fun _ => h_log_d_le_e)
  refine ⟨Z, C₁ + 2 * finrank ℚ k * (Real.log ((∏ i, bounded_integral_matrix i : ℕ+) : ℕ) + Real.log (dyadic_lattice_vanishing : ℕ)) +
    (a + ε) * symmetric_block_matrix_construction, morphism_evaluation_at_points, ?_⟩
  intro F _ _ _ hr P h_poly_cond_2 h_product_bound_6 y z hy hz
  have hnot : ∀ i, P.pt ∉ ![all_entries_in_trivial_subring, bounded_degree_poly, construct_step_element, threshold_bound_witness, integer_monoid_algebra, is_minimal_polynomial_divisor, restricted_product_properties] i := fun i h => h_poly_cond_2 (h_le_to_nat i h)
  obtain ⟨P', prime_property, hP'⟩ := h_closed_ball_prop k V F P
  have prime_lift : P'.pt ∉ all_entries_in_trivial_subring := prime_property ▸ hnot 0
  have result_5 : P'.pt ∉ bounded_degree_poly := prime_property ▸ hnot 1
  have surj_witness : P'.pt ∉ construct_step_element := prime_property ▸ hnot 2
  have hPK : P'.pt ∉ threshold_bound_witness := prime_property ▸ hnot 3
  have shift_span_pair_third : P'.pt ∉ integer_monoid_algebra := prime_property ▸ hnot 4
  have theta_in_nonunits : P'.pt ∉ is_minimal_polynomial_divisor := prime_property ▸ hnot 5
  have h_height_bound_20 : P'.pt ∉ restricted_product_properties := prime_property ▸ hnot 6
  obtain ⟨c, hc, hyc⟩ := hP' (Fin (V.M + 1)) V.K (V.coord 0) (fun i => V.coord i / V.coord 0) y
    (V.elem_map_nonzero 0) (fun i => Or.inr (hu _ (hnot 2) _ (Or.inr ⟨i, rfl⟩)))
    (by
      convert hy using 1
      funext i
      rw [smul_eq_mul, div_mul_cancel₀ _ (V.elem_map_nonzero 0)])
  obtain ⟨c', hc', coeff_complex_height_bound⟩ := hP' (Fin (N + 1)) _ omega_singleton f z hK.1
    (fun i => by
      by_cases h : f i = 0
      exacts [Or.inl h, Or.inr (hu _ (hnot 2) _ (Or.inl ⟨⟨i, h⟩, rfl⟩))])
    (by
      convert hz using 1
      funext i
      exact hf i)
  have norm_nonneg_z : z ≠ 0 := by
    obtain ⟨-, b, -, -, ⟨i, hi⟩, hzb⟩ := hz
    intro h0
    have h1 := congr_fun h0 i
    rw [hzb i] at h1
    exact (hi.map (P.iso.toRingHom.comp (V.X.residue P.pt).hom)).ne_zero h1
  have hx0 : (fun i => P'.gen_element_of_index_schanuel_main_existence (f i)) ≠ 0 := fun h => norm_nonneg_z (by
    rw [coeff_complex_height_bound]
    exact (congrArg (c' • ·) h).trans (smul_zero c'))
  have h_z_nonzero : P'.gen_element_of_index_schanuel_main_existence 0 = 0 := by simpa using P'.eval_algebra_map_eq_id 0
  have finrank_pos_3 : (0 : ℝ) < finrank k F := by
    have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact_mod_cast Module.finrank_pos
  have const_in_ideal : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have hsK := h_w_le_truncation k _ K def_index_map h_main_goal F P' fun h => hPK (hKs h)
  have h_pow := h_w_le_truncation k _ D' discr_log_bound_height_bound_monomial_system h_log_d_le_e F P' (by rw [h_41, prime_property]; exact h_product_bound_6)
  have hsA := h_w_le_truncation k _ A lambda_slope inverse_in_a_prime F P' fun h => shift_span_pair_third (hAs h)
  have h_valuation_2 : ∀ (w : valuation_subring_data_reduced_basis_valuation F) (j : {i // f i ≠ 0}),
      Real.log (w.bound (bounded_integral_matrix j)) ≤ Real.log (w.bound (∏ i, bounded_integral_matrix i)) := by
    intro w j
    rw [← Finset.mul_prod_erase Finset.univ bounded_integral_matrix (Finset.mem_univ j), ((hPL F).2.1 w _ _).2.1]
    have h1 := ((hPL F).2.1 w (bounded_integral_matrix j) 1).1
    have h2 := ((hPL F).2.1 w (∏ i ∈ Finset.univ.erase j, bounded_integral_matrix i) 1).1
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) h2)
  have pos_log_bound : ∀ w : valuation_subring_data_reduced_basis_valuation F, Real.log (⨆ i, w.norm (P'.gen_element_of_index_schanuel_main_existence (f i))) ≤
      def_index_map F P' w + discr_log_bound_height_bound_monomial_system F P' w + a * lambda_slope F P' w + Real.log (w.bound (∏ i, bounded_integral_matrix i)) := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i, w.norm (P'.gen_element_of_index_schanuel_main_existence (f i)) = ⨆ j, w.norm (P'.gen_element_of_index_schanuel_main_existence (f j)) :=
      exists_eq_ciSup_of_finite
    rw [← hi]
    have tendsto_v : P'.gen_element_of_index_schanuel_main_existence (f i) ≠ 0 := by
      intro h0
      apply hx0
      funext j
      change P'.gen_element_of_index_schanuel_main_existence (f j) = 0
      have hle : w.norm (P'.gen_element_of_index_schanuel_main_existence (f j)) ≤ w.norm (P'.gen_element_of_index_schanuel_main_existence (f i)) := by
        rw [hi]
        exact le_ciSup (Set.finite_range fun j => w.norm (P'.gen_element_of_index_schanuel_main_existence (f j))).bddAbove j
      rw [h0, ((hPL F).1 w 0 0).2.2.2.1.2 rfl] at hle
      exact ((hPL F).1 w _ 0).2.2.2.1.1 (le_antisymm hle ((hPL F).1 w _ 0).2.2.1)
    have hfi : f i ≠ 0 := fun h => tendsto_v (by rw [h, h_z_nonzero])
    exact (hMs ⟨i, hfi⟩ F P' w fun h => result_5 (h_def_poly ⟨i, hfi⟩ h)).trans
      (by linarith [h_valuation_2 w ⟨i, hfi⟩])
  have hsN := log_bound_finite_support hPL (F := F) (∏ i, bounded_integral_matrix i)
  have e1 : Height.logHeight z = ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, Real.log (⨆ i, w.norm (P'.gen_element_of_index_schanuel_main_existence (f i))) := by
    rw [coeff_complex_height_bound, Height.logHeight_smul_eq_logHeight _ hc']
    exact (hPL F).2.2.2.2 _ _ hx0
  have e2 : ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, Real.log (⨆ i, w.norm (P'.gen_element_of_index_schanuel_main_existence (f i))) ≤ ∑ᶠ w, def_index_map F P' w +
      ∑ᶠ w, discr_log_bound_height_bound_monomial_system F P' w + a * ∑ᶠ w, lambda_slope F P' w +
        2 * finrank ℚ F * Real.log ((∏ i, bounded_integral_matrix i : ℕ+) : ℕ) := by
    rw [← (hPL F).2.2.2.1 (∏ i, bounded_integral_matrix i), ← tsum_add_linear_combination (a : ℝ) hsK h_pow hsA hsN]
    exact finsum_le_finsum (log_sup_norm_finite_support hPL fun i => P'.gen_element_of_index_schanuel_main_existence (f i))
      (linear_combination_finite_support _ hsK h_pow hsA hsN) pos_log_bound
  obtain ⟨h_top_val_bound, bdd_above_witness⟩ := hB F P' c theta_in_nonunits hc
  let T : Finset (valuation_subring_data_reduced_basis_valuation F) :=
    Finset.univ.image Sum.inl ∪ h_top_val_bound.toFinset.image fun v => Sum.inr (FinitePlace.mk v)
  have h_degree_le_n : ∑ w ∈ T, w.cone_height = ∑ v ∈ h_top_val_bound.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨v, -, h⟩ := Finset.mem_image.1 h2
        exact Sum.inr_ne_inl h),
      Finset.sum_eq_zero (fun w hw => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hw
        rfl),
      zero_add, Finset.sum_image fun v _ v' _ h => FinitePlace.mk_eq_iff.1 (Sum.inr_injective h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    change Real.log (Ideal.absNorm (FinitePlace.mk v).maximalIdeal.asIdeal) = _
    rw [FinitePlace.maximalIdeal_mk]
  have htc : V.normalized_height_sum D y =
      (∑ v ∈ h_top_val_bound.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank k F := by
    rw [V_structure.normalized_height_sum, hyc]
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ h_top_val_bound
  have h_discr_bound_2 : ∀ w, discr_log_bound_height_bound_monomial_system F P' w ≤ (T : Set (valuation_subring_data_reduced_basis_valuation F)).indicator (discr_log_bound_height_bound_monomial_system F P') w +
      Real.log (w.bound dyadic_lattice_vanishing) := by
    intro w
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hw)]
      linarith [log_bound_nonneg_log_bound_finite_support hPL w dyadic_lattice_vanishing]
    · rw [Set.indicator_of_notMem (fun h => hw (Finset.mem_coe.1 h)), zero_add]
      rcases w with w | w
      · exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))) hw
      · refine bdd_above_witness w fun h_main_bound_4 => hw (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨w.maximalIdeal, h_top_val_bound.mem_toFinset.2 h_main_bound_4, ?_⟩))
        rw [FinitePlace.mk_maximalIdeal]
  have h_sym_in_implies : (Function.support ((T : Set (valuation_subring_data_reduced_basis_valuation F)).indicator (discr_log_bound_height_bound_monomial_system F P'))).Finite :=
    T.finite_toSet.subset Set.support_indicator_subset
  have log_bound_finite_support_3 := log_bound_finite_support hPL (F := F) dyadic_lattice_vanishing
  have eval_one_neg_three_sum_twelve : ∑ᶠ w, discr_log_bound_height_bound_monomial_system F P' w ≤ ∑ w ∈ T, discr_log_bound_height_bound_monomial_system F P' w + 2 * finrank ℚ F * Real.log (dyadic_lattice_vanishing : ℕ) := by
    rw [← (hPL F).2.2.2.1 dyadic_lattice_vanishing, ← finsum_mem_coe_finset, finsum_mem_def,
      ← finsum_add_distrib h_sym_in_implies log_bound_finite_support_3]
    exact finsum_le_finsum h_pow ((h_sym_in_implies.union log_bound_finite_support_3).subset (Function.support_add _ _)) h_discr_bound_2
  have eval_one_plus_three_sum_twelve : (∑ᶠ w, def_index_map F P' w) / finrank k F + (∑ w ∈ T, discr_log_bound_height_bound_monomial_system F P' w - ∑ w ∈ T, w.cone_height) /
      finrank k F ≤ discriminant_ratio_log k F + ε * ((∑ᶠ w, lambda_slope F P' w) / finrank k F) + C₁ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort T]
    exact hC₁ F hr P' prime_lift T fun _ => 0
  have eval_zero_neg_poly_eq_t_minus_three_sq : (∑ᶠ w, lambda_slope F P' w) / finrank k F ≤ Height.logHeight y / finrank k F + symmetric_block_matrix_construction := by
    have h := (abs_le.1 (hH F P' h_height_bound_20).2).2
    unfold real_valued_invariant.log_height_with_one at h
    rw [hyc, Height.logHeight_smul_eq_logHeight _ hc]
    linarith
  unfold discriminant_ratio_log at eval_one_plus_three_sum_twelve
  rw [htc, e1, ← h_degree_le_n]
  have key : (∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, Real.log (⨆ i, w.norm (P'.gen_element_of_index_schanuel_main_existence (f i)))) / finrank k F ≤
      (∑ᶠ w, def_index_map F P' w) / finrank k F + (∑ w ∈ T, discr_log_bound_height_bound_monomial_system F P' w) / finrank k F +
        a * ((∑ᶠ w, lambda_slope F P' w) / finrank k F) + 2 * finrank ℚ k *
          (Real.log ((∏ i, bounded_integral_matrix i : ℕ+) : ℕ) + Real.log (dyadic_lattice_vanishing : ℕ)) := by
    rw [div_le_iff₀ finrank_pos_3, add_mul, add_mul, add_mul, div_mul_cancel₀ _ finrank_pos_3.ne',
      div_mul_cancel₀ _ finrank_pos_3.ne', mul_assoc (a : ℝ), div_mul_cancel₀ _ finrank_pos_3.ne']
    rw [const_in_ideal] at e2 eval_one_neg_three_sum_twelve
    nlinarith
  have eval_zero_neg_poly_eq_three_t_minus_one_sq : (a + ε) * ((∑ᶠ w, lambda_slope F P' w) / finrank k F) ≤
      (a + ε) * (Height.logHeight y / finrank k F) + (a + ε) * symmetric_block_matrix_construction := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left eval_zero_neg_poly_eq_t_minus_three_sq (by positivity)
  rw [sub_div] at eval_one_plus_three_sum_twelve
  linarith

end bounded_height_framework.distance_completeness
