module
public import Proofs.atlas_covering_extension
public import Proofs.logarithmic_height_bound
public import Proofs.poly_height_finiteness
public import Proofs.algebraic_independent_scaling
public import Proofs.place_norm_height_bound
public import Proofs.character_counting_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

private theorem vanishing_order_monotone {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem exists_common_upper_bound_nat {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩

private theorem log_exp_product_bound (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

private theorem regular_function_at_point {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {D : V.divisor_data} {U : V.X.affineOpens}
    {f : V.K} (hf : D.ratio_regular_on_affine U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.singular_locus) : regular_and_invertible x f := by
  have hu : regular_and_invertible x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.divisor_eqn_nonzero x)] at h

private theorem finite_place_support_finite_log_height_degree_scaling (hL : main_hypotheses_bundle_main_approximation_theorem) {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, regular_and_invertible P.pt (f i))
    (c : valuation_subring_data_reduced_basis_valuation F → Fin (q + 1)) : (fun w : valuation_subring_data_reduced_basis_valuation F => -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.evaluation_nonzero_iff_valuation).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]

theorem inverse_bounded (hL : main_hypotheses_bundle_main_approximation_theorem) (h_extra_46 : property_existence) (h_growth_conditions : ampleness_implies_effective_property) (h_dual_derivations : dual_basis_prop)
    (kahler_diff_rank : module_rank_equals_dimension) (height_with_unity_prepended : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (h_adjoin_norm_bound : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) (log_bounded : log_bounded_on_divisor_complement)
    (h_intro_72 : proper_closed_generic_point_regularity) {G₀ : ℕ → ℕ} (h_dichotomy_2 : simplified_dichotomy G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : generalized_height_inequality_with_error e err) (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K A : V.divisor_data) (p : ℕ)
    (D : Fin p → V.divisor_data) (hK : K.weight_function_structure) (hA : A.adjoin_is_algebraic_valuation_implication_chain_2) (hD : ∀ i, (D i).stalk_condition_at_closed_points) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (def_index_map lambda_slope : V.real_valued_invariant) (discr_log_bound_height_bound_monomial_system : Fin p → V.real_valued_invariant), K.bounded_height_function def_index_map → A.bounded_height_function lambda_slope →
        (∀ i, (D i).bounded_height_function (discr_log_bound_height_bound_monomial_system i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.pointed_stalk_hom F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (j : T → Fin p),
            def_index_map.log_height_with_one P + (∑ w : T, (discr_log_bound_height_bound_monomial_system (j w) F P w - w.1.cone_height)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * lambda_slope.log_height_with_one P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := h_growth_conditions k V A hA
  let divisor_data_map : Option (Option (Fin p)) → V.divisor_data := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, kernel_nonzero, heq⟩ := h_extra_46 k V (Option (Option (Fin p))) divisor_data_map
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_algebraic_independent_scaling kahler_diff_rank h_dual_derivations height_with_unity_prepended K hK 𝒜.τ 𝒜.independent
  choose sz log_height_upper_bound_height_bounds_and_monotonicity using (h_dual_derivations k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := exists_common_upper_bound_nat
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have h_size_param : 𝒜.has_nat_size g := ⟨by omega, fun i j => vanishing_order_monotone (hgb (.inl (i, j))) (log_height_upper_bound_height_bounds_and_monotonicity _)⟩
  have phi_comp_i_eq_s : bounded_dependence_with_constant g 𝒜.τ φ := vanishing_order_monotone (by omega) (log_height_upper_bound_height_bounds_and_monotonicity φ)
  have bilinear_form_sub_left : ∀ o i, bounded_dependence_with_constant g 𝒜.τ (f o i) := fun o i => vanishing_order_monotone (hgb (.inr (.inl (o, i)))) (log_height_upper_bound_height_bounds_and_monotonicity _)
  have bounded_dependence_14 : ∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l) := fun l => vanishing_order_monotone (hgb (.inr (.inr l))) (log_height_upper_bound_height_bounds_and_monotonicity _)
  have filter_eval_clear_denominator : m ≤ g := by omega
  have inv_g_le_eps : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, morphism_evaluation_at_points, h_bound_41⟩ := tower_existence_from_integer h_intro_72 𝒜 kernel_nonzero (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) divisor_data_map
  refine ⟨Z, morphism_evaluation_at_points, fun def_index_map lambda_slope discr_log_bound_height_bound_monomial_system h_main_goal inverse_in_a_prime h_log_d_le_e => ?_⟩
  let N : ℕ+ := nat_factorial (G₀ g)
  obtain ⟨noetherian_operators_existence, noetherian_factorization⟩ := uniform_log_bound_for_sheaf_data hL log_bounded 𝒜 K def_index_map (f none) h_main_goal (hf none) N
  obtain ⟨approximation_height_bounds, h_norm_convergence⟩ := uniform_log_bound_for_sheaf_data hL log_bounded 𝒜 A lambda_slope (f (some none)) inverse_in_a_prime (hf (some none)) N
  choose number_field_height_bounds_2 h_nonneg_product_9 using fun i => uniform_log_bound_for_sheaf_data hL log_bounded 𝒜 (D i) (discr_log_bound_height_bound_monomial_system i) (f (some (some i))) (h_log_d_le_e i)
    (hf (some (some i))) N
  obtain ⟨N'', big_ineq_result⟩ := bigeo_main_inequality hL h_adjoin_norm_bound 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let efficient_domain_existence : ℕ+ := noetherian_operators_existence * approximation_height_bounds * ∏ i, number_field_height_bounds_2 i
  have h_log_le_linear : noetherian_operators_existence ∣ efficient_domain_existence := dvd_mul_of_dvd_left (dvd_mul_right noetherian_operators_existence approximation_height_bounds) _
  have h_val_nonneg : approximation_height_bounds ∣ efficient_domain_existence := dvd_mul_of_dvd_left (dvd_mul_left approximation_height_bounds noetherian_operators_existence) _
  have h_finrank_pos : ∀ i, number_field_height_bounds_2 i ∣ efficient_domain_existence := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (efficient_domain_existence : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P h_poly_cond_2 hE T j => ?_⟩
  obtain ⟨cubic_diophantine_bound_for_helper_fn, hunit, hsupp, h_aux_2⟩ := h_bound_41 F P h_poly_cond_2
  have h_resolve_left := (h_dichotomy_2 g k V q s 𝒜 h_size_param F P cubic_diophantine_bound_for_helper_fn).resolve_left
    (h_aux_2 _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => exists_cover_index 𝒜 P ⟨0, cubic_diophantine_bound_for_helper_fn 0⟩ w
  have hypothesis_name : ∀ (w : valuation_subring_data_reduced_basis_valuation F) j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t (c w) j)) ≤ w.bound N := fun w => h_resolve_left w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ h_size_param hφ phi_comp_i_eq_s
    (fun i => ⟨hf none i, bilinear_form_sub_left none i⟩) hσ filter_eval_clear_denominator bounded_dependence_14 (fun i => ⟨hf (some none) i, bilinear_form_sub_left (some none) i⟩) F P cubic_diophantine_bound_for_helper_fn).resolve_left
    (h_aux_2 _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), bilinear_form_sub_left _ _⟩)
  obtain ⟨h_lattice_le_t, h_u_exists⟩ : ∃ u : valuation_subring_data_reduced_basis_valuation F → ℝ, ∀ w (h : w ∈ T), u w = discr_log_bound_height_bound_monomial_system (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then discr_log_bound_height_bound_monomial_system (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨param_power, h_exists_24⟩ : ∃ u : valuation_subring_data_reduced_basis_valuation F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have h_sum_eq_20 : ∑ w : T, (discr_log_bound_height_bound_monomial_system (j w) F P w - w.1.cone_height) = ∑ w ∈ T, (h_lattice_le_t w - w.cone_height) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [h_u_exists w w.2]
  have h_log_norm_sum_eq : ∑ w : T, (-Real.log (w.1.norm (P.gen_element_of_index_schanuel_main_existence (f (some (some (j w))) (c w)))) - w.1.cone_height) =
      ∑ w ∈ T, (param_power w - w.cone_height) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [h_exists_24 w w.2]
  have log_approx_bound : ∀ w : valuation_subring_data_reduced_basis_valuation F, |def_index_map F P w - -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f none (c w))))| ≤ Real.log (w.bound efficient_domain_existence) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (noetherian_factorization F P w (c w) (hc w).1 (hsupp none) (hypothesis_name w)).trans (log_exp_product_bound hL w h_log_le_linear)
  have prod_in_weight_submodule : ∀ w : valuation_subring_data_reduced_basis_valuation F, |lambda_slope F P w - -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f (some none) (c w))))| ≤
      Real.log (w.bound efficient_domain_existence) := fun w => by
    rw [sub_neg_eq_add]
    exact (h_norm_convergence F P w (c w) (hc w).1 (hsupp (some none)) (hypothesis_name w)).trans (log_exp_product_bound hL w h_val_nonneg)
  have h_param_power_bound : ∀ w ∈ T, h_lattice_le_t w ≤ param_power w + Real.log (w.bound efficient_domain_existence) := fun w hw => by
    rw [h_u_exists w hw, h_exists_24 w hw]
    have h₁ := (le_abs_self _).trans
      (h_nonneg_product_9 (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (hypothesis_name w))
    have h₂ := log_exp_product_bound hL w (h_finrank_pos (j ⟨w, hw⟩))
    linarith
  have hfK := finite_place_support_finite_log_height_degree_scaling hL P (f none)
    (fun i => regular_function_at_point (hf none i) (cubic_diophantine_bound_for_helper_fn i) (hsupp none)) c
  have ideal_restriction_norm_bound := big_ineq_result F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) hypothesis_name
  have hest := counting_estimate_main hL efficient_domain_existence N'' (fun w => def_index_map F P w) (fun w => lambda_slope F P w)
    (fun w => -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f none (c w)))))
    (fun w => -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f (some none) (c w))))) h_lattice_le_t param_power T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 inv_g_le_eps hfK ideal_restriction_norm_bound.1 log_approx_bound prod_in_weight_submodule h_param_power_bound
    (by rw [← h_log_norm_sum_eq]; exact hineq) ideal_restriction_norm_bound.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have total_coeff_degree : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [h_sum_eq_20] at ⊢
  unfold real_valued_invariant.log_height_with_one
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [total_coeff_degree] at hest
  linarith [hest]

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
