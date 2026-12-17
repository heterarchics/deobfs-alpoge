module
public import Proofs.ideal_sheaf_log_bound
public import Proofs.atlas_covering_extension
public import Proofs.logarithmic_height_bound
public import Proofs.poly_height_finiteness
public import Proofs.algebraic_independent_scaling
public import Proofs.place_norm_height_bound
public import Proofs.character_counting_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.lift_implies_pair_of_implications
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum
open bounded_height_framework.distance_completeness.height_norm_convergence_estimate (tower_existence_from_integer bigeo_main_inequality counting_estimate_main exists_cover_index exists_algebraic_independent_scaling)

theorem regular_function_at_point {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {D : V.divisor_data} {U : V.X.affineOpens}
    {f : V.K} (hf : D.ratio_regular_on_affine U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.singular_locus) : regular_and_invertible x f := by
  have hu : regular_and_invertible x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.divisor_eqn_nonzero x)] at h

theorem finite_place_support_finite_log_height_degree_scaling (hL : main_hypotheses_bundle_main_approximation_theorem) {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, regular_and_invertible P.pt (f i))
    (c : valuation_subring_data_reduced_basis_valuation F → Fin (q + 1)) : (fun w : valuation_subring_data_reduced_basis_valuation F ↦ -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i ↦ ((hL F).2.2.1 _ ((P.evaluation_nonzero_iff_valuation).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ ↦ hw ?_⟩
  simp [h₁]

theorem inverse_bounded (hL : main_hypotheses_bundle_main_approximation_theorem) (h_extra_46 : property_existence) (h_growth_conditions : ampleness_implies_effective_property) (h_dual_derivations : dual_basis_prop)
    (kahler_diff_rank : module_rank_equals_dimension) (height_with_unity_prepended : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (h_adjoin_norm_bound : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) (log_bounded : distance_completeness.log_bounded_on_divisor_complement)
    (h_intro_72 : proper_closed_generic_point_regularity) (symplectic_faithful : ideal_sheaf_finite_support_statement) (h_log_bounded : geometric_height_bound_statements.log_bounded_on_divisor_complement) {G₀ : ℕ → ℕ}
    (h_dichotomy_2 : simplified_dichotomy G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (hAB : geometric_height_bound_statements.generalized_height_inequality_with_error e err)
    (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K A : V.divisor_data) (p : ℕ)
    (Y W : Fin p → V.X.IdealSheafData) (c : Fin p → ℚ≥0) (hK : K.weight_function_structure) (hA : A.adjoin_is_algebraic_valuation_implication_chain_2)
    (hYW : ∀ i, manin_condition_with_exponent (Y i) (c i) (W i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (def_index_map lambda_slope : V.real_valued_invariant) (box_nat lift_p_exists : Fin p → V.real_valued_invariant), K.bounded_height_function def_index_map → A.bounded_height_function lambda_slope →
        (∀ i, bounded_height_function (Y i) (box_nat i)) → (∀ i, bounded_height_function (W i) (lift_p_exists i)) → ∃ C : ℝ,
          ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ Z →
            e g (finrank ℚ F) ∈ E → ∀ (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (j : T → Fin p),
              def_index_map.log_height_with_one P + (∑ w : T, ((c (j w) : ℝ) * box_nat (j w) F P w - lift_p_exists (j w) F P w - w.1.cone_height)) /
                  finrank k F ≤
                err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * lambda_slope.log_height_with_one P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := h_growth_conditions k V A hA
  let divisor_data_map : Bool → V.divisor_data := fun b ↦ cond b A K
  obtain ⟨q, s, 𝒜, kernel_nonzero, heq⟩ := h_extra_46 k V Bool divisor_data_map
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_algebraic_independent_scaling kahler_diff_rank h_dual_derivations height_with_unity_prepended K hK 𝒜.τ 𝒜.independent
  choose sz log_height_upper_bound_height_bounds_and_monotonicity using (h_dual_derivations k V 𝒜.τ 𝒜.independent).1
  let I : Fin p ⊕ Fin p → V.X.IdealSheafData := Sum.elim Y W
  choose reversed_quartic_poly_t hI hI0 deriv_realization using fun o ↦ bounded_basis_existence symplectic_faithful 𝒜 (I o)
  obtain ⟨n₀, hn₀⟩ := exists_upper_bound_finite_nat reversed_quartic_poly_t
  obtain ⟨g₁, hg₁⟩ := exists_upper_bound_finite_nat fun x : Fin (q + 1) × Fin s ↦ sz (𝒜.t x.1 x.2)
  obtain ⟨g₂, hg₂⟩ := exists_upper_bound_finite_nat fun x : Bool × Fin (q + 1) ↦ sz (f x.1 x.2)
  obtain ⟨g₃, hg₃⟩ := exists_upper_bound_finite_nat fun l : Fin (V.dim + 1) ↦ sz (σ l)
  obtain ⟨g₄, hg₄⟩ := exists_upper_bound_finite_nat fun x : (Fin p ⊕ Fin p) × Fin (q + 1) × Fin n₀ ↦ sz (hI x.1 x.2.1 x.2.2)
  obtain ⟨upper_bound_3, h_upper_bound_9⟩ := exists_upper_bound_finite_nat fun i : Fin p ↦ (c i).num + (c i).den
  obtain ⟨M₀, h_continuous_bound⟩ := exists_upper_bound_finite_nat fun i : Fin p ↦ ⌈((c i : ℚ≥0) : ℝ)⌉₊
  set g : ℕ := g₁ + g₂ + g₃ + g₄ + upper_bound_3 + q + s + m + sz φ + ⌈1 / ε⌉₊ + n₀ + 1 with hg
  have h_size_param : 𝒜.has_nat_size g := ⟨by omega, fun i j ↦ evaluation_divisibility_monotone (by have : sz (𝒜.t i j) ≤ g₁ := hg₁ (i, j); omega) (log_height_upper_bound_height_bounds_and_monotonicity _)⟩
  have phi_comp_i_eq_s : bounded_dependence_with_constant g 𝒜.τ φ := evaluation_divisibility_monotone (by omega) (log_height_upper_bound_height_bounds_and_monotonicity φ)
  have bilinear_form_sub_left : ∀ b i, bounded_dependence_with_constant g 𝒜.τ (f b i) := fun b i ↦ evaluation_divisibility_monotone (by have : sz (f b i) ≤ g₂ := hg₂ (b, i); omega) (log_height_upper_bound_height_bounds_and_monotonicity _)
  have bounded_dependence_14 : ∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l) := fun l ↦ evaluation_divisibility_monotone (by have := hg₃ l; omega) (log_height_upper_bound_height_bounds_and_monotonicity _)
  have filter_eval_clear_denominator : m ≤ g := by omega
  have inv_g_le_eps : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  let H : (Fin p ⊕ Fin p) → Fin (q + 1) → Fin g → V.K := fun o a l ↦ hI o a l
  have key_application : ∀ o a, generates_ideal_on_affine_open (I o) (𝒜.U a) (H o a) := fun o a ↦
    deriv_realization o a g (by have := hn₀ o; omega)
  have hHs : ∀ o a l, bounded_dependence_with_constant g 𝒜.τ (H o a l) := by
    intro o a l
    by_cases hl : (l : ℕ) < n₀
    · exact evaluation_divisibility_monotone (by have : sz (H o a l) ≤ g₄ := hg₄ (o, a, ⟨l, hl⟩); omega) (log_height_upper_bound_height_bounds_and_monotonicity _)
    · have h0 : H o a l = 0 := hI0 o a l (by have := hn₀ o; omega)
      rw [h0]
      exact divisibility_at_zero_divisibility_degree_wronskian_bound _ (by omega)
  have hcg : ∀ i, (c i).num + (c i).den ≤ g := fun i ↦ by have := h_upper_bound_9 i; omega
  have hcM : ∀ i, ((c i : ℚ≥0) : ℝ) ≤ M₀ := fun i ↦
    (Nat.le_ceil _).trans (by exact_mod_cast h_continuous_bound i)
  refine ⟨g, fun E ↦ ?_⟩
  obtain ⟨Z₁, finite_reindex_prop, tower_exists⟩ := tower_existence_from_integer h_intro_72 𝒜 kernel_nonzero (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) divisor_data_map
  have h_card_bound_14 : ∀ o, (I o).support ≠ ⊤ := by
    rintro (i | i)
    · exact (symplectic_faithful k V (Y i)).1 (hYW i).1
    · exact (symplectic_faithful k V (W i)).1 (hYW i).2.1
  let closeds_map : Option (Fin p ⊕ Fin p) → Closeds V.X := fun o ↦ o.elim Z₁ fun o' ↦ (I o').support
  obtain ⟨Z, morphism_evaluation_at_points, h_le_to_nat⟩ := (h_intro_72 k V).2.2 _ closeds_map (by rintro (_ | o); exacts [finite_reindex_prop, h_card_bound_14 o])
  refine ⟨Z, morphism_evaluation_at_points, fun def_index_map lambda_slope box_nat lift_p_exists h_main_goal inverse_in_a_prime h_extra_bound_2 h_2l_le_w ↦ ?_⟩
  let N : ℕ+ := nat_factorial (G₀ g)
  obtain ⟨noetherian_operators_existence, noetherian_factorization⟩ := height_norm_convergence_estimate.uniform_log_bound_for_sheaf_data hL log_bounded 𝒜 K def_index_map (f false) h_main_goal (hf false) N
  obtain ⟨approximation_height_bounds, h_norm_convergence⟩ := height_norm_convergence_estimate.uniform_log_bound_for_sheaf_data hL log_bounded 𝒜 A lambda_slope (f true) inverse_in_a_prime (hf true) N
  let reversed_linear_poly_t : Fin p ⊕ Fin p → V.real_valued_invariant := Sum.elim box_nat lift_p_exists
  have h_reversed_linear_poly : ∀ o, bounded_height_function (I o) (reversed_linear_poly_t o) := by
    rintro (i | i)
    exacts [h_extra_bound_2 i, h_2l_le_w i]
  choose nonsingular_jacobian_condition h_jacobian_bound using fun o ↦ uniform_log_bound_for_sheaf_data hL h_log_bounded 𝒜 (I o) (reversed_linear_poly_t o) (H o) (h_reversed_linear_poly o) (key_application o) N
  obtain ⟨N'', big_ineq_result⟩ := bigeo_main_inequality hL h_adjoin_norm_bound 𝒜 A (f true) (hf true) m (σ 0) (hσ.2.2.1 0) N
  let efficient_domain_existence : ℕ+ := noetherian_operators_existence * approximation_height_bounds * ∏ o, nonsingular_jacobian_condition o
  let NT : ℕ+ := efficient_domain_existence ^ (M₀ + 1)
  have h_log_le_linear : noetherian_operators_existence ∣ efficient_domain_existence := dvd_mul_of_dvd_left (dvd_mul_right noetherian_operators_existence approximation_height_bounds) _
  have h_val_nonneg : approximation_height_bounds ∣ efficient_domain_existence := dvd_mul_of_dvd_left (dvd_mul_left approximation_height_bounds noetherian_operators_existence) _
  have h_d_in_ideal : ∀ o, nonsingular_jacobian_condition o ∣ efficient_domain_existence := fun o ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ o)) _
  have h_moller : efficient_domain_existence ∣ NT := dvd_pow_self efficient_domain_existence (Nat.succ_ne_zero M₀)
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (NT : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P h_poly_cond_2 hE T j ↦ ?_⟩
  have hoff : ∀ o, P.pt ∉ (closeds_map o : Set V.X) := fun o h ↦ h_poly_cond_2 (h_le_to_nat o h)
  obtain ⟨cubic_diophantine_bound_for_helper_fn, hunit, hsupp, h_aux_2⟩ := tower_exists F P (hoff none)
  have h_not_in_support_4 : ∀ o, P.pt ∉ (I o).support := fun o ↦ hoff (some o)
  have h_resolve_left := (h_dichotomy_2 g k V q s 𝒜 h_size_param F P cubic_diophantine_bound_for_helper_fn).resolve_left
    (h_aux_2 _ (Finset.mem_insert_self _ _))
  choose b hb using fun w ↦ exists_cover_index 𝒜 P ⟨0, cubic_diophantine_bound_for_helper_fn 0⟩ w
  have hypothesis_name : ∀ (w : valuation_subring_data_reduced_basis_valuation F) l, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t (b w) l)) ≤ w.bound N := fun w ↦ h_resolve_left w (b w) (hb w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f false) (f true) m σ h_size_param hφ phi_comp_i_eq_s
    (fun i ↦ ⟨hf false i, bilinear_form_sub_left false i⟩) hσ filter_eval_clear_denominator bounded_dependence_14 (fun i ↦ ⟨hf true i, bilinear_form_sub_left true i⟩) F P cubic_diophantine_bound_for_helper_fn).resolve_left
    (h_aux_2 _ (Finset.mem_insert_of_mem hE))) b T (fun w ↦ Y (j w)) (fun w ↦ W (j w)) (fun w ↦ c (j w))
    (fun w ↦ H (.inl (j w)) (b w)) (fun w ↦ H (.inr (j w)) (b w)) hb
    (fun w ↦ ⟨hYW (j w), hcg (j w), key_application (.inl (j w)) (b w), key_application (.inr (j w)) (b w),
      fun i ↦ ⟨hHs _ _ i, hHs _ _ i⟩⟩)
  obtain ⟨h_lattice_le_t, h_u_exists⟩ : ∃ u : valuation_subring_data_reduced_basis_valuation F → ℝ, ∀ w (h : w ∈ T),
      u w = (c (j ⟨w, h⟩) : ℝ) * box_nat (j ⟨w, h⟩) F P w - lift_p_exists (j ⟨w, h⟩) F P w :=
    ⟨fun w ↦ if h : w ∈ T then (c (j ⟨w, h⟩) : ℝ) * box_nat (j ⟨w, h⟩) F P w - lift_p_exists (j ⟨w, h⟩) F P w else 0,
      fun w h ↦ by simp [h]⟩
  obtain ⟨param_power, h_exists_24⟩ : ∃ u : valuation_subring_data_reduced_basis_valuation F → ℝ, ∀ w (h : w ∈ T),
      u w = -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.gen_element_of_index_schanuel_main_existence (H (.inl (j ⟨w, h⟩)) (b w) i))) +
        Real.log (⨆ i, w.norm (P.gen_element_of_index_schanuel_main_existence (H (.inr (j ⟨w, h⟩)) (b w) i))) :=
    ⟨fun w ↦ if h : w ∈ T then
        -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.gen_element_of_index_schanuel_main_existence (H (.inl (j ⟨w, h⟩)) (b w) i))) +
          Real.log (⨆ i, w.norm (P.gen_element_of_index_schanuel_main_existence (H (.inr (j ⟨w, h⟩)) (b w) i))) else 0,
      fun w h ↦ by simp [h]⟩
  have h_sum_eq_20 : ∑ w : T, ((c (j w) : ℝ) * box_nat (j w) F P w - lift_p_exists (j w) F P w - w.1.cone_height) =
      ∑ w ∈ T, (h_lattice_le_t w - w.cone_height) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [h_u_exists w w.2]
  have h_log_norm_sum_eq : ∑ w : T, (-(c (j w) : ℝ) * Real.log (⨆ i, w.1.norm (P.gen_element_of_index_schanuel_main_existence (H (.inl (j w)) (b w) i))) +
        Real.log (⨆ i, w.1.norm (P.gen_element_of_index_schanuel_main_existence (H (.inr (j w)) (b w) i))) - w.1.cone_height) =
      ∑ w ∈ T, (param_power w - w.cone_height) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [h_exists_24 w w.2]
  have log_bound_nonneg : ∀ w : valuation_subring_data_reduced_basis_valuation F, 0 ≤ Real.log (w.bound efficient_domain_existence) := fun w ↦ Real.log_nonneg ((hL F).2.1 w efficient_domain_existence 1).1
  have h_meet_step : ∀ w : valuation_subring_data_reduced_basis_valuation F, ((M₀ : ℝ) + 1) * Real.log (w.bound efficient_domain_existence) = Real.log (w.bound NT) := fun w ↦ by
    rw [log_bound_pow hL w efficient_domain_existence (M₀ + 1)]
    push_cast
    ring
  have log_approx_bound : ∀ w : valuation_subring_data_reduced_basis_valuation F, |def_index_map F P w - -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f false (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((noetherian_factorization F P w (b w) (hb w).1 (hsupp false) (hypothesis_name w)).trans (log_bound_monotone_in_divisor hL w h_log_le_linear)).trans
        (log_bound_monotone_in_divisor hL w h_moller)
  have prod_in_weight_submodule : ∀ w : valuation_subring_data_reduced_basis_valuation F, |lambda_slope F P w - -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f true (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((h_norm_convergence F P w (b w) (hb w).1 (hsupp true) (hypothesis_name w)).trans (log_bound_monotone_in_divisor hL w h_val_nonneg)).trans
        (log_bound_monotone_in_divisor hL w h_moller)
  have h_param_power_bound : ∀ w ∈ T, h_lattice_le_t w ≤ param_power w + Real.log (w.bound NT) := fun w hw ↦ by
    rw [h_u_exists w hw, h_exists_24 w hw, ← h_meet_step w]
    set i := j ⟨w, hw⟩
    have hY : |box_nat i F P w + Real.log (⨆ l, w.norm (P.gen_element_of_index_schanuel_main_existence (H (.inl i) (b w) l)))| ≤ Real.log (w.bound (nonsingular_jacobian_condition (.inl i))) :=
      h_jacobian_bound (.inl i) F P w (b w) (hb w).1 (h_not_in_support_4 (.inl i)) (hypothesis_name w)
    have hW : |lift_p_exists i F P w + Real.log (⨆ l, w.norm (P.gen_element_of_index_schanuel_main_existence (H (.inr i) (b w) l)))| ≤ Real.log (w.bound (nonsingular_jacobian_condition (.inr i))) :=
      h_jacobian_bound (.inr i) F P w (b w) (hb w).1 (h_not_in_support_4 (.inr i)) (hypothesis_name w)
    have hY' := (le_abs_self _).trans (hY.trans (log_bound_monotone_in_divisor hL w (h_d_in_ideal (.inl i))))
    have hW' := (neg_le_abs _).trans (hW.trans (log_bound_monotone_in_divisor hL w (h_d_in_ideal (.inr i))))
    have hc0 : (0 : ℝ) ≤ c i := by positivity
    have linear_bound_3 := mul_le_mul_of_nonneg_left hY' hc0
    have hcM' : (c i : ℝ) * Real.log (w.bound efficient_domain_existence) ≤ M₀ * Real.log (w.bound efficient_domain_existence) :=
      mul_le_mul_of_nonneg_right (hcM i) (log_bound_nonneg w)
    nlinarith
  have hfK := finite_place_support_finite_log_height_degree_scaling hL P (f false)
    (fun i ↦ regular_function_at_point (hf false i) (cubic_diophantine_bound_for_helper_fn i) (hsupp false)) b
  have ideal_restriction_norm_bound := big_ineq_result F P b (fun w ↦ (hb w).1) (hsupp true) (hunit _ (Finset.mem_singleton_self _)) hypothesis_name
  have hest := counting_estimate_main hL NT N'' (fun w ↦ def_index_map F P w) (fun w ↦ lambda_slope F P w)
    (fun w ↦ -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f false (b w)))))
    (fun w ↦ -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (f true (b w))))) h_lattice_le_t param_power T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 inv_g_le_eps hfK ideal_restriction_norm_bound.1 log_approx_bound prod_in_weight_submodule h_param_power_bound
    (by rw [← h_log_norm_sum_eq]; exact hineq) ideal_restriction_norm_bound.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have total_coeff_degree : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [h_sum_eq_20]
  unfold real_valued_invariant.log_height_with_one
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [total_coeff_degree] at hest
  linarith [hest]

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.lift_implies_pair_of_implications
