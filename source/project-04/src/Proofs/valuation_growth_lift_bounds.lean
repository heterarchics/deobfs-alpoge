import Proofs.valuation_pair_construction
import Proofs.field_power_lift_property

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds

theorem valuation_bound_with_iterated_growth (dual : derivation_logarithmic_matrix.existence_dual_derivations) (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3)
    (pole : distance_completeness.geometric_height_bound_statements.valuation_subring_existence_statement) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (main_result_height_bound_roth_theorem_6 : finite_coefficients_bound G)
    (alg : transcendence_height_bounds.derivation_extension_algebraic_approximation_derivation_extension G) (model : derivation_valuation_main.transcendence_basis_existence_derivation_valuation_main G) {g e : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) (hT : height_bound_implication_chain.pair_orthogonality_condition P T) (he : e ≤ g) {f b : P.K}
    (hb : bounded_dependence_with_constant g (P.x ∘ T) b) (main_hypothesis_chain_two_unconditional : b ≠ 0) (O : ValuationSubring P.K) (hO : ∀ q : ℚ, (q : P.K) ∈ O)
    (hfb : f * b ∈ Submodule.span ℚ {a | bounded_dependence_with_constant g (P.x ∘ T) a ∧ a ∈ O}) (hf : f ≠ 0)
    (log_height_division_bound : ∀ O₁, n_residue_valuation_subring P.n O₁ → (∀ a ∈ O, bounded_dependence_with_constant g (P.x ∘ T) a → a ∈ O₁) →
      ∃ u, O₁.valuation f ≤ O₁.valuation (P.determinant_ratio u) ^ e) :
    ∃ u, (∀ l, bounded_dependence_with_constant (G (G (G^[4] g))) (P.x ∘ T) (u l)) ∧ O.valuation f ≤ O.valuation (P.determinant_ratio u) ^ e := by
  classical
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set degree_bound_s := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ degree_bound_s := fun i hi => iterate_monotone_teichmuller_lift_construction_3 hG g hi
  have hgA : degree_bound_s ≤ G degree_bound_s := (hG.lower_tail_sup _).le
  obtain ⟨hn, hM⟩ := pair_size_bound hP
  have hng : g ≤ degree_bound_s := lv 0 (by norm_num)
  set E₀ := pair_to_algebraic_independent_tuple P T hP.2.1
  have h_card_bound_29 : Fintype.card E₀.τ ≤ G (G degree_bound_s) := by
    change Fintype.card (Fin P.n) ≤ _
    rw [Fintype.card_fin]
    exact hn.trans (hng.trans (hgA.trans (hG.lower_tail_sup _).le))
  obtain ⟨h_finite_7, -⟩ := main_result_height_bound_roth_theorem_6 E₀ (G (G degree_bound_s)) h_card_bound_29
  have hypothesis_name : ∀ c, bounded_dependence_with_constant degree_bound_s (P.x ∘ T) (P.x (T c)) ∧ bounded_dependence_with_constant degree_bound_s (P.x ∘ T) (P.x (T c))⁻¹ :=
    fun c => ⟨derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (coordinate_growth_and_inverse f_is_additive hP c).1 (lv 1 (by norm_num)),
      derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (coordinate_growth_and_inverse f_is_additive hP c).2 (lv 2 (by norm_num))⟩
  have h_tau_in_s : ∀ c, P.x (T c) ∈ {a : P.K | bounded_dependence_with_constant (G (G degree_bound_s)) (P.x ∘ T) a} := fun c =>
    derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (hypothesis_name c).1 (hgA.trans (hG.lower_tail_sup _).le)
  have h_analytic_transcendence : P.determinant_ratio (P.x ∘ T) ≠ 0 := by
    rw [denominator_product_formula hT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  obtain ⟨u, h_subset_6, hu0, h_val_bound_5⟩ := valuation_maximizer_exists P O h_finite_7 h_tau_in_s h_analytic_transcendence
  refine ⟨u, h_subset_6, ?_⟩
  rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hu0))), ← map_div₀,
    O.valuation_le_one_iff]
  obtain ⟨O', h_comap_bound⟩ := derivation_valuation_main.gaussian_space_structure.exists_extension_to_algebraic_closure O
  rw [← h_comap_bound]
  have h_equivariant_perm := derivation_valuation_main.gaussian_space_structure.pair_good_condition_yields_transcendence_basis hP
  let E : alg_indep_data_algebraic_independence_bounding := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, h_equivariant_perm.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, h_comap_bound]
    exact hO q
  choose D hD using fun l => derivation_valuation_main.gaussian_space_structure.derivation_extension_to_algebraic_closure_pair_derivation_vandermonde
    (derivation_valuation_main.gaussian_space_structure.pair_derivation P u l)
  have closed_under_d : ∀ l z, bounded_dependence_with_constant (G degree_bound_s) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    derivation_valuation_preservation_transcendence_degree_wronskian_bounds alg h_equivariant_perm O O' h_comap_bound hO (hn.trans (hng.trans hgA))
      (hM.trans (hng.trans hgA))
      (fun m => derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (hP.2.2.1 m) (hng.trans hgA)) _
      (fun a ha => h_val_bound_5 l a ha) (D l) (hD l) z hz
  obtain ⟨ι, hfin, ξ, R, hξ, h_sized, h_witness_67, h_o_exists, h_aux_result_3, h_last_component_23⟩ :=
    model E O' degree_bound_s hQ' h_equivariant_perm (by change Fintype.card (Fin P.n) ≤ _; rw [Fintype.card_fin]; exact hn.trans hng)
  have := Fintype.ofFinite ι
  have triple_sum_card_le : Fintype.card ι = Fintype.card (Fin P.n) := transcendence_degree_well_defined hξ h_equivariant_perm
  let eqv : Fin P.n ≃ ι := (Fintype.equivOfCardEq triple_sum_card_le).symm
  obtain ⟨F, f_eval_ortho, sum_deg_log_bound⟩ := transcendence_basis_derivations_exist dual ext ξ hξ
  have h_intro_84 : ∀ j, (∀ r ∈ R, IsIntegral R (F j r)) ∧
      ∀ z ∈ (Set.univ : Set E.K), bounded_dependence_with_constant degree_bound_s E.y z → IsIntegral R (F j z / z) := fun j =>
    h_last_component_23 (F j) fun k => ⟨if j = k then 1 else 0, by rw [f_eval_ortho]; split_ifs <;> simp⟩
  have h_bounded_dependence_8 : ∀ (a : P.K) (m : ℕ), m ≤ degree_bound_s → bounded_dependence_with_constant m (P.x ∘ T) a → α a ∈ O' → α a ∈ R :=
    fun a m hm ha hmem => h_aux_result_3 _ trivial
      ((derivation_valuation_main.gaussian_space_structure.bounded_dependence_invariant_under_algebra_map _ _ _).2 (derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone ha hm)) hmem
  let derivation_map : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) := fun k => F (eqv k)
  let alg_closure_map : Fin P.n → AlgebraicClosure P.K := fun k => ξ (eqv k)
  have h_sum_sieve : ∀ l z, D l z = ∑ k, D l (alg_closure_map k) / alg_closure_map k * derivation_map k z := fun l z => by
    rw [sum_deg_log_bound (D l) z]
    exact (Equiv.sum_comp eqv fun j => D l (ξ j) / ξ j * F j z).symm
  set X := derivation_wronskian_matrix_transcendence_degree_wronskian_bounds (K := AlgebraicClosure P.K) D alg_closure_map with hX
  have phi_x_integral : X.det ∈ O' := det_mem_valuation_subring_intermediate_field_integral_subalgebra O' X fun k l => by
    simpa [hX, derivation_wronskian_matrix_transcendence_degree_wronskian_bounds] using closed_under_d l (alg_closure_map k) (h_sized (eqv k))
  set vec_val_fin_to_nat_valued := (derivation_wronskian_matrix_transcendence_degree_wronskian_bounds derivation_map (P.x ∘ T)).det with h_g_bound_2
  have h_is_integral_det : IsIntegral R vec_val_fin_to_nat_valued := det_integral_over_subalgebra R _ fun c j =>
    (h_intro_84 (eqv j)).2 _ trivial ((derivation_valuation_main.gaussian_space_structure.bounded_dependence_invariant_under_algebra_map _ _ _).2 (hypothesis_name c).1)
  have hrel : α (P.determinant_ratio (P.x ∘ T) / P.determinant_ratio u) = vec_val_fin_to_nat_valued * X.det := by
    rw [← wronskian_det_ratio u hu0 D hD, wronskian_matrix_multiplication derivation_map D alg_closure_map h_sum_sieve, Matrix.det_mul]
  have hcR : α (f * b) ∈ R := by
    refine Submodule.span_induction (p := fun a _ => α a ∈ R) ?_ ?_ ?_ ?_ hfb
    · exact fun a ha => h_bounded_dependence_8 a g hng ha.1 ((h_comap_bound _).2 ha.2)
    · simp
    · exact fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact R.add_mem h₁ h₂
    · exact fun q _ _ h => by rw [map_rat_smul]; exact R.smul_mem h q
  have h_det_ratio_ne_zero : α (P.determinant_ratio (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 h_analytic_transcendence
  have hb' : α b ≠ 0 := (map_ne_zero _).2 main_hypothesis_chain_two_unconditional
  set ρ := α (f * b) * α (b * P.determinant_ratio (P.x ∘ T) ^ e)⁻¹ * vec_val_fin_to_nat_valued ^ e with hρ
  have h_valuation_7 : ρ ∈ O' := by
    set height_invariance_and_tuple_bounds := b * P.determinant_ratio (P.x ∘ T) ^ e with l_maps_to_zero
    have h_multiplier_ne : height_invariance_and_tuple_bounds ≠ 0 := mul_ne_zero main_hypothesis_chain_two_unconditional (pow_ne_zero _ h_analytic_transcendence)
    have h_vec_val_in_o : vec_val_fin_to_nat_valued ∈ O' := derivation_valuation_main.integral_valuation_subring.integral_element_in_valuation_subring_valuation_transcendence O' R h_o_exists h_is_integral_det
    by_cases hψ : height_invariance_and_tuple_bounds⁻¹ ∈ O
    · exact O'.mul_mem _ _ (O'.mul_mem _ _ (h_o_exists _ hcR) ((h_comap_bound _).2 hψ)) (O'.pow_mem h_vec_val_in_o e)
    have h_mem_or_inv_mem : height_invariance_and_tuple_bounds ∈ O := by
      simpa using (O.mem_or_inv_mem height_invariance_and_tuple_bounds⁻¹).resolve_left hψ
    have h_bounded_dependence_17 : bounded_dependence_with_constant degree_bound_s (P.x ∘ T) height_invariance_and_tuple_bounds := by
      have h := triple_composition_pair_product_bound hG f_is_additive hP he hb
      rw [← denominator_product_formula hT] at h
      exact derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone h (lv 3 (by norm_num))
    have h_sigma_15 : α height_invariance_and_tuple_bounds ∈ R := h_bounded_dependence_8 height_invariance_and_tuple_bounds degree_bound_s le_rfl h_bounded_dependence_17 ((h_comap_bound _).2 h_mem_or_inv_mem)
    have h_bounded_dependence_6 : bounded_dependence_with_constant degree_bound_s E.y (α height_invariance_and_tuple_bounds) := (derivation_valuation_main.gaussian_space_structure.bounded_dependence_invariant_under_algebra_map _ _ _).2 h_bounded_dependence_17
    by_cases hint : IsIntegral R ρ
    · exact derivation_valuation_main.integral_valuation_subring.integral_element_in_valuation_subring_valuation_transcendence O' R h_o_exists hint
    exfalso
    have h_integral_product : α height_invariance_and_tuple_bounds * ρ = α (f * b) * vec_val_fin_to_nat_valued ^ e := by
      have : α height_invariance_and_tuple_bounds ≠ 0 := (map_ne_zero _).2 h_multiplier_ne
      rw [hρ, map_inv₀]
      field_simp
    have h_algebra_map_eq : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      algebraic_over_subalgebra_with_units h_equivariant_perm R fun c => by
        show α (P.x (T c)) ∈ R ∨ (α (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (α (P.x (T c))) with h | h
        · exact Or.inl (h_bounded_dependence_8 _ degree_bound_s le_rfl (hypothesis_name c).1 h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (h_bounded_dependence_8 _ degree_bound_s le_rfl (hypothesis_name c).2 h)
    obtain ⟨O₁, h_pole, h_pole_2, h_pole_condition, hF₁⟩ := pole P.K (AlgebraicClosure P.K) ι P.n (P.x ∘ T) R F
      (α height_invariance_and_tuple_bounds) ρ (composed_map_is_transcendence_basis hP) (gen_is_finite_gen P) inferInstance h_algebra_map_eq h_witness_67
      (fun j => (h_intro_84 j).1) h_sigma_15 ((map_ne_zero _).2 h_multiplier_ne) (fun j => (h_intro_84 j).2 _ trivial h_bounded_dependence_6)
      (h_integral_product ▸ (isIntegral_algebraMap (x := (⟨_, hcR⟩ : R))).mul (h_is_integral_det.pow e)) hint
    obtain ⟨u', hu'⟩ := log_height_division_bound _ h_pole fun a ha h => h_pole_2 _ (h_bounded_dependence_8 a g hng h ((h_comap_bound _).2 ha))
    have j_squared_eq_neg_one : P.determinant_ratio u' ^ e ≠ 0 := fun h0 => by
      rw [← map_pow, h0, map_zero, le_zero_iff, Valuation.zero_iff] at hu'
      exact hf hu'
    rw [← map_pow, ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 j_squared_eq_neg_one)), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap] at hu'
    have det_wronskian_in_o1 : (derivation_wronskian_matrix_transcendence_degree_wronskian_bounds derivation_map u').det ∈ O₁ := det_mem_valuation_subring_intermediate_field_integral_subalgebra O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have prod_alpha_eq_inv : ∏ c, α (P.x (T c)) = (α (P.determinant_ratio (P.x ∘ T)))⁻¹ := by
      rw [denominator_product_formula hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀, inv_inv]
    have j_le_exp_t : α (P.determinant_ratio u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 j_squared_eq_neg_one
    have key : ρ = α (f / P.determinant_ratio u' ^ e) * (derivation_wronskian_matrix_transcendence_degree_wronskian_bounds derivation_map u').det ^ e := by
      rw [wronskian_det_factorization ext hP hT derivation_map u', ← h_g_bound_2, hρ, l_maps_to_zero, ← hα, prod_alpha_eq_inv]
      simp only [map_inv₀, map_mul, map_pow, map_div₀, mul_pow, inv_pow]
      field_simp
    exact h_pole_condition (key ▸ O₁.mul_mem _ _ hu' (O₁.pow_mem det_wronskian_in_o1 e))
  have h_support_ne_univ : α (P.determinant_ratio u) ≠ 0 := (map_ne_zero _).2 hu0
  have key : α (f / P.determinant_ratio u ^ e) = ρ * X.det ^ e := by
    rw [hρ, mul_assoc, ← mul_pow, ← hrel]
    simp only [map_inv₀, map_mul, map_pow, map_div₀, div_pow]
    field_simp
  rw [key]
  exact O'.mul_mem _ _ h_valuation_7 (O'.pow_mem phi_x_integral e)

theorem lift_preserves_good_growth_lift_preservation_main_theorems_3 : lift_preserves_good_growth_lift_preservation_main_theorems_2 := by
  intro dual ext pole G G' hL f_is_additive main_result_height_bound_roth_theorem_6 alg model s d m N X e hy he hm f hfe nonvanishing_log_representation O hO
  have hG := hL.1
  have hs : s ≤ G (G s) := hG.le_iterate_self 2 s
  have h₀ : MvPolynomial.aeval (X.y ∘ Fin.succ) (1 : MvPolynomial (Fin (d + 1)) ℤ) ≠ 0 := by simp
  have hP := X.for_pair_pair_valuation_construction_2 (MvPolynomial.isHomogeneous_one _ _) h₀ (s := G (G s))
    ⟨hy.1.trans hs, fun a => derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (hy.2 a) hs⟩
    ⟨by simp, by simpa [MvPolynomial.support_one] using Nat.one_le_two_pow⟩
  have hn : X.n ≤ G' s := hL.le (i := 2) (pair_size_bound hP).1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨X.τ, ⟨hn, fun i => derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (hy.2 _) (hL.le (i := 0) le_rfl (by norm_num))⟩,
      by simp [transcendence_basis_structure.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have explicit_5x5_matrix : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := valuation_bound_with_iterated_growth dual ext pole hG f_is_additive main_result_height_bound_roth_theorem_6 alg model hP (X.for_pair_pair_valuation_construction_3 _ h₀) (hm.trans hs)
    (b := (e i)⁻¹) (by simpa only [X.index_compose_succ_eq_T] using
      derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (cone_inv_membership f_is_additive E (he.2 i)) (hG.lower_tail_sup _).le)
    (inv_ne_zero explicit_5x5_matrix) O hO (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
      · simpa only [X.index_compose_succ_eq_T] using ratio_of_growing_elements hG f_is_additive E (he.2 j) (he.2 i)
      · rw [← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hi j) zero_le) hf
    (fun O₁ h _ => by simpa only [X.eq_D, transcendence_basis_structure.Le] using nonvanishing_log_representation O₁ h)
  refine ⟨u, ⟨hn, fun l => ?_⟩, by simpa only [X.eq_D, transcendence_basis_structure.Le] using hle⟩
  simpa only [X.index_compose_succ_eq_T] using derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (hu l) (hL.le (i := 8) le_rfl (by norm_num))

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
