module
public import Proofs.transcendence_basis_eval
public import Proofs.algebraic_independence_growth
public import Proofs.wronskian_transcendence_basis_2
public import Proofs.transcendence_degree_wronskian

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds transcendence_degree_wronskian_bounds

private theorem field_power_identity_geometric_height_bound_statements {L : Type} [Field L] (x y z p d : L) (e : ℕ) (hy : y ≠ 0)
    (hz : z ^ e ≠ 0) : (x * p⁻¹ ^ e)⁻¹ * d ^ e = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by
  have h₁ : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  have h₂ : z ^ e * (z ^ e)⁻¹ = 1 := mul_inv_cancel₀ hz
  calc (x * p⁻¹ ^ e)⁻¹ * d ^ e = x⁻¹ * p ^ e * d ^ e * (y * y⁻¹) * (z ^ e * (z ^ e)⁻¹) := by
        rw [h₁, h₂, inv_pow, mul_inv, inv_inv]
        ring
    _ = y / x * (z * p * d) ^ e * (y * z ^ e)⁻¹ := by ring

theorem main_theorem_lift_preserves_property : transcendence_degree_wronskian_bounds := by
  classical
  intro dual ext pole G G' hL f_is_additive main_result_height_bound_roth_theorem_6 alg model g P T s nb e t b hP hT he ht hb corollary_Q log_height_division_bound O hO
  have hG := hL.1
  set α := algebraMap P.K (AlgebraicClosure P.K) with hα
  set degree_bound_s := G^[4] g with hg0
  have lv : ∀ i ≤ 4, G^[i] g ≤ degree_bound_s := fun i hi => iterate_monotone_teichmuller_lift_construction_3 hG g hi
  have h_bound_instance : G (G degree_bound_s) ≤ G' g := (iterate_monotone_teichmuller_lift_construction_3 hG g (by norm_num : 6 ≤ 99)).trans (hL.2 g)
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
  obtain ⟨i₀, hi₀⟩ := corollary_Q
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have main_hypothesis_chain_two_unconditional : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  refine ⟨u, i, fun l => derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone (h_subset_6 l) h_bound_instance, hu0, ?_⟩
  have kernel_nonzero : b i * P.determinant_ratio u ^ e ≠ 0 := mul_ne_zero main_hypothesis_chain_two_unconditional (pow_ne_zero _ hu0)
  rw [Valuation.one_le_val_iff _ kernel_nonzero, O.valuation_le_one_iff]
  obtain ⟨O', h_comap_bound⟩ := derivation_valuation_main.gaussian_space_structure.exists_extension_to_algebraic_closure O
  rw [← h_comap_bound]
  have h_equivariant_perm := derivation_valuation_main.gaussian_space_structure.pair_good_condition_yields_transcendence_basis hP
  let E : alg_indep_data_algebraic_independence_bounding := ⟨AlgebraicClosure P.K, Fin P.n, α ∘ P.x ∘ T, h_equivariant_perm.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = α q from (map_ratCast _ q).symm, h_comap_bound]
    exact hO.1 q
  choose D hD using fun l => derivation_valuation_main.gaussian_space_structure.derivation_extension_to_algebraic_closure_pair_derivation_vandermonde
    (derivation_valuation_main.gaussian_space_structure.pair_derivation P u l)
  have closed_under_d : ∀ l z, bounded_dependence_with_constant (G degree_bound_s) (α ∘ P.x ∘ T) z → D l z / z ∈ O' := fun l z hz =>
    derivation_valuation_preservation_transcendence_degree_wronskian_bounds alg h_equivariant_perm O O' h_comap_bound hO.1 (hn.trans (hng.trans hgA))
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
  set ρ := α (b i * P.determinant_ratio (P.x ∘ T) ^ e)⁻¹ * vec_val_fin_to_nat_valued ^ e with hρ
  have h_valuation_7 : ρ ∈ O' := by
    set height_invariance_and_tuple_bounds := b i * P.determinant_ratio (P.x ∘ T) ^ e with l_maps_to_zero
    have h_multiplier_ne : height_invariance_and_tuple_bounds ≠ 0 := mul_ne_zero main_hypothesis_chain_two_unconditional (pow_ne_zero _ h_analytic_transcendence)
    have h_vec_val_in_o : vec_val_fin_to_nat_valued ∈ O' := derivation_valuation_main.integral_valuation_subring.integral_element_in_valuation_subring_valuation_transcendence O' R h_o_exists h_is_integral_det
    by_cases hψ : height_invariance_and_tuple_bounds⁻¹ ∈ O
    · exact O'.mul_mem _ _ ((h_comap_bound _).2 hψ) (O'.pow_mem h_vec_val_in_o e)
    have h_mem_or_inv_mem : height_invariance_and_tuple_bounds ∈ O := by
      simpa using (O.mem_or_inv_mem height_invariance_and_tuple_bounds⁻¹).resolve_left hψ
    have h_bounded_dependence_17 : bounded_dependence_with_constant degree_bound_s (P.x ∘ T) height_invariance_and_tuple_bounds := by
      have h := triple_composition_pair_product_bound hG f_is_additive hP he (hb i)
      rw [← denominator_product_formula hT] at h
      exact derivation_valuation_main.gaussian_space_structure.evaluation_divisibility_monotone h (lv 3 (by norm_num))
    have h_sigma_15 : α height_invariance_and_tuple_bounds ∈ R := h_bounded_dependence_8 height_invariance_and_tuple_bounds degree_bound_s le_rfl h_bounded_dependence_17 ((h_comap_bound _).2 h_mem_or_inv_mem)
    have h_bounded_dependence_6 : bounded_dependence_with_constant degree_bound_s E.y (α height_invariance_and_tuple_bounds) :=
      (derivation_valuation_main.gaussian_space_structure.bounded_dependence_invariant_under_algebra_map _ _ _).2 h_bounded_dependence_17
    by_cases hint : IsIntegral R ρ
    · exact derivation_valuation_main.integral_valuation_subring.integral_element_in_valuation_subring_valuation_transcendence O' R h_o_exists hint
    exfalso
    have h_integral_product : α height_invariance_and_tuple_bounds * ρ = vec_val_fin_to_nat_valued ^ e := by
      rw [hρ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h_multiplier_ne, map_one, one_mul]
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
      (h_integral_product ▸ h_is_integral_det.pow e) hint
    have hcont : rationals_and_elements_in_valuation_subring (O₁.comap α) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact h_pole_2 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact h_pole_2 _ (h_bounded_dependence_8 _ g hng (ht j) ((h_comap_bound _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := log_height_division_bound _ h_pole hcont
    set a' := b i' * P.determinant_ratio u' ^ e with ha'
    have h_a_ne_zero : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have h_phi_inv_mem : α a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ h_a_ne_zero, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have h_ratio_in_oval : α (b i' / b i) ∈ O₁ := by
      refine h_pole_2 _ (h_bounded_dependence_8 _ (G (G g)) (lv 2 (by norm_num)) (ratio_of_growing_elements hG f_is_additive E₀ (hb i') (hb i))
        ((h_comap_bound _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have det_wronskian_in_o1 : (derivation_wronskian_matrix_transcendence_degree_wronskian_bounds derivation_map u').det ∈ O₁ := det_mem_valuation_subring_intermediate_field_integral_subalgebra O₁ _ fun a j => hF₁ (eqv j) (u' a)
    have prod_alpha_eq_inv : α (P.determinant_ratio (P.x ∘ T)) = (∏ c, α (P.x (T c)))⁻¹ := by
      rw [denominator_product_formula hT, map_prod, ← Finset.prod_inv_distrib]
      simp only [map_inv₀]
    have h_applied_3 : α (b i') ≠ 0 := (map_ne_zero _).2 (left_ne_zero_of_mul h_a_ne_zero)
    have j_le_exp_t : α (P.determinant_ratio u') ^ e ≠ 0 := by
      rw [← map_pow]
      exact (map_ne_zero _).2 (right_ne_zero_of_mul h_a_ne_zero)
    have key : ρ = α (b i' / b i) * (derivation_wronskian_matrix_transcendence_degree_wronskian_bounds derivation_map u').det ^ e * α a'⁻¹ := by
      rw [wronskian_det_factorization ext hP hT derivation_map u', ← h_g_bound_2, hρ, l_maps_to_zero, ha']
      simp only [hα, map_inv₀, map_mul, map_pow, map_div₀] at prod_alpha_eq_inv ⊢
      rw [prod_alpha_eq_inv]
      exact field_power_identity_geometric_height_bound_statements _ _ _ _ _ e h_applied_3 j_le_exp_t
    exact h_pole_condition (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ h_ratio_in_oval (O₁.pow_mem det_wronskian_in_o1 e)) h_phi_inv_mem)
  have h_support_ne_univ : α (P.determinant_ratio u) ≠ 0 := (map_ne_zero _).2 hu0
  have h_det_ratio_ne_zero : α (P.determinant_ratio (P.x ∘ T)) ≠ 0 := (map_ne_zero _).2 h_analytic_transcendence
  have h₁ : (α (P.determinant_ratio u))⁻¹ = vec_val_fin_to_nat_valued * X.det / α (P.determinant_ratio (P.x ∘ T)) := by
    rw [← hrel, map_div₀]
    field_simp
  have key : α (b i * P.determinant_ratio u ^ e)⁻¹ = ρ * X.det ^ e := by
    rw [hρ, map_inv₀, map_inv₀, map_mul, map_mul, map_pow, map_pow, mul_inv, ← inv_pow, h₁, div_pow,
      mul_pow]
    ring
  rw [key]
  exact O'.mul_mem _ _ h_valuation_7 (O'.pow_mem phi_x_integral e)

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
