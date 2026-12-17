import Proofs.witt_vector_rename_frobenius
import Proofs.witt_vector_poly_evaluation
import Proofs.congruence_aeval
import Proofs.frobenius_polynomial_eval

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

private theorem monomial_in_weighted_space {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {a : grid_index_type dep} {γ : ℝ} (h : field_extension_degree p ω a ≤ γ) :
    (monomial a (1 : K) : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun b hb => by rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem weighted_norm_depends_on_support_weights {p : ℕ} {ι : Type} {dep : ι → ℕ} {ω ω' : ι → ℝ} {a : grid_index_type dep}
    (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) : field_extension_degree p ω a = field_extension_degree p ω' a := by
  simp only [field_extension_degree, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v boolean_component_weight => by rw [h v boolean_component_weight]

private def extend_to_fin7_weight {r m : ℕ} (w : tree_node_tree_pullback_submodule (constant_dim_single_value r m)) :
    tree_node_tree_pullback_submodule (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three then 1 else 0, w.1.2), w.2⟩

private theorem map_domain_preserves_degree_one (p : ℕ) {r m : ℕ} (A : grid_index_type (constant_dim_single_value r m)) :
    field_extension_degree p 1 (A.mapDomain extend_to_fin7_weight) = field_extension_degree p 1 A := by
  simp only [field_extension_degree, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  rfl

private def weight_sum_finsupp (p r m : ℕ) : grid_index_type (constant_dim_single_value r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1),
    Finsupp.single (embed_index_pair_with_zero (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j)) ((ex r j - 1) * p ^ m)

private theorem frobenius_twist_monomial_identity (p : ℕ) [Fact p.Prime] (r m : ℕ) :
    map_stab p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (map (Int.castRingHom _) (bounded_height_framework.height_bound_monomial_system.power_param r)) =
      monomial (weight_sum_finsupp p r m) 1 := by
  simp only [weight_sum_finsupp, monomial_sum_one, ← X_pow_eq_monomial, bounded_height_framework.height_bound_monomial_system.power_param, map_prod, map_pow,
      map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [map_stab, aeval_X, teichm_ller_lift, WittVector.coeff_mk, constant_dim_single_value, Nat.add_sub_cancel,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [← pow_mul, mul_comm]
  rfl

private theorem finsupp_coefficient_lower_bound (p r m G : ℕ) {R : grid_index_type (constant_dim_single_value r m)}
    (hR : ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ex r j →
      (ex r j - 1) * G * p ^ m ≤ R (embed_index_pair_with_zero (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j))) :
    G • weight_sum_finsupp p r m ≤ R := by
  intro w
  simp only [Finsupp.smul_apply, smul_eq_mul, weight_sum_finsupp, Finsupp.finsetSum_apply]
  by_cases hw : ∃ v j, embed_index_pair_with_zero (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j) = w
  · obtain ⟨v, j, rfl⟩ := hw
    have hinj : ∀ v' j', embed_index_pair_with_zero (m := m) (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v' j') = embed_index_pair_with_zero
        (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j) ↔
        v' = v ∧ j' = j := by
      refine fun v' j' => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
      simpa [embed_index_pair_with_zero] using congrArg (fun w : tree_node_tree_pullback_submodule (constant_dim_single_value r m) => w.1.1) h
    simp only [Finsupp.single_apply, hinj]
    rw [Fintype.sum_eq_single v fun v' boolean_component_weight => by simp [boolean_component_weight],
      Fintype.sum_eq_single j fun j' hj => by simp [hj]]
    simp only [and_self, ↓reduceIte]
    rcases lt_or_ge (ex r j) 2 with he | he
    · simp [show ex r j - 1 = 0 by omega]
    · exact (le_of_eq (by ring)).trans (hR v j he)
  · simp only [not_exists] at hw
    simp [hw]

private theorem frobenius_fixes_restricted_monomial (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (b : grid_index_type (constant_dim_single_value r m))
    (hb : ∀ w ∈ b.support, w.1.1 ∉ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset
        (bounded_height_framework.height_bound_monomial_system.index_type_convenience r))) :
    alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial b 1) = monomial b 1 := by
  rw [aeval_unique (alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m), aeval_monomial, monomial_eq, map_one, C_1,
    one_mul, one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  have hy := hb _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact congrArg (· ^ b w) (map_X_generic_variable p r m w.1.1 w.1.2 w.2 hy.1 hy.2)

private theorem evaluation_frobenius_monomial (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (A : grid_index_type (constant_dim_single_value r m))
    (hA : ∀ w ∈ A.support, w.1.1 ∈ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset
        (bounded_height_framework.height_bound_monomial_system.index_type_convenience r))) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 7 => m + 1) (eval_map_fin7_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m)
      (monomial (A.mapDomain extend_to_fin7_weight) 1) = alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, aeval_unique (alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m), aeval_monomial, map_one,
    one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  obtain ⟨⟨y, j⟩, hj⟩ := w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA _ hw with rfl | rfl
  · exact congrArg (· ^ A _) (map_X_special_zero_coeff p r m j hj).symm
  · exact congrArg (· ^ A _) (map_X_special_one_coeff p r m j hj).symm

private theorem monomial_in_span_ideal (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hk : complexity_bound_witt_vector_polynomial_bounds_2 r s l m ≤ k) (a : grid_index_type (constant_dim_single_value r m))
    (h₁ : field_extension_degree p 1 a ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * ((2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ))
    (h₂ : field_extension_degree p (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) a ≤ ((2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m *
        (l + s) : ℕ) : ℝ))
    (ha : valuation_lower_bound_condition_witt_vector_polynomial_bounds_2 p r s l m a) :
    alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial a 1) ∈
      (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1 ^ (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l
          - (2 * s + 1)))} ⊔
        evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m) := by
  classical
  set D : ℝ := ((2 * bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l + s) : ℕ) : ℝ) with hD
  set G := bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m * (l - (2 * s + 1))
  set A := a.filter
      fun w => w.1.1 ∈ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r))
  set R := a.filter
      fun w => w.1.1 ∉ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r))
  have hAs : ∀ w ∈ A.support, w.1.1 ∈ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset
      (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) := fun w hw =>
    by_contra fun h => Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ h)
  have hRs : ∀ w ∈ R.support, w.1.1 ∉ ({bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three} : Finset
      (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) := fun w hw h =>
    Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ (not_not.2 h))
  have h_coeff_bounded_2 : A + R = a := Finsupp.filter_add_filter_not a _
  have house_one_le_one_house_function_and_theta_polynomials : ∀ y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r, (0 : ℝ) ≤ (1 : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) y := fun _ => zero_le_one
  have hAa : field_extension_degree p (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) a = field_extension_degree p 1 A := by
    have r_nonneg : field_extension_degree p (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) R = 0 := by
      rw [weighted_norm_depends_on_support_weights (ω' := 0) fun w hw => by simp [indicator_function_graded_ideal_witt_constructions, hRs w hw]]
      simp [field_extension_degree, Finsupp.weight_apply, Finsupp.sum]
    rw [← h_coeff_bounded_2, weighted_sum_additive_in_finsupp, r_nonneg, add_zero, weighted_norm_depends_on_support_weights (ω' := 1) fun w hw => by simp [indicator_function_graded_ideal_witt_constructions, hAs w hw]]
  have hAD : field_extension_degree p 1 A ≤ D := hAa ▸ h₂
  have total_coeff_degree : field_extension_degree p 1 A + field_extension_degree p 1 R ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * D := by rwa [← weighted_sum_additive_in_finsupp, h_coeff_bounded_2]
  have h_poly_coeff_nonneg := finsupp_nonneg_degree_nonneg (p := p) house_one_le_one_house_function_and_theta_polynomials A
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have h_r_le_r_pow4 : (r : ℝ) + 2 ≤ 6 * r ^ 4 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [pow_le_pow_left₀ zero_le_two this 3]
  have h_degree_eq : (complexity_bound_witt_vector_polynomial_bounds_2 r s l m : ℝ) = 18 * r ^ 4 * D := by
    rw [hD, complexity_bound_witt_vector_polynomial_bounds_2]; push_cast; ring
  have degree_le_x : 18 * (r : ℝ) ^ 4 * D ≤ k := h_degree_eq ▸ (by exact_mod_cast hk)
  have mul_ineq : D ≤ 18 * (r : ℝ) ^ 4 * D := by nlinarith
  have hsplit : alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial a 1) =
      alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) * monomial R 1 := by
    rw [← h_coeff_bounded_2, ← frobenius_fixes_restricted_monomial p r m R hRs, ← map_mul, monomial_mul_monomial,
      one_mul]
  have auxiliary_result : alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (6 * r ^ 4 * field_extension_degree p 1 A) :=
    map_scales_approximation p r m hr _ _ (monomial_in_weighted_space le_rfl)
  rcases ha with hz | hz
  ·
    have hI : alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) ∈ evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k := by
      rw [← evaluation_frobenius_monomial p r m A hAs, evaluation_submodule_from_relations, bounded_height_framework.evaluation_submodule_bounded_height_framework]
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 fun b hb => ?_,
        monomial_in_weighted_space ?_⟩)
      · rw [Finset.mem_singleton.1 (support_monomial_subset hb), map_domain_preserves_degree_one,
          ← hAa]
        exact hz
      · rw [map_domain_preserves_degree_one]
        linarith
    rw [hsplit]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right hI) (monomial_in_weighted_space ?_)
    rw [h_degree_eq]
    nlinarith [mul_nonneg (sub_nonneg.2 h_r_le_r_pow4) hD0]
  ·
    set E := weight_sum_finsupp p r m
    set ψ := eval_X_at_element p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1
    have hle : G • E ≤ R := finsupp_coefficient_lower_bound p r m G fun v j he =>
      (hz v j he).trans_eq (Finsupp.filter_apply_pos _ _ (by simp [embed_index_pair_with_zero])).symm
    set R' := R - G • E
    have hR' : G • E + R' = R := add_tsub_cancel_of_le hle
    have h_e_eq_zero := finsupp_nonneg_degree_nonneg (p := p) house_one_le_one_house_function_and_theta_polynomials E
    have h_witt_eval : (G : ℝ) * field_extension_degree p 1 E + field_extension_degree p 1 R' = field_extension_degree p 1 R := by
      rw [← hR', weighted_sum_additive_in_finsupp]
      simp only [field_extension_degree, map_nsmul, nsmul_eq_mul]
    have from_membership : 1 ≤ k := by
      refine le_trans (Nat.pos_of_ne_zero ?_) hk
      unfold complexity_bound_witt_vector_polynomial_bounds_2 bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core
      have : 0 < l + s := by omega
      positivity
    have hrel : ψ - monomial E 1 ∈ evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k := by
      have := frobenius_image_in_ideal p r m k 6 from_membership
      rw [show bounded_height_framework.height_bound_monomial_system.rel r 6 = X bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1 - bounded_height_framework.height_bound_monomial_system.power_param r from rfl, map_sub,
          map_X, map_sub, frobenius_twist_monomial_identity] at this
      exact this
    have hψ : ψ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
      simpa [ψ, eval_X_at_element] using homogeneous_poly_in_degree_filtration (p := p) (dep := constant_dim_single_value r m)
        (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1 : bounded_height_framework.height_bound_monomial_system.index_type_convenience r))
    have h_monomial_eq : (monomial R (1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = monomial E 1 ^ G * monomial R' 1 := by
      rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hR']
    set S := ∑ i ∈ Finset.range G, ψ ^ i * monomial E 1 ^ (G - 1 - i)
    have h_geom_sum : S * (ψ - monomial E 1) = ψ ^ G - monomial E 1 ^ G := geom_sum₂_mul _ _ _
    have hS : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (G + G * field_extension_degree p 1 E) := by
      refine Submodule.sum_mem _ fun i hi => ball_monotonicity
        (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hψ i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (monomial_in_weighted_space le_rfl) _)) ?_
      have h₁ : (i : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi).le
      have h₂ : ((G - 1 - i : ℕ) : ℝ) ≤ G := by exact_mod_cast by omega
      nlinarith
    set c := alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial A 1) * monomial R' 1
    have hc : c ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (6 * r ^ 4 * field_extension_degree p 1 A + field_extension_degree p 1 R') :=
      mul_mem_valuation_set_graded_ideal_witt_constructions_2 auxiliary_result (monomial_in_weighted_space le_rfl)
    have h_cast_nonneg_3 : (G : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast (Nat.mul_le_mul_left (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m)
          (by omega : l - (2 * s + 1) ≤ 2 * (l + s))).trans
        (by ring_nf; rfl)
    have heq : alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (monomial a 1) =
        ψ ^ G * c - (ψ - monomial E 1) * (S * c) := by
      rw [hsplit, h_monomial_eq]
      linear_combination c * h_geom_sum
    rw [heq, h_degree_eq]
    have h_a_pow_bound := mul_nonneg (sub_nonneg.2 hAD) (by linarith : (0 : ℝ) ≤ 6 * r ^ 4 - 1)
    have ball_in_set := mul_nonneg (sub_nonneg.2 h_r_le_r_pow4) hD0
    have hGE := mul_nonneg (Nat.cast_nonneg G) h_e_eq_zero
    refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) (ball_monotonicity hc ?_))
      (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (ball_monotonicity (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hS hc) ?_))
    · nlinarith
    · nlinarith

theorem evaluation_membership_span_ideal (p : ℕ) [Fact p.Prime] (r s l m k : ℕ)
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1))) (witt_vector_family : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : complexity_bound_witt_vector_polynomial_bounds_2 r s l m ≤ k)
    (hP : P ∈ expressible_by_small_circuit p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s)
    (hE : ev (p := p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_fin_fun 2 (m + 1)) (pair_of_polynomials_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) P =
      (eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience * eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience) ^ degree_formula_value
          r s l m * witt_vector_family) :
    witt_vector_family ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {eval_X_at_element p _ r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.constant_1 ^ (bounded_height_framework.height_bound_monomial_system.spectral_decomposition_core m *
        (l - (2 * s + 1)))} ⊔
        evaluation_submodule_from_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (complexity_bound_witt_vector_polynomial_bounds_2 r s l m) := by
  obtain ⟨h_valuation, h_k_exists, h₁, h₂, h₃, h₄, h₅⟩ := main_factorization_theorem_witt_vector_polynomial_bounds_2 p r s l m P hr hl hp hP
  obtain rfl := cancellation_of_power_factor p r m _ witt_vector_family h_valuation (hE.symm.trans h_k_exists)
  obtain ⟨hd, h_le_iterate⟩ := membership_intersection_poles p r s l m witt_vector_family hr hl h₁ h₂ h₃ h₄ h₅
  obtain ⟨hs, hsab⟩ := inverse_map_preserves_approximations p r m hr _ _ witt_vector_family (Nat.cast_nonneg _) hd h_le_iterate
  have morphism_evaluation_at_points := support_elements_satisfy_property p r s l m P witt_vector_family hr hl hp hP hE
  rw [← inverse_map_left_round p r m witt_vector_family, (alg_hom_plus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m witt_vector_family).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show ∀ c : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, monomial a c = c • monomial a 1 from fun c => by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ (monomial_in_span_ideal p r s l m k hr hl hk a ?_
    (mem_closed_sublevel_iff.1 hsab a ha) (morphism_evaluation_at_points a ha))
  have := mem_closed_sublevel_iff.1 hs a ha
  push_cast at this ⊢
  linarith

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
