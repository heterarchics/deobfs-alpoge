module
public import Proofs.growth_function_iterates
public import Proofs.transcendence_degree_wronskian
public import Proofs.transcendence_basis_eval
public import Proofs.integral_derivation_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor bounded_height_framework.distance_completeness.geometric_height_bound_statements.transcendence_degree_wronskian_bounds

namespace wronskian_monomial_properties

theorem monomial_property {σ : Type} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (hm : p = monomial m 1) {g : ℕ} (hg : p.totalDegree ≤ g) : main_estimates_and_descent g p := by
  classical
  refine ⟨hg, ?_⟩
  rw [hm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem mvpoly_variable_satisfies {σ : Type} (i : σ) {g : ℕ} (hg : 1 ≤ g) : main_estimates_and_descent g (X i : MvPolynomial σ ℤ) :=
  monomial_property (p := X i) rfl (by rw [totalDegree_X]; exact hg)

theorem one_has_property {σ : Type} {g : ℕ} : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) :=
  monomial_property (p := 1) (m := 0) (by rw [← C_1, C_apply]) (by rw [totalDegree_one]; exact Nat.zero_le _)

theorem product_variables_property {ι σ : Type} (s : Finset ι) (f : ι → σ) (e : ℕ) {g : ℕ}
    (hg : s.card * e ≤ g) : main_estimates_and_descent g (∏ c ∈ s, (X (f c) : MvPolynomial σ ℤ) ^ e) := by
  refine monomial_property (m := ∑ c ∈ s, Finsupp.single (f c) e) ?_ ?_
  · rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun c _ => X_pow_eq_monomial
  · refine (totalDegree_finset_prod _ _).trans ?_
    simp only [totalDegree_X_pow, Finset.sum_const, smul_eq_mul]
    exact hg

section
variable {M : Type} [Field M] [CharZero M] {n : ℕ}

theorem witt_vector_formula (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    derivation_logarithmic_matrix.determinant_ratio d w = wronskian_determinant_valuation_wronskian_derivation_main d w * ∏ i, (w i)⁻¹ := by
  have h : (Matrix.of fun i j => d j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * Matrix.of fun i j => d j (w i) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, div_eq_inv_mul]
  simp only [derivation_logarithmic_matrix.determinant_ratio, wronskian_determinant_valuation_wronskian_derivation_main]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem derivation_wronskian_scalar_mul (c : Fin n → M) (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    derivation_logarithmic_matrix.determinant_ratio (fun j => c j • d j) w = (∏ j, c j) * derivation_logarithmic_matrix.determinant_ratio d w := by
  have h : (Matrix.of fun i j => (c j • d j) (w i) / w i) =
      (Matrix.of fun i j => d j (w i) / w i) * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Derivation.smul_apply, smul_eq_mul]
    ring
  simp only [derivation_logarithmic_matrix.determinant_ratio]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem derivation_wronskian_chain_rule (d D' : Fin n → Derivation ℚ M M) (ξ : Fin n → M) (hξ : ∀ j, ξ j ≠ 0)
    (chain : ∀ u', wronskian_determinant_valuation_wronskian_derivation_main d u' = wronskian_determinant_valuation_wronskian_derivation_main D' u' * wronskian_determinant_valuation_wronskian_derivation_main d ξ) (w : Fin n → M) :
    derivation_logarithmic_matrix.determinant_ratio d w =
      derivation_logarithmic_matrix.determinant_ratio (fun j => ξ j • D' j) w * derivation_logarithmic_matrix.determinant_ratio d ξ := by
  rw [derivation_wronskian_scalar_mul, witt_vector_formula, witt_vector_formula, witt_vector_formula,
    chain w]
  have h : (∏ j, ξ j) * ∏ j, (ξ j)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hξ j)
  linear_combination (-(wronskian_determinant_valuation_wronskian_derivation_main D' w * wronskian_determinant_valuation_wronskian_derivation_main d ξ * ∏ i, (w i)⁻¹)) * h

end

theorem pair_wronskian_commutes_with_algebra_map {P : Pair} {L : Type} [Field L] [CharZero L] [Algebra P.K L]
    (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ j a, D j (algebraMap P.K L a) = algebraMap P.K L (P.shift_deriv j a)) (u : Fin P.n → P.K) :
    derivation_logarithmic_matrix.determinant_ratio D (fun i => algebraMap P.K L (u i)) = algebraMap P.K L (P.determinant_ratio u) := by
  simp only [derivation_logarithmic_matrix.determinant_ratio, Pair.determinant_ratio]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hD, map_div₀]

theorem aeval_ring_hom_map_commute {σ K L : Type} [Field K] [Field L] (φ : K →+* L) (x : σ → K)
    (q : MvPolynomial σ ℤ) : aeval (φ ∘ x) q = φ (aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem field_simplify_x_lj_pow_e {L : Type} [Field L] (x l j : L) (e : ℕ) (hx : x ≠ 0) (hj : j ≠ 0) :
    x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e := by
  calc x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e * (x * x⁻¹) * (j ^ e * (j ^ e)⁻¹) := by ring
    _ = l ^ e := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero e hj), mul_one, mul_one]

theorem field_inverse_ratio_identity {L : Type} [Field L] (x x' l j : L) (e : ℕ) (hx' : x' ≠ 0) (hl : l ^ e ≠ 0) :
    (x * j ^ e)⁻¹ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by
  calc (x * j ^ e)⁻¹ = (x * j ^ e)⁻¹ * (x' * x'⁻¹) * (l ^ e * (l ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ hx', mul_inv_cancel₀ hl, mul_one, mul_one]
    _ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by ring

theorem field_inverse_power_ratio {L : Type} [Field L] (x m j : L) (e : ℕ) (hj : j ≠ 0) :
    (x * m ^ e)⁻¹ = (x * j ^ e)⁻¹ * (j / m) ^ e := by
  calc (x * m ^ e)⁻¹ = (x * m ^ e)⁻¹ * (j ^ e * (j ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero e hj), mul_one]
    _ = (x * j ^ e)⁻¹ * (j / m) ^ e := by ring

theorem pair_height_bound_with_inverse_product {a : ℕ} {G : ℕ → ℕ} (hG : admissible_growth a G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hT : pair_transcendence_condition a P T) {g e : ℕ} (he : e ≤ g) {x : P.K}
    (hx : bounded_dependence_with_constant g (P.x ∘ T) x) :
    bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (x * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  let E₀ : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hτ : ∀ c, bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    ((hG.height_closed_under_ring_ops E₀) g x x hx hx).2.2.2.2.1 c
  let w : Option (Fin P.n) → P.K := fun o => o.elim x (P.x ∘ T)
  have hw : ∀ l, bounded_dependence_with_constant (G g) (P.x ∘ T) (w l) := by
    rintro (_ | c)
    · exact property_monotone_degree_transcendence_basis_existence_3_3 (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g) hx
    · exact hτ c
  have hn := hT.2.1
  have hcard : Fintype.card (Option (Fin P.n)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  have total_coeff_degree : (Finset.univ : Finset (Fin P.n)).card * e ≤ G g := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc P.n * e ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (a + g + 2) ^ 4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G g := hG.grow_function g
  have h1 : 1 ≤ G g := le_trans (by omega) (hG.c_plus_8_le_C g)
  have hq : (∏ c, P.x (T c)) ^ e ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => P.x_ne _)
  refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (G g) (Option (Fin P.n)) w _ hcard hw
    ⟨X none, ∏ c, X (some c) ^ e, mvpoly_variable_satisfies none h1, product_variables_property _ some e total_coeff_degree, ?_, ?_⟩
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow]
    exact hq
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow, Finset.prod_inv_distrib, inv_pow, mul_left_comm, mul_inv_cancel₀ hq, mul_one]

end wronskian_monomial_properties

open wronskian_monomial_properties in
theorem main_namespace_theorem_transcendence_degree_height_bounds : transcendence_degree_height_bounds.wronskian_monomial_properties := by
  classical
  intro lift pm_map_sigma_mul_G_identity pole taylor a G G' hS model g P T e s nb t b hT hL O hO
  obtain ⟨theta_in_nonunits, h_d_in_adjoin, he, ht, hb, ⟨i₀, hi₀⟩, log_height_division_bound⟩ := hL
  have hG := hS.1
  let E₀ : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have am := hG.height_closed_under_ring_ops E₀
  have hg1 : g ≤ G g := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g
  have hg2 : G g ≤ G (G g) := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 (G g)
  have hτ : ∀ c, bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    (am g _ _ (hb i₀) (hb i₀)).2.2.2.2.1 c
  have hτi : ∀ c, bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := fun c =>
    (am _ _ _ (hτ c) (hτ c)).2.2.2.1
  have hquot : ∀ i i', bounded_dependence_with_constant (G (G g)) (P.x ∘ T) (b i' / b i) := fun i i' => by
    rw [div_eq_mul_inv]
    exact (am (G g) _ _ (property_monotone_degree_transcendence_basis_existence_3_3 hg1 (hb i')) (am g _ _ (hb i) (hb i)).2.2.2.1).2.1
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have main_hypothesis_chain_two_unconditional : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  set height_invariance_and_tuple_bounds := b i * P.determinant_ratio (P.x ∘ T) ^ e with l_maps_to_zero
  have h_bounded_dependence_6 : bounded_dependence_with_constant (G (G g)) (P.x ∘ T) height_invariance_and_tuple_bounds := by
    rw [l_maps_to_zero, polynomial_eval_at_composed_map h_d_in_adjoin]
    exact pair_height_bound_with_inverse_product hG hT he (hb i)
  have h_analytic_transcendence : P.determinant_ratio (P.x ∘ T) ≠ 0 := by
    rw [polynomial_eval_at_composed_map h_d_in_adjoin]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  have h_multiplier_ne : height_invariance_and_tuple_bounds ≠ 0 := mul_ne_zero main_hypothesis_chain_two_unconditional (pow_ne_zero _ h_analytic_transcendence)
  obtain ⟨O', h_comap_bound⟩ := derivation_valuation_main.gaussian_space_structure.valuation_subring_extension_to_algebraic_closure O
  have h_equivariant_perm := derivation_valuation_main.gaussian_space_structure.pair_good_condition_yields_transcendence_basis theta_in_nonunits
  choose D hD using fun j => lift P.K (P.shift_deriv j)
  set φ := algebraMap P.K (AlgebraicClosure P.K)
  set y := φ ∘ P.x ∘ T
  have hQ' : ∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O' := fun q => by
    rw [show (q : AlgebraicClosure P.K) = φ q from (map_ratCast φ q).symm, h_comap_bound]
    exact hO.1 q
  have h_matrix_identity_2 : dual_derivations_lift_preservation_main_theorems D y := fun k j => by
    show D k (φ (P.x (T j))) = _
    rw [hD, h_d_in_adjoin j k]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  obtain ⟨α, R, distance_triangle_ineq, h_witness_41, h_o_exists, h_aux_result_2, h_last_component_8⟩ :=
    model (AlgebraicClosure P.K) O' P.n (G (G g)) y hQ' h_equivariant_perm hT.2.1
  obtain ⟨h_agree_on_j, p, hp, boolean_component_weight⟩ := taylor (AlgebraicClosure P.K) O' P.n (G (G (G g))) y α D hQ' h_equivariant_perm.1 h_matrix_identity_2 distance_triangle_ineq
  set ξ := y - α
  set u : Fin P.n → P.K := fun l => aeval (P.x ∘ T) (p l)
  replace boolean_component_weight : O'.valuation (derivation_logarithmic_matrix.determinant_ratio D ξ) ≤ O'.valuation (φ (P.determinant_ratio u)) :=
    boolean_component_weight.trans_eq (congrArg _ ((congrArg (derivation_logarithmic_matrix.determinant_ratio D)
      (funext fun l => aeval_ring_hom_map_commute φ (P.x ∘ T) (p l))).trans (pair_wronskian_commutes_with_algebra_map D hD u)))
  have det_ratio_eq : wronskian_determinant_valuation_wronskian_derivation_main D ξ ≠ 0 := fun h => h_agree_on_j (by rw [witt_vector_formula, h, zero_mul])
  obtain ⟨h_sized, D', hD', hchain⟩ := (pm_map_sigma_mul_G_identity _ P.n D ξ).2 det_ratio_eq
  set E : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) :=
    fun j => ξ j • D' j
  have h_det_ratio_eq : ∀ w, derivation_logarithmic_matrix.determinant_ratio D w = derivation_logarithmic_matrix.determinant_ratio E w * derivation_logarithmic_matrix.determinant_ratio D ξ :=
    derivation_wronskian_chain_rule D D' ξ h_sized.ne_zero hchain
  have h_eigenvalue : ∀ j k, ∃ c : ℚ, E j (ξ k) = c • ξ k := fun j k => by
    refine ⟨if j = k then 1 else 0, ?_⟩
    show (ξ j • D' j) (ξ k) = _
    rw [Derivation.smul_apply, smul_eq_mul, hD' j k]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hRE := fun j => h_last_component_8 (E j) (h_eigenvalue j)
  have h_bounded_dependence_2 : ∀ (x : P.K) (m : ℕ), m ≤ G (G g) → bounded_dependence_with_constant m (P.x ∘ T) x → φ x ∈ O' → φ x ∈ R :=
    fun x m hm hx hmem => h_aux_result_2 _ ((derivation_valuation_main.gaussian_space_structure.bounded_dependence_invariant_under_algebra_map
      (L := AlgebraicClosure P.K) _ _ _).2 (property_monotone_degree_transcendence_basis_existence_3_3 hm hx)) hmem
  have h_bounded_dependence : ∀ j (x : P.K) (m : ℕ), m ≤ G (G g) → bounded_dependence_with_constant m (P.x ∘ T) x →
      IsIntegral R (E j (φ x) / φ x) :=
    fun j x m hm hx => (hRE j).2 _ ((derivation_valuation_main.gaussian_space_structure.bounded_dependence_invariant_under_algebra_map
      (L := AlgebraicClosure P.K) _ _ _).2 (property_monotone_degree_transcendence_basis_existence_3_3 hm hx))
  set Lt := derivation_logarithmic_matrix.determinant_ratio E y with h_exp_growth
  have h_is_integral_14 : IsIntegral R Lt := by
    rw [h_exp_growth]
    unfold derivation_logarithmic_matrix.determinant_ratio
    exact det_integral_over_subalgebra R _ fun k j => h_bounded_dependence j (P.x (T k)) (G g) hg2 (hτ k)
  have h_eval_norm_lower : derivation_logarithmic_matrix.determinant_ratio D y = φ (P.determinant_ratio (P.x ∘ T)) :=
    pair_wronskian_commutes_with_algebra_map D hD (P.x ∘ T)
  set h_det_ratio := derivation_logarithmic_matrix.determinant_ratio D ξ
  have h_orthogonality : φ (b i) ≠ 0 := (map_ne_zero φ).2 main_hypothesis_chain_two_unconditional
  have h_card_phi_le_h : φ height_invariance_and_tuple_bounds ≠ 0 := (map_ne_zero φ).2 h_multiplier_ne
  set ρ := (φ (b i) * h_det_ratio ^ e)⁻¹ with hρ
  have h_integral_product : φ height_invariance_and_tuple_bounds * ρ = Lt ^ e := by
    rw [hρ, l_maps_to_zero, map_mul, map_pow, ← h_eval_norm_lower, h_det_ratio_eq y]
    exact field_simplify_x_lj_pow_e _ _ _ e h_orthogonality h_agree_on_j
  have rho_in_o_prime : ρ ∈ O' := by
    by_cases hψ : height_invariance_and_tuple_bounds⁻¹ ∈ O
    · have h : ρ = φ height_invariance_and_tuple_bounds⁻¹ * Lt ^ e := by
        rw [map_inv₀, ← h_integral_product, ← mul_assoc, inv_mul_cancel₀ h_card_phi_le_h, one_mul]
      rw [h]
      exact O'.mul_mem _ _ ((h_comap_bound _).2 hψ)
        (O'.pow_mem (derivation_valuation_main.integral_valuation_subring.integral_element_in_valuation_subring_valuation_subring_closure_2 O' R h_o_exists h_is_integral_14) e)
    have h_mem_or_inv_mem : height_invariance_and_tuple_bounds ∈ O := by simpa using (O.mem_or_inv_mem height_invariance_and_tuple_bounds⁻¹).resolve_left hψ
    have h_sigma_7 : φ height_invariance_and_tuple_bounds ∈ R := h_bounded_dependence_2 height_invariance_and_tuple_bounds _ le_rfl h_bounded_dependence_6 ((h_comap_bound _).2 h_mem_or_inv_mem)
    by_cases hint : IsIntegral R ρ
    · exact derivation_valuation_main.integral_valuation_subring.integral_element_in_valuation_subring_valuation_subring_closure_2 O' R h_o_exists hint
    exfalso
    have h_algebra_map_eq : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      algebraic_over_subalgebra_with_units h_equivariant_perm R fun c => by
        show φ (P.x (T c)) ∈ R ∨ (φ (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (φ (P.x (T c))) with h | h
        · exact Or.inl (h_bounded_dependence_2 _ (G g) hg2 (hτ c) h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (h_bounded_dependence_2 _ (G (G g)) le_rfl (hτi c) h)
    obtain ⟨O₁, h_pole, h_pole_2, h_pole_condition, h_approx_condition⟩ := pole P.K (AlgebraicClosure P.K) (Fin P.n) P.n (P.x ∘ T) R E
      (φ height_invariance_and_tuple_bounds) ρ hT.1 (gen_is_finite_gen P) inferInstance h_algebra_map_eq h_witness_41 (fun j => (hRE j).1) h_sigma_7 h_card_phi_le_h
      (fun j => h_bounded_dependence j height_invariance_and_tuple_bounds _ le_rfl h_bounded_dependence_6) (by rw [h_integral_product]; exact h_is_integral_14.pow e) hint
    have hcont : rationals_and_elements_in_valuation_subring (O₁.comap φ) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact h_pole_2 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact h_pole_2 _ (h_bounded_dependence_2 _ g (hg1.trans hg2) (ht j) ((h_comap_bound _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := log_height_division_bound _ h_pole hcont
    set a' := b i' * P.determinant_ratio u' ^ e with ha'
    have h_a_ne_zero : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have h_phi_inv_mem : φ a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ h_a_ne_zero, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have h_ratio_in_oval : φ (b i' / b i) ∈ O₁ := by
      refine h_pole_2 _ (h_bounded_dependence_2 _ _ le_rfl (hquot i i') ((h_comap_bound _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have h_lambda1 : derivation_logarithmic_matrix.determinant_ratio E (fun l => φ (u' l)) ∈ O₁ := by
      unfold derivation_logarithmic_matrix.determinant_ratio
      exact det_in_valuation_ring O₁ _ fun k j => h_approx_condition j (u' k)
    have h1 : φ (P.determinant_ratio u') = derivation_logarithmic_matrix.determinant_ratio E (fun l => φ (u' l)) * h_det_ratio := by
      rw [← h_det_ratio_eq]
      exact (pair_wronskian_commutes_with_algebra_map D hD u').symm
    have h_applied_2 : φ (b i') ≠ 0 := (map_ne_zero φ).2 (left_ne_zero_of_mul h_a_ne_zero)
    have det_ratio_ne_zero : derivation_logarithmic_matrix.determinant_ratio E (fun l => φ (u' l)) ^ e ≠ 0 := by
      have h2 : φ (P.determinant_ratio u' ^ e) ≠ 0 := (map_ne_zero φ).2 (right_ne_zero_of_mul h_a_ne_zero)
      rw [map_pow, h1, mul_pow] at h2
      exact left_ne_zero_of_mul h2
    have key : ρ = φ (b i' / b i) * derivation_logarithmic_matrix.determinant_ratio E (fun l => φ (u' l)) ^ e * φ a'⁻¹ := by
      rw [hρ, map_inv₀ φ a', ha', map_mul, map_pow, h1, map_div₀]
      exact field_inverse_ratio_identity _ _ _ _ e h_applied_2 det_ratio_ne_zero
    exact h_pole_condition (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ h_ratio_in_oval (O₁.pow_mem h_lambda1 e)) h_phi_inv_mem)
  have det_ratio_ne_zero_2 : P.determinant_ratio u ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at boolean_component_weight
    exact h_agree_on_j boolean_component_weight
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ l, bounded_dependence_with_constant (G' g) (P.x ∘ T) (u l) := by
    intro l
    set scaled_partial_sum_probabilistic_independence_bounds_2 := G (G (G g))
    have h4 : scaled_partial_sum_probabilistic_independence_bounds_2 * scaled_partial_sum_probabilistic_independence_bounds_2 + scaled_partial_sum_probabilistic_independence_bounds_2 ≤ G^[4] g := by
      have h := hG.iterate_bound_sum_product (x := scaled_partial_sum_probabilistic_independence_bounds_2) (y := scaled_partial_sum_probabilistic_independence_bounds_2) (i := 3) (b := g) (Nat.le_add_left _ _)
        (Nat.le_add_left _ _)
      exact le_trans (by nlinarith) h
    have h_loc_component : G g ≤ scaled_partial_sum_probabilistic_independence_bounds_2 * scaled_partial_sum_probabilistic_independence_bounds_2 + scaled_partial_sum_probabilistic_independence_bounds_2 := le_trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 (G g)) (Nat.le_add_left _ _)
    have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by have := hT.2.1; omega) (Nat.le_self_pow two_ne_zero _)
    have hq := (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (scaled_partial_sum_probabilistic_independence_bounds_2 * scaled_partial_sum_probabilistic_independence_bounds_2 + scaled_partial_sum_probabilistic_independence_bounds_2) (Fin P.n) (P.x ∘ T)
      (u l) hcard (fun c => property_monotone_degree_transcendence_basis_existence_3_3 h_loc_component (hτ c))
      ⟨p l, 1, hp l, one_has_property, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
    exact property_monotone_degree_transcendence_basis_existence_3_3 ((hG.mono h4).trans (hS.le (i := 5) (b := g) (b' := g) (by norm_num) le_rfl)) hq
  refine ⟨u, i, ⟨log_height_upper_bound_height_bounds_and_monotonicity, det_ratio_ne_zero_2⟩, ?_⟩
  have kernel_nonzero : b i * P.determinant_ratio u ^ e ≠ 0 := mul_ne_zero main_hypothesis_chain_two_unconditional (pow_ne_zero _ det_ratio_ne_zero_2)
  have h_ratio_in_o : h_det_ratio / φ (P.determinant_ratio u) ∈ O' := by
    rw [← O'.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ boolean_component_weight zero_le
  rw [Valuation.one_le_val_iff _ kernel_nonzero, O.valuation_le_one_iff, ← h_comap_bound, map_inv₀, map_mul, map_pow,
    field_inverse_power_ratio _ _ h_det_ratio e h_agree_on_j]
  exact O'.mul_mem _ _ rho_in_o_prime (O'.pow_mem h_ratio_in_o e)

end bounded_height_framework.transcendence_degree_height_bounds
