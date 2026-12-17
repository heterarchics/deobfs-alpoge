module
public import Proofs.commuting_derivations_height
import Proofs.product_formula_bound
import Proofs.monomial_height_derivations
import Proofs.valuation_ring_hom_properties_2
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois bounded_height_framework.diophantine_approximation_bounds.reduction_axioms
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup defect_quantity)
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (product_formula_axiom choose_witness)
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval curried_module)
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.Order (partial_power_product complementary_monomial_product)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P)
    (hab : a ≤ b) : main_estimates_and_descent b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (hx : bounded_dependence_with_constant a y x) (hab : a ≤ b) : bounded_dependence_with_constant b y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hab, hz⟩

private theorem structure_degree_bound_monotone (X : filtration_data_structure_submodule_filtration_floor_decomposition) {a b : ℕ} (hX : X.size_bound_class a) (hab : a ≤ b) : X.size_bound_class b := by
  have h : basis_structure a X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hX
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hab, fun j => approximation_monotone_in_degree_approximation_ring_operations (h.size.1 j) hab,
    fun l => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.1 l) hab, fun i => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.2 i) hab⟩

private theorem height_nonneg_height_reduction_main_theorem (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem mono_exponent_x (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g g' e e' : ℕ} {J : ℝ} (hX : X.valuation_compatibility_state_machine_expansion g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.valuation_compatibility_state_machine_expansion g' e' J := by
  obtain ⟨hs, ⟨ht₁, ht₂⟩, ⟨left_kernel_of_one_minus_eps, hc⟩, hgen⟩ := hX
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg e) left_kernel_of_one_minus_eps
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have coroot_commutes_with_other_e : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨structure_degree_bound_monotone X hs hg, ⟨fun l => (ht₁ l).trans (mul_le_mul_of_nonneg_right hg' j_squared_eq_neg_one),
    fun i => (ht₂ i).trans (mul_le_mul_of_nonneg_right hg' j_squared_eq_neg_one)⟩, ⟨coroot_commutes_with_other_e.trans left_kernel_of_one_minus_eps,
    fun k => le_trans (mul_le_mul_of_nonneg_right coroot_commutes_with_other_e (height_nonneg_height_reduction_main_theorem _)) (hc k)⟩,
    fun f hf => hgen f (approximation_monotone_in_degree_approximation_ring_operations hf he)⟩

private theorem finset_property_monotone (X : filtration_data_structure_submodule_filtration_floor_decomposition) {a b : ℕ} {Φ : Finset X.K} (hΦ : X.fiber_data_structure a Φ)
    (hab : a ≤ b) : X.fiber_data_structure b Φ :=
  ⟨⟨hΦ.1.1.trans hab, fun x hx => approximation_monotone_in_degree_approximation_ring_operations (hΦ.1.2 x hx) hab⟩, hΦ.2⟩

private theorem has_derivatives_monotone (X : filtration_data_structure_submodule_filtration_floor_decomposition) {a b : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (boolean_component_weight : X.vertical_independent a v) (hab : a ≤ b) : X.vertical_independent b v :=
  ⟨boolean_component_weight.1, boolean_component_weight.2.1, fun c i => approximation_monotone_in_degree_approximation_ring_operations (boolean_component_weight.2.2 c i) hab⟩

private def mk_alg_indep_extension (X : filtration_data_structure_submodule_filtration_floor_decomposition) (hind : AlgebraicIndependent ℚ X.y) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hind

private theorem height_bound_ring_operations {G : ℕ → ℕ} (hs : size_bound_class.entropy_admissibility G) (X : filtration_data_structure_submodule_filtration_floor_decomposition)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : bounded_dependence_with_constant d X.y a)
    (hb : bounded_dependence_with_constant d X.y b) :
    bounded_dependence_with_constant (G d) X.y (a * b) ∧ bounded_dependence_with_constant (G d) X.y a⁻¹ ∧
      bounded_dependence_with_constant (G d) X.y 0 ∧ bounded_dependence_with_constant (G d) X.y 1 := by
  obtain ⟨-, hmul, -, hinv, -, hint⟩ := hs.1 (mk_alg_indep_extension X hind) d a b ha hb
  have h0 := hint 0 (by simp)
  have h1 := hint 1 (by simpa using Nat.one_le_two_pow)
  simp only [Int.cast_zero, Int.cast_one] at h0 h1
  exact ⟨hmul, hinv, h0, h1⟩

private theorem height_bound_division {G : ℕ → ℕ} (hs : size_bound_class.entropy_admissibility G) (h_bounded : good_function_structure_probabilistic_independence_bounds G) (X : filtration_data_structure_submodule_filtration_floor_decomposition)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : bounded_dependence_with_constant d X.y a)
    (hb : bounded_dependence_with_constant d X.y b) : bounded_dependence_with_constant (G (G d)) X.y (a / b) := by
  have hi := (height_bound_ring_operations hs X hind hb hb).2.1
  rw [div_eq_mul_inv]
  exact (height_bound_ring_operations hs X hind (approximation_monotone_in_degree_approximation_ring_operations ha (h_bounded.lower_tail_sup d).le) hi).1

private theorem det_entries_in_growth_class {G : ℕ → ℕ} (hs : size_bound_class.entropy_admissibility G) (X : filtration_data_structure_submodule_filtration_floor_decomposition)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, bounded_dependence_with_constant d X.y (M a b)) : bounded_dependence_with_constant (G d) X.y M.det :=
  (hs.2.1 (mk_alg_indep_extension X hind) d (Fin r)).2 M (by simpa using hr) hM

private theorem inverse_matrix_entries_in_iterated_growth_class {G : ℕ → ℕ} (hs : size_bound_class.entropy_admissibility G) (h_bounded : good_function_structure_probabilistic_independence_bounds G) (X : filtration_data_structure_submodule_filtration_floor_decomposition)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, bounded_dependence_with_constant d X.y (M a b)) (a b : Fin r) : bounded_dependence_with_constant (G^[4] d) X.y (M⁻¹ a b) := by
  have hd : d ≤ G d := (h_bounded.lower_tail_sup d).le
  obtain ⟨-, -, h0, h1⟩ := height_bound_ring_operations hs X hind (hM a a) (hM a a)
  have hM' : ∀ p q, bounded_dependence_with_constant (G d) X.y (M p q) := fun p q => approximation_monotone_in_degree_approximation_ring_operations (hM p q) hd
  have height_bound_bilinear : ∀ p q, bounded_dependence_with_constant (G d) X.y (M.updateRow b (Pi.single a 1) p q) := by
    intro p q
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne q a with rfl | hq
      · simpa using h1
      · simpa [Pi.single_apply, hq] using h0
    · exact hM' p q
  have hadj := det_entries_in_growth_class hs X hind (hr.trans hd) _ height_bound_bilinear
  have det_bound_divisibility := det_entries_in_growth_class hs X hind (hr.trans hd) M hM'
  have hinv := (height_bound_ring_operations hs X hind det_bound_divisibility det_bound_divisibility).2.1
  have := (height_bound_ring_operations hs X hind hinv (approximation_monotone_in_degree_approximation_ring_operations hadj (h_bounded.lower_tail_sup _).le)).1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  exact this

private theorem monomial_degree_bound_derivation_lift_properties {σ ι : Type} (s : Finset ι) (l : ι → σ) (p : ι → ℕ) {d : ℕ}
    (hd : ∑ j ∈ s, p j ≤ d) :
    main_estimates_and_descent d (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) := by
  classical
  have e : (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (l j) (p j)) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.X_pow_eq_monomial
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ j ∈ s, ((MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ s, p j := Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      _ ≤ d := hd
  · rw [e, MvPolynomial.support_monomial]
    simpa [MvPolynomial.coeff_monomial] using Nat.one_le_two_pow

private theorem ratio_of_products_in_growth_class {G : ℕ → ℕ} (hs : size_bound_class.entropy_admissibility G) (E : alg_indep_data_algebraic_independence_bounding) {n d : ℕ}
    (t : Fin n → E.K) (height_of_finite_family_nonneg : ∀ j, t j ≠ 0) (htd : ∀ j, bounded_dependence_with_constant d E.y (t j)) (p q : Fin n → ℕ)
    (hp : ∑ j, p j ≤ d) (hq : ∑ j, q j ≤ d) :
    bounded_dependence_with_constant (G d) E.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := by
  have kernel_nonzero : (∏ j, t j ^ q j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (height_of_finite_family_nonneg j)
  refine (hs.2.1 E d (Fin n)).1 t _ htd
    ⟨_, _, monomial_degree_bound_derivation_lift_properties Finset.univ id p hp, monomial_degree_bound_derivation_lift_properties Finset.univ id q hq, ?_, ?_⟩
  · simpa only [map_prod, map_pow, MvPolynomial.aeval_X, id] using kernel_nonzero
  · simp only [map_prod, map_pow, MvPolynomial.aeval_X, id]
    field_simp

private theorem generated_from_subset_implies_membership {G : ℕ → ℕ} (h_intro_42 : derivation_valuation_bound_derivation_lift_properties G) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {L e r m : ℕ}
    (log_height_upper_bound_height_bounds_and_monotonicity : X.size_bound_class L) (h_support_finite_5 : m ≤ L) (bound_result : G L ≤ e) (hgen : exponent_bound_membership e X.y X.z)
    (v : Fin r → Derivation ℚ X.K X.K) (boolean_component_weight : X.vertical_independent L v) {x : X.K} (hx : bounded_dependence_with_constant L X.y x) :
    ∀ n ≤ m, ∀ a : Fin n → Fin r, product_eval (v ∘ a) x ∈ X.z.A := fun n hn a =>
  hgen _ (approximation_monotone_in_degree_approximation_ring_operations (h_intro_42 X L n (v ∘ a) x log_height_upper_bound_height_bounds_and_monotonicity (hn.trans h_support_finite_5)
    (fun b => ⟨boolean_component_weight.1 (a b), fun i => boolean_component_weight.2.2 (a b) i⟩) hx) bound_result)

private theorem valuation_of_truncated_product {K : Type} [Field K] (z : valuation_data_diophantine_approximation_framework_2 K ℚ) {n : ℕ} (t : Fin n → K)
    (ht : ∀ j, t j ∈ z.A) (k : ℕ) (T : Finset (Fin n)) :
    partial_power_product t k T ∈ z.A ∧
      z.val (partial_power_product t k T) = ∏ j, if j ∈ T then z.val (t j) ^ k else 1 := by
  unfold partial_power_product
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if j ∈ T then t j ^ k else 1) ∈ z.A :=
    fun j _ => by
      split_ifs
      · exact z.A.pow_mem (ht j) k
      · exact z.A.one_mem
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [valuation_algebraic_properties_and_monotonicity.val_finprod z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact valuation_algebraic_properties_and_monotonicity.val_preserves_nat_pow z (ht j) k
  · exact valuation_algebraic_properties_and_monotonicity.valuation_maps_one_to_one_valuation_ring_hom_and_derivations z

private theorem valuation_of_mixed_power_product {K : Type} [Field K] (z : valuation_data_diophantine_approximation_framework_2 K ℚ) (hz : is_closed_under_inverse z)
    {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ∈ z.A) (h0 : ∀ j, z.val (t j) ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) (b : Fin n → Fin k) :
    complementary_monomial_product t k T b ∈ z.A ∧ z.val (complementary_monomial_product t k T b) =
      ∏ j, if j ∈ T then (z.val (t j))⁻¹ ^ (k - (b j : ℕ)) else z.val (t j) ^ (b j : ℕ) := by
  unfold complementary_monomial_product
  have hinv := fun j => valuation_algebraic_properties_and_monotonicity.rel_inv_eq_inv_val z hz (ht j) (h0 j)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j ∈ T then (t j)⁻¹ ^ (k - (b j : ℕ)) else t j ^ (b j : ℕ)) ∈ z.A := fun j _ => by
    split_ifs
    · exact z.A.pow_mem (hinv j).1 _
    · exact z.A.pow_mem (ht j) _
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [valuation_algebraic_properties_and_monotonicity.val_finprod z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [valuation_algebraic_properties_and_monotonicity.val_preserves_nat_pow z (hinv j).1, (hinv j).2]
  · exact valuation_algebraic_properties_and_monotonicity.val_preserves_nat_pow z (ht j) _

private theorem valuation_commutes_with_matrix_multiplication {K : Type} [Field K] (z : valuation_data_diophantine_approximation_framework_2 K ℚ) {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) K) (hA : ∀ i j, A i j ∈ z.A) (hB : ∀ i j, B i j ∈ z.A) :
    (A * B).map z.val = A.map z.val * B.map z.val := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [valuation_algebraic_properties_and_monotonicity.val_sum_on_A z _ _ fun l _ => z.A.mul_mem (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ => valuation_algebraic_properties_and_monotonicity.valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hA i l) (hB l j)

private theorem bound_is_positive (μ : ℝ) (w : Option Nat.Primes) : 0 < height_bound_framework_2.bound μ w := by
  cases w <;> simp [height_bound_framework_2.bound, Real.exp_pos]

private theorem bound_power_identity (Λ μ : ℝ) (m : ℕ) (w : Option Nat.Primes) :
    height_bound_framework_2.bound (-Λ) w ^ m * height_bound_framework_2.bound μ w = height_bound_framework_2.bound (μ - m * Λ) w ^ 1 := by
  cases w with
  | none =>
    simp only [height_bound_framework_2.bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [height_bound_framework_2.bound]

private theorem log_summable_bounded_by_height (option_eval_helper : product_formula_axiom) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (weighted_norm_adelic_transcendence_setup w x))).Finite ∧
      ∑ᶠ w, Real.log (max 1 (weighted_norm_adelic_transcendence_setup w x)) ≤ ht x := by
  obtain ⟨complex_sign_to_zmod2, -, H_product_rule⟩ := option_eval_helper
  obtain ⟨hfin, hsum, hle⟩ := H_product_rule x hx
  have hpos : ∀ w, 0 < weighted_norm_adelic_transcendence_setup w x := fun w => by rw [← complex_sign_to_zmod2]; exact (choose_witness w).pos hx
  have key : ∀ w, Real.log (max 1 (weighted_norm_adelic_transcendence_setup w x)) =
      (Real.log (weighted_norm_adelic_transcendence_setup w x) + |Real.log (weighted_norm_adelic_transcendence_setup w x)|) / 2 := by
    intro w
    rcases le_total (weighted_norm_adelic_transcendence_setup w x) 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one, abs_of_nonpos (Real.log_nonpos (hpos w).le h1)]
      ring
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
  have h1 : (Function.support fun w => Real.log (max 1 (weighted_norm_adelic_transcendence_setup w x))) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset] at hw ⊢
    intro h0
    apply hw
    rw [key, h0]
    simp
  have h2 : (Function.support fun w => |Real.log (weighted_norm_adelic_transcendence_setup w x)|) ⊆ hfin.toFinset := by
    intro w hw
    simpa [Function.mem_support] using hw
  have h3 : (Function.support fun w => Real.log (weighted_norm_adelic_transcendence_setup w x)) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hfin.toFinset.finite_toSet.subset h1, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h1]
  rw [finsum_eq_sum_of_support_subset _ h3] at hsum
  rw [finsum_eq_sum_of_support_subset _ h2] at hle
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
  linarith

theorem main_result_derivation_lift_properties : lift_preserves_derivation_lift_properties_7 := by
  intro option_eval_helper leading G G' hG hs complex_sign_to_zmod2 homogeneous_poly_deriv_at_zero hvol h_intro_42 degree_bound_eq_2 X E Φ r n k m g v i y Λ η J h_val_compat_2 hΦ
    h_generic h_sum_bound_8 h_bound_j h_rho_short hy ideal_restriction_norm_bound kernel_nonzero
  classical
  have h_bounded : good_function_structure_probabilistic_independence_bounds G := hG.1
  have h_pos_zero_two : ∀ j ≤ 99, G^[j] g ≤ G' g := fun j hj => hG.le le_rfl hj
  have hmono : ∀ {j j' : ℕ}, j ≤ j' → G^[j] g ≤ G^[j'] g := fun h => h_bounded.iterate_monotone_in_exponent_height_bounds_transfer h le_rfl
  have log_height_upper_bound_height_bounds_and_monotonicity : X.size_bound_class g := h_val_compat_2.1
  have hind : AlgebraicIndependent ℚ X.y := (log_height_upper_bound_height_bounds_and_monotonicity : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w).indep
  have hsg : X.s ≤ g := by have := (log_height_upper_bound_height_bounds_and_monotonicity : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w).card_le; omega
  have hgen : exponent_bound_membership (G' g) X.y X.z := h_val_compat_2.2.2.2
  have h_valuation_compat : ∀ j ≤ 98, X.valuation_compatibility_state_machine_expansion (G^[j] g) (G (G^[j] g)) J := fun j hj =>
    mono_exponent_x X h_val_compat_2 (h_bounded.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg j g)
      (by rw [← Function.iterate_succ_apply' G j g]; exact h_pos_zero_two _ (by omega))
  have valuation_compat_2 : X.valuation_compatibility_state_machine_expansion g (G g) J := h_valuation_compat 0 (by omega)
  have derivative_zero_2 := homogeneous_poly_deriv_at_zero X g (Fin r) v log_height_upper_bound_height_bounds_and_monotonicity h_generic
  have hrs : r ≤ X.s := by simpa using derivative_zero_2.1
  set t : Fin n → X.K := X.T ∘ i with t_def
  have h_mem_phi : ∀ j, t j ∈ Φ := fun j => (hΦ.2.2 (i j)).1
  have height_of_finite_family_nonneg : ∀ j, t j ≠ 0 := fun j => hΦ.2.1 _ (h_mem_phi j)
  have divisibility_property_for_object : ∀ j, bounded_dependence_with_constant g X.y (t j) := fun j => hΦ.1.2 _ (h_mem_phi j)
  have htA : ∀ j, t j ∈ X.z.A := fun j => X.mem.2.2 (i j)
  have h_v_ne_zero : ∀ j, X.z.val (t j) ≠ 0 := fun j => ((complex_sign_to_zmod2 X g J).2 valuation_compat_2 (t j) (divisibility_property_for_object j)).1 (height_of_finite_family_nonneg j)
  have hnk : n * k ≤ G^[1] g := h_bounded.entropy_subadditive (i := 0) (by simp; omega) (by simp; omega)
  have hsum : ∀ p : Fin n → ℕ, (∀ j, p j ≤ k) → ∑ j, p j ≤ G^[1] g := fun p hp =>
    le_trans (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hp j) hnk
  have h_bounded_dependence_7 : ∀ j, bounded_dependence_with_constant (G^[1] g) X.y (t j) := fun j =>
    approximation_monotone_in_degree_approximation_ring_operations (divisibility_property_for_object j) (h_bounded.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g)
  have bounded_coefficient_sum_2 : ∀ p q : Fin n → ℕ, (∀ j, p j ≤ k) → (∀ j, q j ≤ k) →
      bounded_dependence_with_constant (G^[7] g) X.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := fun p q hp hq =>
    approximation_monotone_in_degree_approximation_ring_operations (ratio_of_products_in_growth_class hs (mk_alg_indep_extension X hind) t height_of_finite_family_nonneg h_bounded_dependence_7 p q (hsum p hp) (hsum q hq))
      (by rw [← Function.iterate_succ_apply' G 1 g]; exact hmono (by norm_num))
  have h_pow_in_l : ∀ b : Fin n → Fin k, bounded_dependence_with_constant (G^[7] g) X.y (curried_module t b) := fun b => by
    have := bounded_coefficient_sum_2 (fun j => b j) (fun _ => 0) (fun j => (b j).isLt.le) (fun _ => Nat.zero_le _)
    simpa [curried_module] using this
  have h_bounded_dependence_9 : ∀ T : Finset (Fin n), bounded_dependence_with_constant (G^[7] g) X.y (partial_power_product t k T)⁻¹ := fun T => by
    have := bounded_coefficient_sum_2 (fun _ => 0) (fun j => if j ∈ T then k else 0) (fun _ => Nat.zero_le _)
      (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then k else 0)) = partial_power_product t k T := by
      unfold partial_power_product
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at this
    simpa using this
  have h_finset_forall : ∀ (T : Finset (Fin n)) (b : Fin n → Fin k),
      bounded_dependence_with_constant (G^[7] g) X.y (complementary_monomial_product t k T b) := fun T b => by
    have := bounded_coefficient_sum_2 (fun j => if j ∈ T then 0 else b j) (fun j => if j ∈ T then k - b j else 0)
      (fun j => by have := (b j).isLt; split_ifs <;> omega) (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then 0 else (b j : ℕ))) /
        (∏ j, t j ^ (if j ∈ T then k - (b j : ℕ) else 0)) = complementary_monomial_product t k T b := by
      unfold complementary_monomial_product
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [inv_pow]
    rwa [e] at this
  have hMf : ∀ f : X.K, f ∈ Φ → ∀ a, bounded_dependence_with_constant (G^[3] g) X.y (v a f / f) := fun f hf a =>
    height_bound_division hs h_bounded X hind (derivative_zero_2.2.1 a f (hΦ.1.2 f hf))
      (approximation_monotone_in_degree_approximation_ring_operations (hΦ.1.2 f hf) (h_bounded.lower_tail_sup g).le)
  have intertwining_data : G^[7] g ≤ G' g := h_pos_zero_two 7 (by norm_num)
  have g_in_closure : g ≤ G^[7] g := h_bounded.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 7 g
  have bounded_dep_implies_mem : ∀ x, bounded_dependence_with_constant (G^[7] g) X.y x → x ∈ X.z.A := fun x hx =>
    hgen x (approximation_monotone_in_degree_approximation_ring_operations hx intertwining_data)
  have h_size_param_iter : X.size_bound_class (G^[7] g) := structure_degree_bound_monotone X log_height_upper_bound_height_bounds_and_monotonicity g_in_closure
  have admissible_iterated : X.vertical_independent (G^[7] g) v := has_derivatives_monotone X h_generic g_in_closure
  have h_quadratic_form_lattice_bounds : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have bounded_dep_prop : ∀ {x : X.K}, bounded_dependence_with_constant (G^[7] g) X.y x → ∀ n' ≤ m, ∀ a : Fin n' → Fin r,
      product_eval (v ∘ a) x ∈ X.z.A := fun hx =>
    generated_from_subset_implies_membership h_intro_42 X h_size_param_iter (by omega) (by rw [h_quadratic_form_lattice_bounds]; exact h_pos_zero_two 8 (by norm_num)) hgen v admissible_iterated hx
  obtain ⟨e, he, h_approx_cond_2⟩ := h_rho_short
  obtain ⟨I, hI⟩ := bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.Order.nonsingular_matrix_nonvanishing e he
    (fun a : Fin m → Fin r => ∑ b, y b * X.z.val (product_eval (v ∘ a) (curried_module t b))) kernel_nonzero
  set θ : ℚ :=
    ∑ a : Fin m → Fin r, (∏ j, e (I j) (a j)) * ∑ b, y b * X.z.val (product_eval (v ∘ a) (curried_module t b))
    with hθ
  have h_siegel_exists : θ ≠ 0 := hI
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => complementary_monomial_product t k p.1 p.2
  have h_card_sum_4 : S.card ≤ G^[7] g := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    exact (h_bounded.entropy_subadditive (i := 1) (h_bounded.two_pow_le_next_iterate (i := 0) (by simp; omega))
      (h_bounded.two_pow_q_le_C (i := 0) (by simp; omega) (by simp; omega))).trans (hmono (by norm_num))
  obtain ⟨Φ', diagonalize_cover_result, hsub, h_submodule_pow_le⟩ := degree_bound_eq_2 X E Φ S r m (G^[7] g) v J (h_valuation_compat 7 (by norm_num))
    (finset_property_monotone X hΦ g_in_closure) admissible_iterated ⟨h_card_sum_4, fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact h_finset_forall p.1 p.2⟩ (by omega)
  obtain ⟨hv₁, h_compatibility, -, -⟩ := hvol X E Φ g (Fin r) v J valuation_compat_2 hΦ h_generic
  obtain ⟨hv', h_frobenius, -, -⟩ := hvol X E Φ' (G (G^[7] g)) (Fin r) v J
    (by rw [h_quadratic_form_lattice_bounds]; exact h_valuation_compat 8 (by norm_num)) diagonalize_cover_result
    (has_derivatives_monotone X h_generic (by rw [h_quadratic_form_lattice_bounds]; exact h_bounded.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 8 g))
  refine ⟨Φ', finset_property_monotone X diagonalize_cover_result (by rw [h_quadratic_form_lattice_bounds]; exact h_pos_zero_two 8 (by norm_num)), hsub, ?_⟩
  have pos_log_bound : ∀ w x, choose_witness w x = weighted_norm_adelic_transcendence_setup w x := option_eval_helper.1
  have trivial_property_holds_group_action_eigenspace : ∀ w x, 0 ≤ weighted_norm_adelic_transcendence_setup w x := fun w x => by rw [← pos_log_bound]; exact (choose_witness w).nonneg _
  let alpha_mul_w_zero : Option Nat.Primes → ℝ := fun w => X.max_det_norm E Φ v w ^ 2 ^ m
  let w_fn : Option Nat.Primes → ℝ := fun w =>
    X.max_det_norm E Φ' v w ^ 2 ^ m * ∏ j, max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val (t j))) ^ k
  have hM : ∀ w, 0 < ∏ j, max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val (t j))) ^ k :=
    fun w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hloc : ∀ w, 0 < alpha_mul_w_zero w ∧ 0 < w_fn w ∧ weighted_norm_adelic_transcendence_setup w θ * alpha_mul_w_zero w ≤
      defect_quantity (choose_witness w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        height_bound_framework_2.bound (k * J - m * Λ) w ^ 1 * w_fn w := by
    intro w
    have hV₁ := (hv₁ w).1
    have hV' := (hv' w).1
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM w), ?_⟩
    obtain ⟨f, C, hf, h_span_insert, hW⟩ := h_submodule_pow_le w
    set Mf : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a q => v a (f q) / f q with h_matrix_def
    have h_bounded_dep_18 : ∀ p q, bounded_dependence_with_constant (G^[3] g) X.y (Mf p q) := fun p q => hMf (f q) (hf q).1 p
    have h_inv_eq_left_inv : Mf⁻¹ = C := Matrix.inv_eq_left_inv h_span_insert
    have h_bounded_dep : ∀ p q, bounded_dependence_with_constant (G^[7] g) X.y (C p q) := fun p q => by
      rw [← h_inv_eq_left_inv]
      have := inverse_matrix_entries_in_iterated_growth_class hs h_bounded X hind (d := G^[3] g)
        ((hrs.trans hsg).trans (h_bounded.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 g)) Mf h_bounded_dep_18 p q
      rwa [← Function.iterate_add_apply] at this
    have h_in_z_a : ∀ p q, Mf p q ∈ X.z.A := fun p q =>
      bounded_dep_implies_mem _ (approximation_monotone_in_degree_approximation_ring_operations (h_bounded_dep_18 p q) (hmono (by norm_num)))
    have hCA : ∀ p q, C p q ∈ X.z.A := fun p q => bounded_dep_implies_mem _ (h_bounded_dep p q)
    set s : Matrix (Fin r) (Fin r) ℚ := e * Mf.map X.z.val with h_s_def
    have hsq : ∀ I' q, s I' q = Matrix.mulVec e (X.row v (f q)) I' := by
      intro I' q
      simp [h_s_def, h_matrix_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, filtration_data_structure_submodule_filtration_floor_decomposition.row]
    have transcendence_linear_dependence_from_unique_derivation : e = s * C.map X.z.val := by
      rw [h_s_def, Matrix.mul_assoc, ← valuation_commutes_with_matrix_multiplication X.z Mf C h_in_z_a hCA, mul_eq_one_comm.1 h_span_insert,
        Matrix.map_one _ (valuation_algebraic_properties_and_monotonicity.valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations X.z) (valuation_algebraic_properties_and_monotonicity.valuation_maps_one_to_one_valuation_ring_hom_and_derivations X.z), Matrix.mul_one]
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < weighted_norm_adelic_transcendence_setup w (X.z.val (t j))
    have hsn_consequence : ∀ j, j ∈ T ↔ 1 < weighted_norm_adelic_transcendence_setup w (X.z.val (t j)) := fun j => by simp [T]
    have val_trunc_prod := valuation_of_truncated_product X.z t htA k T
    have h_ne_zero_2 : X.z.val (partial_power_product t k T) ≠ 0 := by
      rw [val_trunc_prod.2]
      exact Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · exact pow_ne_zero _ (h_v_ne_zero j)
        · exact one_ne_zero
    have h_val_preserves_inv := valuation_algebraic_properties_and_monotonicity.rel_inv_eq_inv_val X.z X.isLocal val_trunc_prod.1 h_ne_zero_2
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ b, (partial_power_product t k T)⁻¹ * curried_module t b = complementary_monomial_product t k T b := fun b => by
      rw [bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.Order.monomial_factorization_monomial_factorization_and_height_bounds t height_of_finite_family_nonneg T b,
        inv_mul_cancel_left₀ (bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.Order.partial_power_product_nonzero t height_of_finite_family_nonneg k T)]
    have v_le_bound_expr : ∀ κ : Fin m → Fin r, ∑ α : Fin m → Fin r, (∏ j, C.map X.z.val (κ j) (α j)) *
        ∑ b, y b * X.z.val (product_eval (v ∘ α) (curried_module t b)) = X.z.val (partial_power_product t k T) *
          ∑ b, y b * X.z.val (product_eval (fun j => ∑ q, C (κ j) q • v q) (complementary_monomial_product t k T b)) := by
      intro κ
      have hmem : ∀ n' ≤ m, ∀ α : Fin n' → Fin r, product_eval (v ∘ α) (partial_power_product t k T)⁻¹ ∈ X.z.A ∧
          (∀ j q, product_eval (v ∘ α) (C (κ j) q) ∈ X.z.A) ∧ ∀ b, product_eval (v ∘ α) (curried_module t b) ∈ X.z.A :=
        fun n' hn' α => ⟨bounded_dep_prop (h_bounded_dependence_9 T) n' hn' α, fun j q => bounded_dep_prop (h_bounded_dep _ _) n' hn' α,
          fun b => bounded_dep_prop (h_pow_in_l b) n' hn' α⟩
      have hlead := leading X.K (Fin n → Fin k) X.z r m v (fun j q => C (κ j) q)
        (partial_power_product t k T)⁻¹ (fun b => curried_module t b) y hmem ideal_restriction_norm_bound
      simp only [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h_val_preserves_inv.2] at hlead
      simp only [Matrix.map_apply]
      rw [hlead, mul_inv_cancel_left₀ h_ne_zero_2]
    have exp_nilpotent_intertiner : θ = ∑ κ : Fin m → Fin r, (∏ j, s (I j) (κ j)) * (X.z.val (partial_power_product t k T) *
        ∑ b, y b * X.z.val (product_eval (fun j => ∑ q, C (κ j) q • v q) (complementary_monomial_product t k T b))) := by
      rw [hθ, transcendence_linear_dependence_from_unique_derivation]
      refine (bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.Order.matrix_product_sum_decomposition s (C.map X.z.val)
        (fun α => ∑ b, y b * X.z.val (product_eval (v ∘ α) (curried_module t b))) I).trans ?_
      exact Finset.sum_congr rfl fun κ _ => congrArg ((∏ j, s (I j) (κ j)) * ·) (v_le_bound_expr κ)
    have valuation_ring_hom_prop : ∀ b, weighted_norm_adelic_transcendence_setup w (X.z.val (complementary_monomial_product t k T b)) ≤ 1 := by
      intro b
      rw [(valuation_of_mixed_power_product X.z X.isLocal t htA h_v_ne_zero k T b).2, ← pos_log_bound, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (choose_witness w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, map_inv₀, pos_log_bound]
        exact pow_le_one₀ (inv_nonneg.2 (trivial_property_holds_group_action_eigenspace _ _)) (inv_le_one_of_one_le₀ ((hsn_consequence j).1 hj).le)
      · rw [map_pow, pos_log_bound]
        exact pow_le_one₀ (trivial_property_holds_group_action_eigenspace _ _) (not_lt.1 fun h1 => hj ((hsn_consequence j).2 h1))
    have hG : choose_witness w (X.z.val (partial_power_product t k T)) =
        ∏ j, max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val (t j))) ^ k := by
      rw [val_trunc_prod.2, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, pos_log_bound, max_eq_right ((hsn_consequence j).1 hj).le]
      · rw [map_one, max_eq_left (not_lt.1 fun h1 => hj ((hsn_consequence j).2 h1)), one_pow]
    have h_prod_bound_3 : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        choose_witness w (X.z.val (product_eval (fun j => ∑ q, C (κ j) q • v q) (complementary_monomial_product t k T b))) ≤
          X.max_det_norm E Φ' v w ^ 2 ^ m / X.max_det_norm E Φ v w ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), pos_log_bound]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (valuation_ring_hom_prop b) κ
    have hP : ∀ (κ : Fin m → Fin r) j, choose_witness w (s (I j) (κ j)) ≤ height_bound_framework_2.bound (-Λ) w :=
      fun κ j => by
        rw [hsq, pos_log_bound]
        exact h_approx_cond_2 w (f (κ j)) (hf _).1 (hf _).2 (I j)
    have hY : ∀ b, choose_witness w (y b) ≤ height_bound_framework_2.bound (k * J) w := fun b => by
      rw [pos_log_bound]
      exact hy w b
    have hb := bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.Order.abs_val_product_sum_bound (choose_witness w) (fun κ j => s (I j) (κ j))
      (X.z.val (partial_power_product t k T)) y
      (fun κ b => X.z.val (product_eval (fun j => ∑ q, C (κ j) q • v q) (complementary_monomial_product t k T b)))
      _ _ _ (bound_is_positive _ w).le (bound_is_positive _ w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY h_prod_bound_3
    rw [hG] at hb
    have hV0 : X.max_det_norm E Φ v w ^ 2 ^ m ≠ 0 := (pow_pos hV₁ _).ne'
    show weighted_norm_adelic_transcendence_setup w θ * X.max_det_norm E Φ v w ^ 2 ^ m ≤
      defect_quantity (choose_witness w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        height_bound_framework_2.bound (k * J - m * Λ) w ^ 1 *
          (X.max_det_norm E Φ' v w ^ 2 ^ m * ∏ j, max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val (t j))) ^ k)
    rw [← pos_log_bound, exp_nilpotent_intertiner, ← bound_power_identity]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = _ := by
        field_simp
  have gen_set_finite : (Function.support fun w => Real.log (alpha_mul_w_zero w)).Finite := h_compatibility.subset fun w hw => by
    simp only [Function.mem_support, alpha_mul_w_zero, Real.log_pow] at hw ⊢
    exact fun h0 => hw (by rw [h0, mul_zero])
  have l_le_l_plus_kq := fun j => log_summable_bounded_by_height option_eval_helper (h_v_ne_zero j)
  have h_sum_elim_eq : (fun w => Real.log (w_fn w)) = fun w =>
      ((2 ^ m : ℕ) : ℝ) * Real.log (X.max_det_norm E Φ' v w) +
        (k : ℝ) * ∑ j, Real.log (max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val (t j)))) := by
    funext w
    simp only [w_fn]
    rw [Real.log_mul (pow_ne_zero _ (hv' w).1.ne') (hM w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  obtain ⟨h_finite_sum_bound, h_finsum_linear⟩ := bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.Order.finsum_linear_combination _ _ (((2 ^ m : ℕ) : ℝ))
    (k : ℝ) h_frobenius fun j => (l_le_l_plus_kq j).1
  rw [← h_sum_elim_eq] at h_finite_sum_bound h_finsum_linear
  have sum_swap_2 : ∑ᶠ w, Real.log (alpha_mul_w_zero w) = ((2 ^ m : ℕ) : ℝ) * X.atom_2 E Φ v := by
    simp only [alpha_mul_w_zero, Real.log_pow]
    rw [filtration_data_structure_submodule_filtration_floor_decomposition.atom_2, mul_finsum]
  have key := valuation_section_main_result option_eval_helper alpha_mul_w_zero w_fn _ _ 1 θ h_siegel_exists gen_set_finite h_finite_sum_bound hloc
  rw [sum_swap_2, h_finsum_linear] at key
  have term_afjaeg : ∑ j, ∑ᶠ w, Real.log (max 1 (weighted_norm_adelic_transcendence_setup w (X.z.val (t j)))) ≤ n * (η * J) := by
    calc _ ≤ ∑ _j : Fin n, η * J := Finset.sum_le_sum fun j _ => (l_le_l_plus_kq j).2.trans (h_bound_j (i j))
      _ = n * (η * J) := by simp
  have hN : ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) ≤ G' g := by
    have h1 : r ^ m * k ^ n ≤ G' g :=
      (h_bounded.entropy_subadditive (i := 1) (h_bounded.two_pow_q_le_C (i := 0) (by simp; omega) (by simp; omega))
        (h_bounded.two_pow_q_le_C (i := 0) (by simp; omega) (by simp; omega))).trans (h_pos_zero_two 2 (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * (1 + n * η) * J = k * J + k * (n * (η * J)) := by ring
  have h_lub_eq_eval : ∑ᶠ w, Real.log (X.max_det_norm E Φ' v w) = X.atom_2 E Φ' v := rfl
  rw [h_lub_eq_eval] at key
  rw [e1, mul_sub]
  push_cast at key
  linarith [mul_le_mul_of_nonneg_left term_afjaeg hk]

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
