module
public import Proofs.alg_indep_conditions

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem growth_fn_self_le (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : main_estimates_and_descent e Q)
    (he : e ≤ e') : main_estimates_and_descent e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {a : K} {e e' : ℕ}
    (h : bounded_dependence_with_constant e y a) (he : e ≤ e') : bounded_dependence_with_constant e' y a := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb he, hz⟩

private theorem degree_bound_of_one_degree_valuation_growth_lemmas {σ : Type} (e : ℕ) : main_estimates_and_descent e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem approximation_product_height_bound_implication_chain (hS : bounded_complexity_framework.entropy_admissibility G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a b : P.K} (ha : bounded_dependence_with_constant e (P.x ∘ T) a) (hb : bounded_dependence_with_constant e (P.x ∘ T) b) :
    bounded_dependence_with_constant (G e) (P.x ∘ T) (a * b) :=
  (hS.1 (alg_indep_from_pair P T hind) e a b ha hb).2.1

private theorem inverse_of_approximation (hS : bounded_complexity_framework.entropy_admissibility G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : bounded_dependence_with_constant e (P.x ∘ T) a) : bounded_dependence_with_constant (G e) (P.x ∘ T) a⁻¹ :=
  (hS.1 (alg_indep_from_pair P T hind) e a a ha ha).2.2.2.1

private theorem small_integer (hS : bounded_complexity_framework.entropy_admissibility G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : bounded_dependence_with_constant e (P.x ∘ T) a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ e) :
    bounded_dependence_with_constant (G e) (P.x ∘ T) (m : P.K) :=
  (hS.1 (alg_indep_from_pair P T hind) e a a ha ha).2.2.2.2.2 m hm

theorem denominator_product_formula (hD : height_bound_implication_chain.pair_orthogonality_condition P T) :
    P.determinant_ratio (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := by
  classical
  have hM : (Matrix.of fun i j => P.shift_deriv j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hD i i]
    · simp [hD i j, h]
  rw [Pair.determinant_ratio, hM, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem iterated_map_valuation_membership (hG : good_function_structure_probabilistic_independence_bounds G) (hS : bounded_complexity_framework.entropy_admissibility G) (hP : pair_good_condition g P T)
    (hD : height_bound_implication_chain.pair_orthogonality_condition P T) {t : ℕ} (u : Fin t → P.K) (hu : ∀ l, bounded_rational_expression g P.x (u l)) :
    (∀ b, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (P.x b) ∧ bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (P.x b)⁻¹) ∧
    (∀ i b, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (P.x i / P.x b)) ∧
    (∀ l, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (u l) ∧ bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (u l)⁻¹) ∧
    (∀ I I' : Fin P.n → Fin t, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (P.determinant_ratio (u ∘ I)) ∧
      bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (P.determinant_ratio (u ∘ I))⁻¹ ∧
      bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (P.determinant_ratio (u ∘ I') / P.determinant_ratio (u ∘ I))) ∧
    ∀ j b, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
      bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ := by
  classical
  obtain ⟨hMr, hind, hx, hg⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have hm_root : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  have hr : 0 < P.r := by obtain ⟨j, -⟩ := P.proper; exact Fin.pos j
  have h0 : g ≤ G g := growth_fn_self_le hG g
  have h1 : G g ≤ G^[2] g := growth_fn_self_le hG _
  have h2 : G^[2] g ≤ G^[3] g := growth_fn_self_le hG _
  have h3 : G^[3] g ≤ G^[4] g := growth_fn_self_le hG _
  have h4 : G^[4] g ≤ G^[5] g := growth_fn_self_le hG _
  have h5 : G^[5] g ≤ G^[6] g := growth_fn_self_le hG _
  have hn : P.n ≤ G g := by omega
  have hx1 : ∀ b, bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x b) := fun b => evaluation_divisibility_monotone (hx b) h0
  have hxi : ∀ b, bounded_dependence_with_constant (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => inverse_of_approximation hS hind (hx b)
  have log_height_rational_bound : ∀ i b, bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (P.x i / P.x b) := fun i b => by
    rw [div_eq_mul_inv]; exact approximation_product_height_bound_implication_chain hS hind (hx1 i) (hxi b)
  have hu1 : ∀ l, bounded_dependence_with_constant (G g) (P.x ∘ T) (u l) := fun l =>
    (hS.2.1 (alg_indep_from_pair P T hind) g (Fin (P.M + 1))).1 P.x (u l) hx (hu l)
  have hui : ∀ l, bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (u l)⁻¹ := fun l => inverse_of_approximation hS hind (hu1 l)
  have weighted_monomial_function :
      ∀ j, (alg_indep_from_pair P T hind).good_tuple_structure_truncated_gauge_approximation (G g) (fun i => P.shift_deriv j ((alg_indep_from_pair P T hind).y i)) := by
    intro j
    refine ⟨?_, (Fintype.card_fin P.n).le.trans hn, fun l => ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      rw [Fintype.card_fin]; exact hn
    change bounded_dependence_with_constant (G g) (P.x ∘ T) (P.shift_deriv j (P.x (T l)))
    rw [hD l j]
    split_ifs
    · simpa using small_integer hS hind (hx 0) 1 (by simpa using Nat.one_le_two_pow)
    · simpa using small_integer hS hind (hx 0) 0 (by simp)
  have hdu : ∀ j l, bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (P.shift_deriv j (u l)) := fun j l =>
    hS.2.2.2.2.2.2.2.1 (alg_indep_from_pair P T hind) (G g) (P.shift_deriv j) (u l) (weighted_monomial_function j) (hu1 l)
  have h_p_divides : ∀ (I : Fin P.n → Fin t) i j,
      bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (P.shift_deriv j ((u ∘ I) i) / (u ∘ I) i) := fun I i j => by
    rw [div_eq_mul_inv]; exact approximation_product_height_bound_implication_chain hS hind (hdu j _) (hui _)
  have det_ratio_eq : ∀ I : Fin P.n → Fin t, bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio (u ∘ I)) :=
    fun I => (hS.2.1 (alg_indep_from_pair P T hind) (G^[3] g) (Fin P.n)).2 _
      (by rw [Fintype.card_fin]; omega) (fun i j => h_p_divides I i j)
  have h_bounded_dep_iter : ∀ I : Fin P.n → Fin t, bounded_dependence_with_constant (G^[5] g) (P.x ∘ T) (P.determinant_ratio (u ∘ I))⁻¹ :=
    fun I => inverse_of_approximation hS hind (det_ratio_eq I)
  have group_convolution_form : ∀ j b, bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) :=
    fun j b => (hS.2.1 (alg_indep_from_pair P T hind) (G^[2] g) (Fin (P.M + 1))).1 (fun i => P.x i / P.x b) _
      (fun i => log_height_rational_bound i b)
      ⟨P.g j, 1, poly_degree_monotone_algebraic_independence_bounding (hg j) (by omega), degree_bound_of_one_degree_valuation_growth_lemmas _, by simp,
        by rw [map_one]; exact one_mul _⟩
  have h_bounded_dependence_3 : ∀ j b, bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ :=
    fun j b => inverse_of_approximation hS hind (group_convolution_form j b)
  refine ⟨fun b => ⟨evaluation_divisibility_monotone (hx b) (by omega), evaluation_divisibility_monotone (hxi b) (by omega)⟩,
    fun i b => evaluation_divisibility_monotone (log_height_rational_bound i b) (by omega),
    fun l => ⟨evaluation_divisibility_monotone (hu1 l) (by omega), evaluation_divisibility_monotone (hui l) (by omega)⟩,
    fun I I' => ⟨evaluation_divisibility_monotone (det_ratio_eq I) (by omega), evaluation_divisibility_monotone (h_bounded_dep_iter I) (by omega), ?_⟩,
    fun j b => ⟨evaluation_divisibility_monotone (group_convolution_form j b) (by omega),
      evaluation_divisibility_monotone (h_bounded_dependence_3 j b) (by omega)⟩⟩
  rw [div_eq_mul_inv]
  exact approximation_product_height_bound_implication_chain hS hind (evaluation_divisibility_monotone (det_ratio_eq I') h4) (h_bounded_dep_iter I)

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
