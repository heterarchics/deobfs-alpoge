module
public import Proofs.iterated_growth_bound
public import Proofs.integrality_log_derivative
public import Proofs.algebraic_independence_degree_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.height_bound_counting_lift
open bounded_height_framework.derivation_valuation_main.integral_log_derivative

theorem galois_invariant_implies_alg_closed_kahler_derivation_valuation_main : aeval_injectivity_and_height_bounds := by
  intro degree_bound_eq_2 G G' hlift f_is_additive main_result_height_bound_roth_theorem_6 iterated_g_twice E O g γ ι _ c ξ R hO hc hR
  have hG := hlift.1
  have up : ∀ {i : ℕ} {z : E.K}, i ≤ 99 → bounded_dependence_with_constant (G^[i] g) E.y z → bounded_dependence_with_constant (G' g) E.y z :=
    fun hi hz => evaluation_divisibility_monotone (hlift.le le_rfl hi) hz
  have coef : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {i : ℕ} {a : E.K}, i ≤ 98 →
      a ∈ gen c → bounded_dependence_with_constant (G^[i] g) E.y a → (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a) := by
    intro D hD i a hi ha log_height_upper_bound_height_bounds_and_monotonicity
    have hinv : bounded_dependence_with_constant (G^[i + 1] g) E.y a⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (f_is_additive.1 E _ a a log_height_upper_bound_height_bounds_and_monotonicity log_height_upper_bound_height_bounds_and_monotonicity).2.2.2.1
    refine ⟨?_, (hR.2.2.2 D hD).2 a ha (up (by omega) log_height_upper_bound_height_bounds_and_monotonicity)⟩
    rcases O.mem_or_inv_mem a with h | h
    · exact Or.inl (hR.2.2.1 a ha (up (by omega) log_height_upper_bound_height_bounds_and_monotonicity) h)
    · exact Or.inr (hR.2.2.1 a⁻¹ (inv_mem ha) (up (by omega) hinv) h)
  have nonvanishing_log_representation : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : E.K,
      IsAlgebraic (gen c) x → bounded_dependence_with_constant g E.y x → IsIntegral R (D x / x) := by
    intro D hD x hxa log_height_upper_bound_height_bounds_and_monotonicity
    by_cases hx : x = 0
    · rw [hx, div_zero]
      exact isIntegral_zero
    have hxi := hxa.isIntegral
    obtain ⟨total_coeff_degree, hPc⟩ := iterated_g_twice E g γ c x hc log_height_upper_bound_height_bounds_and_monotonicity hxa
    set p := (minpoly (gen c) x).map (algebraMap (gen c) E.K) with min_fac_def
    have hpx : p.eval x = 0 := by rw [min_fac_def, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    have hpd : p.derivative.eval x = Polynomial.aeval x (minpoly (gen c) x).derivative := by
      rw [min_fac_def, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact (minpoly.irreducible hxi).separable.aeval_derivative_ne_zero (minpoly.aeval _ x)
    have beta_ne_zero_2 : x * p.derivative.eval x ≠ 0 := mul_ne_zero hx hd
    have bounded_dep_iterate : bounded_dependence_with_constant (G^[3] g) E.y (x * p.derivative.eval x)⁻¹ := by
      have hle : p.natDegree ≤ G g := by rw [min_fac_def, Polynomial.natDegree_map]; exact total_coeff_degree
      have h2 : G^[2] g = G (G g) := rfl
      have h_det_norm_lower_bound : 2 * (G g + 2) ≤ G^[2] g := by
        have h4 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [h2]
        nlinarith [hG.2 (G g)]
      have hw : ∀ l, bounded_dependence_with_constant (G^[2] g) E.y ((fun o : Option ℕ => o.elim x p.coeff) l) := by
        rintro (_ | n)
        · exact evaluation_divisibility_monotone (hG.le_iterate_self 2 g) log_height_upper_bound_height_bounds_and_monotonicity
        · refine evaluation_divisibility_monotone (hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl) ?_
          show bounded_dependence_with_constant (G^[1] g) E.y (((minpoly (gen c) x).map (algebraMap (gen c) E.K)).coeff n)
          rw [Polynomial.coeff_map]
          exact hPc n
      rw [Function.iterate_succ_apply']
      refine (f_is_additive.2.1 E (G^[2] g) (Option ℕ)).1 _ _ hw
        ⟨1, aux_mvarpoly_sum (p.natDegree + 1), ⟨by simp, ?_⟩, ?_, ?_, ?_⟩
      · rw [← C_1, C_apply, norm_monomial]
        exact Nat.one_le_two_pow
      · obtain ⟨h1, h3⟩ := aux_mvarpoly_degree_and_coeff_bound (p.natDegree + 1)
        refine ⟨h1.trans (by omega), h3.trans ?_⟩
        calc (p.natDegree + 1) * (p.natDegree + 1) ≤ 2 ^ (p.natDegree + 1) * 2 ^ (p.natDegree + 1) :=
              Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.lt_two_pow_self).le
          _ = 2 ^ (p.natDegree + 1 + (p.natDegree + 1)) := (pow_add _ _ _).symm
          _ ≤ 2 ^ G^[2] g := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [aeval_aux_equals_x_times_derivative]
        exact beta_ne_zero_2
      · rw [aeval_aux_equals_x_times_derivative, map_one, mul_inv_cancel₀ beta_ne_zero_2]
    have gen_is_algebraic : IsAlgebraic (gen c) (x * p.derivative.eval x)⁻¹ := by
      refine IsAlgebraic.inv ?_
      have hmem : x * p.derivative.eval x ∈ Algebra.adjoin (gen c) {x} := by
        rw [hpd]
        exact mul_mem (Algebra.subset_adjoin rfl) (Polynomial.aeval_mem_adjoin_singleton _ _)
      exact (IsIntegral.of_mem_of_fg _ hxi.fg_adjoin_singleton _ hmem).isAlgebraic
    obtain ⟨-, one_minus_eps_commutes_with_ad⟩ := iterated_g_twice E (G^[3] g) γ c _
      ⟨hc.1.trans (hG.le_iterate_self 3 g), hc.2.1.trans (hG.le_iterate_self 3 g),
        fun l => evaluation_divisibility_monotone (hG.le_iterate_self 3 g) (hc.2.2 l)⟩ bounded_dep_iterate gen_is_algebraic
    set q := (minpoly (gen c) (x * p.derivative.eval x)⁻¹).map (algebraMap (gen c) E.K) with h_def_q
    have q_pair : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by
      rw [h_def_q, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    refine integral_derivative_quotient D degree_bound_eq_2 hR.1 (hR.2.2.2 D hD).1 ((minpoly.monic hxi).map _)
      ((minpoly.monic gen_is_algebraic.isIntegral).map _) ?_ hx hpx hd q_pair
    rintro a (ha | ha)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 1) (by norm_num) (SetLike.coe_mem _) (hPc n)
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
      rw [Polynomial.coeff_map]
      exact coef D hD (i := 4) (by norm_num) (SetLike.coe_mem _) (one_minus_eps_commutes_with_ad n)
  have hfin : {x | IsAlgebraic (gen c) x ∧ bounded_dependence_with_constant g E.y x ∧ x ∈ O}.Finite :=
    (main_result_height_bound_roth_theorem_6 E g hc.1).1.subset fun x hx => hx.2.1
  set T := hfin.toFinset
  have hT : ∀ x, x ∈ (T : Set E.K) ↔ IsAlgebraic (gen c) x ∧ bounded_dependence_with_constant g E.y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ E.K := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set E.K) = Algebra.adjoin ℚ ((R : Set E.K) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set E.K), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs log_height_upper_bound_height_bounds_and_monotonicity h_remainder_6 => le_sup_right (a := R) (Algebra.subset_adjoin ((hT s).2 ⟨hs, log_height_upper_bound_height_bounds_and_monotonicity, h_remainder_6⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs log_height_upper_bound_height_bounds_and_monotonicity => isIntegral_trans_2 le_sup_left (nonvanishing_log_representation D hD s hs log_height_upper_bound_height_bounds_and_monotonicity)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun t ht => ((hT t).1 ht).2.2) :
      R ⊔ Algebra.adjoin ℚ (T : Set E.K) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact isIntegral_trans_2 le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hra, hrs, -⟩ := (hT r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (mem_subalgebra_is_integral (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (isIntegral_trans_2 le_sup_left (nonvanishing_log_representation D hD r hra hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu boolean_component_weight =>
      rw [map_add]
      exact hu.add boolean_component_weight
    | mul u v hu' hv' hu boolean_component_weight =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((mem_subalgebra_is_integral hu').mul boolean_component_weight).add ((mem_subalgebra_is_integral hv').mul hu)

end bounded_height_framework.derivation_valuation_main
