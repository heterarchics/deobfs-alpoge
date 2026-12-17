module

public import Proofs.sublinear_function_limit
import Proofs.schwarz_lemma_log_correction
import Proofs.lagrange_interpolation_degree_2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : valuation_class_entropy_decomposition_determinant_3 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def poly_product_coefficient (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) : ℚ :=
  (poly_sum_product A t x).coeff k

private theorem poly_product_coefficient_expansion (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) :
    poly_product_coefficient A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [poly_product_coefficient, poly_sum_product, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C,
    ← Polynomial.map_prod, Polynomial.coeff_map, eq_intCast]

private theorem height_bound_poly_product (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (t : (∀ v, Y v) → ℚ) :
    F.val (approx_of_leq_R (poly_product_coefficient A k t) y) ≤ F.val (approx_of_leq_R t y) + F.g y * Real.log (N + 1) := by
  have nonvanishing_log_representation : 0 ≤ F.g y * Real.log (N + 1) :=
    mul_nonneg (F.g_is_nonneg y) (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main _ y isEmptyElim, F.main_conclusion_from_eleven_hypotheses_integral_section_main t y isEmptyElim, zero_add]
    exact nonvanishing_log_representation
  by_cases h0 : poly_product_coefficient A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.s_nonneg _) nonvanishing_log_representation
  have he : poly_product_coefficient A k t =
      ∑ ρ : Fin (N + 1), (lagrange_interp_polynomials.nodal_derivative_expansion ρ).coeff k • fun x => (poly_sum_product A t x).eval (lagrange_interp_polynomials.negated_fin_embedding ρ) := by
    funext x
    rw [Finset.sum_apply, poly_product_coefficient, lagrange_interp_polynomials.coeff_interpolation_formula (poly_sum_product A t x) (Nat.lt_succ_of_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ =>
        (Polynomial.natDegree_mul_C_le _ _).trans (by
          rw [← Polynomial.map_prod]
          exact Polynomial.natDegree_map_le.trans (hN x z)))) k]
    rfl
  have := F.sum_beta_bound _ y (s := F.val (approx_of_leq_R t y)) (fun ρ _ => F.lift_zmod_equidistribution_approximation ((approximation_data_structure_inner_product_convergence.smul _ _).trans
    ⟨_, fun x => lagrange_interp_polynomials.interp_poly_eval_commutes (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _⟩) y)
    (he ▸ h0)
  rw [he]
  exact this.trans_eq (by simp)

variable (hG : F.g y ≤ G) (h_min_spec : 0 < G)
include hG h_min_spec

private theorem bounded_padic_decomposition.poly_product_coefficient (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N)
    (h : bounded_padic_decomposition F ℓ G y T r) :
    bounded_padic_decomposition F ℓ G y (poly_product_coefficient A k T) (r + G * Real.log (N + 1)) := by
  simpa using bounded_padic_decomposition.map h_min_spec (entropy_decomposition_determinant.indexed_norm_entropy_fiber.poly_product_coefficient A k) (k := 0)
    (fun J s => funext fun x => by
      simp only [poly_product_coefficient_expansion, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm)
    (fun m s hs => by simpa using hs.integral_of_integer_combination _ (poly_product_coefficient_expansion A k s))
    (fun t => (height_bound_poly_product A k hN t).trans (add_le_add_right (mul_le_mul_of_nonneg_right hG
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg N)))) _)) h

theorem bounded_padic_decomposition.height_lower_bound_nonzero {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T)
    (h0 : S ≠ 0) (h : bounded_padic_decomposition F ℓ G y T r) : definable_x F ℓ G S y ≤ r := by
  set D := ∑ v, Finset.univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree
  refine asymptotic_inequality_implies_leq (C := G) (n := D) fun m _ => bounded_padic_decomposition.sublinear_lower_bound h_min_spec ?_ h0
  set B := fun v (a : Fin m → X v) (b : Fin m → Y v) => ∏ i, A v (a i) (b i)
  have hS : entropy_decomposition_determinant.indexed_norm_entropy_fiber.poly_product_coefficient B (e * m) (nat_poly_bound_growth_bound_predicates m T) = nat_poly_bound_growth_bound_predicates m S := by
    funext x
    obtain ⟨q, hq, zero_character_bounded_denominator⟩ := equiv_divisibility_char.1 (hA.nat_poly_bound_growth_bound_predicates m) x
    rw [entropy_decomposition_determinant.indexed_norm_entropy_fiber.poly_product_coefficient, hq, Polynomial.coeff_X_pow_mul']
    simp [zero_character_bounded_denominator]
  rw [← hS]
  refine bounded_padic_decomposition.poly_product_coefficient hG h_min_spec B (e * m) (fun a b => ?_) (h.nat_poly_bound_growth_bound_predicates h_min_spec m)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.le_sup (f := fun p => (A v p.1 p.2).natDegree)
    (Finset.mem_univ (a v i, b v i))).trans ?_
  simp

omit hG h_min_spec in
theorem polynomial_map_condition_indexed_norm_entropy_fiber_3.polynomial_relation_preserved_under_extension {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T)
    (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, polynomial_map_condition_indexed_norm_entropy_fiber_3 B e (proj_second_component S U) (proj_second_component T U) := by
  classical
  refine ⟨fun v p q => if p.2 = q.2 then A v p.1 q.1 else 0, equiv_divisibility_char.2 fun x => ?_⟩
  obtain ⟨q, hq, zero_character_bounded_denominator⟩ := equiv_divisibility_char.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by rw [Polynomial.coeff_mul_C, zero_character_bounded_denominator]; rfl⟩
  rw [← mul_assoc, ← hq]
  simp only [poly_sum_product, Finset.sum_mul]
  refine (Fintype.sum_of_injective (fun z v => (z v, (x v).2))
    (fun a b h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun z hz => ?_)
    fun z => by simp [proj_second_component, Polynomial.C_mul, mul_assoc]).symm
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, (x v).2 ≠ (z v).2 := by
    by_contra! H
    exact hz ⟨fun v => (z v).1, funext fun v => Prod.ext rfl (H v)⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [boolean_component_weight]), zero_mul]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
