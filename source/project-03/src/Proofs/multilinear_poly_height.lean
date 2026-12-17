module

public import Proofs.scaled_height_convergence
import Proofs.height_log_correction
import Proofs.lagrange_interp_degree_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : valuation_class_entropy_decomposition_determinant_2 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def height_bound_shifted (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (sum_product_eval_indexed_norm_entropy_fiber A t x).coeff k

private theorem multilinear_polynomial_coeff_expand (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    height_bound_shifted A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [height_bound_shifted, sum_product_eval_indexed_norm_entropy_fiber, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem height_bound_coeff_polynomial (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (height_bound_shifted A k t) y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant t y) + F.g y * Real.log (N + 1) := by
  have nonvanishing_log_representation : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.g_nonneg_cone_color_count y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.main_conclusion_from_eleven_hypotheses_integral_section_main _ y fun u => hV.elim u, F.main_conclusion_from_eleven_hypotheses_integral_section_main t y fun u => hV.elim u]
    simpa using nonvanishing_log_representation
  by_cases h0 : height_bound_shifted A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg_s _) nonvanishing_log_representation
  have hsum : height_bound_shifted A k t = ∑ j : Fin (N + 1), (lagrange_interp_polynomials.lagrange_basis_polynomial_lagrange_interp_polynomials j).coeff k •
      tensor_contraction (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (lagrange_interp_polynomials.pair_index_to_nat j)) t := funext fun x => by
    have total_coeff_degree : (sum_product_eval_indexed_norm_entropy_fiber A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [height_bound_shifted, lagrange_interp_polynomials.coeff_reconstruction_from_nodes _ total_coeff_degree, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (lagrange_interp_polynomials.eval_commutes_with_sum_product (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.norm_finset_sum_le_padic_norm_bounds_and_embeddings _ y (s := F.val (mk_valuation_data_entropy_decomposition_determinant t y)) (fun j _ => F.project_x ((approximation_data_structure_inner_product_convergence.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (h_min_spec : 0 < G)
include hG h_min_spec

private theorem decomposition_existence_indexed_norm_entropy_fiber.height_bound_shifted (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y T r) :
    decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (height_bound_shifted A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map h_min_spec (indexed_norm_entropy_fiber.height_bound_shifted A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.divisibility_integer_linear_combination _ (multilinear_polynomial_coeff_expand A k t)) fun t => ?_).mono h_min_spec (by simp)
  · simp only [multilinear_polynomial_coeff_expand, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (height_bound_coeff_polynomial A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem decomposition_existence_indexed_norm_entropy_fiber.height_bound_via_coefficient {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T) (h0 : S ≠ 0)
    (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y T r) : epsilon_closure F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine log_correction_inequality_limit (C := G) (n := D) fun n _ => decomposition_existence_indexed_norm_entropy_fiber.limit_height_le_threshold h_min_spec ?_ h0
  have hn := (h.power_2 h_min_spec n).height_bound_shifted hG h_min_spec (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.power_2 n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG h_min_spec in
theorem polynomial_map_condition_indexed_norm_entropy_fiber_2.exists_extension_polynomial_bound {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T) (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, polynomial_map_condition_indexed_norm_entropy_fiber_2 B e (add_params S U) (add_params T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, divisibility_iff_factorization.2 fun x => ?_⟩
  obtain ⟨q, hq, zero_character_bounded_denominator⟩ := divisibility_iff_factorization.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [zero_character_bounded_denominator, add_params]⟩
  rw [← mul_assoc, ← hq, sum_product_eval_indexed_norm_entropy_fiber, sum_product_eval_indexed_norm_entropy_fiber, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, boolean_component_weight⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [boolean_component_weight]), zero_mul]
  · simp [add_params, mul_assoc]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
