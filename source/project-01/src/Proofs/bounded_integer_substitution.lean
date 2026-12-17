import Proofs.height_bound_nullstellensatz
import Proofs.poly_substitution_eval
import Proofs.ball_containment_valuation
set_option autoImplicit false

namespace parametrization_bound_main_framework.M.substitution
end parametrization_bound_main_framework.M.substitution
namespace effective_nullstellensatz_2.M.substitution
open parametrization_bound_main_framework parametrization_bound_main_framework.M.substitution
variable [height_bound_class]
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure hilbert_function_degree_bounds.C.approximation_maps_construction
open hilbert_function_degree_bounds.C (main_result_6_2)
open Fintype (card)
noncomputable section
def cost_structure (k j : ℕ) (U : ℝ) (a : carrier_type) : Prop := height_chain_conjectures.log_house ![1, a] ≤ ((T 37 k : ℕ) : ℝ) ^ j * U
def shifted_value (N d : ℕ) : (bounded_poly_property N d → dual_algebraic_closure_Q) →ₗ[dual_algebraic_closure_Q] tangent_space_structure N dual_algebraic_closure_Q :=
  ⟨⟨main_result_6_2, fun a b => by simp [main_result_6_2, add_smul, Finset.sum_add_distrib]⟩, fun c a => by simp [main_result_6_2, mul_smul, Finset.smul_sum]⟩
variable {k j N d M κ δ G : ℕ} {U : ℝ} {a b : carrier_type} {ι : Type} [Fintype ι]
theorem sum_is_type_fn {i n : ℕ} (h : n ≤ 65536) : n ≤ T i k := h.trans (shifted_iterate_satisfies_predicate i k)
theorem threshold_at_least_one_diophantine_approximation : (1 : ℝ) ≤ (T 37 k : ℕ) := Nat.one_le_cast.2 (sum_is_type_fn (by norm_num))
theorem weight_function_sieve_bilinear_intersection_axioms (h : N ≤ T 20 k) (h' : d ≤ T 20 k) : card (bounded_poly_property N d) ≤ T 23 k :=
  (show _ = (d + 1) ^ (N + 1) by simp).trans_le (T_inequality_via_sum_indices 3 20 (Le.pow (Le.add (.le_of_le_R h') .le_of_le_default) (Le.add (.le_of_le_R h) .le_of_le_default)))
theorem card_product_bound_T (h : M ≤ k) {i : ℕ} (h' : card ι ≤ T (i + 1) k) : card (Fin (M + 1) × ι) ≤ T (i + 2) k :=
  (show _ = (M + 1) * card ι by simp).trans_le (T_inequality_via_sum_indices 1 (i + 1) (Le.mul (.le_of_le_R (T_inequality_via_sum_indices 1 0 (Le.add (.le_of_le_R (T_lower_bound_via_x 0)) .le_of_le_default))) (.le_of_le_R h')))
theorem aeval_cons_one_X (fr : dense_implies_nonempty_extension) (w : Fin (N + 1) → carrier_type) (u : bounded_poly_property N d → carrier_type) :
    eval (fun i => (w i : dual_algebraic_closure_Q)) (main_result_6_2 fun μ => (u μ : dual_algebraic_closure_Q)) = (eval w (main_result_6_2 u) : carrier_type) :=
  (congrArg (eval _) (((fr carrier_type N d).1 u).2 dual_algebraic_closure_Q (algebraMap carrier_type dual_algebraic_closure_Q)).symm).trans (map_eval (algebraMap carrier_type dual_algebraic_closure_Q) w _).symm
variable (u1 : 1 ≤ U)
include u1
theorem one_2 : 1 ≤ ((T 37 k : ℕ) : ℝ) ^ j * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ threshold_at_least_one_diophantine_approximation) u1
theorem up {j' : ℕ} (h : cost_structure k j U a) (l : j ≤ j') : cost_structure k j' U a :=
  h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ threshold_at_least_one_diophantine_approximation l) (zero_le_one.trans u1))
theorem succ_from_bound {c : ℕ} (l : c ≤ T 37 k) (h : height_chain_conjectures.log_house ![1, a] ≤ c * (((T 37 k : ℕ) : ℝ) ^ j * U)) : cost_structure k (j + 1) U a := h.trans (by
  rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans (one_2 u1)))
theorem lo (h : height_chain_conjectures.log_house ![1, a] ≤ U) : cost_structure k j U a := h.trans (le_mul_of_one_le_left (zero_le_one.trans u1) (one_le_pow₀ threshold_at_least_one_diophantine_approximation))
variable (ev : height_estimates)
include ev
theorem indicator_bounded (p : Prop) [Decidable p] : cost_structure k j U (if p then 1 else 0) := lo u1 (by
  have a := ev.2.2 1
  have b := ev.2.2 0
  rw [Nat.cast_one, Nat.cast_one] at a
  rw [Nat.cast_zero, Nat.cast_zero] at b
  split_ifs
  exacts [a.trans u1, b.trans (zero_le_one.trans u1)])
theorem ev_field_point_unit {g : ℕ} {R : MvPolynomial ι ℤ} {c : ι → carrier_type} (l : card ι ≤ T 26 k) (b : bounded_height_number_field_conditions g R) (l' : g ≤ T 26 k)
    (h : ∀ i, cost_structure k j U (c i)) : cost_structure k (j + 1) U (aeval c R) := succ_from_bound u1 (T_monotone_in_both_args (tower_le_monotone le_rfl)) (ev.1 ι _ R c _ l (monotone_in_degree_ball_containment_valuation_properties l' b) (one_2 u1) h)
theorem mul_sub_2 {c d : carrier_type} (p : cost_structure k j U a) (q : cost_structure k j U b) (r : cost_structure k j U c) (s : cost_structure k j U d) : cost_structure k (j + 1) U (a * b - c * d) := by
  simpa using ev_field_point_unit u1 ev (c := ![a, b, c, d]) (sum_is_type_fn (by simp)) (valuation_sub_ball_containment_valuation_properties (valuation_mul_ball_containment_valuation_properties (X_degree_one 0) (X_degree_one 1)) (valuation_mul_ball_containment_valuation_properties (X_degree_one 2) (X_degree_one 3))) (sum_is_type_fn (by norm_num))
    fun i => by fin_cases i; exacts [p, q, r, s]
theorem bounded_finite_sum {a b : ι → carrier_type} (l : card ι ≤ T 24 k) (p : ∀ i, cost_structure k j U (a i)) (q : ∀ i, cost_structure k j U (b i)) : cost_structure k (j + 1) U (∑ i, a i * b i) := by
  simpa using ev_field_point_unit u1 ev (c := Sum.elim a b) (Fintype.card_sum.trans_le (T_inequality_via_sum_indices 1 24 (Le.add (.le_of_le_R l) (.le_of_le_R l))))
    (valuation_finsum_finprod (g := 1 + 1) (f := fun i => X (Sum.inl i) * X (Sum.inr i)) fun i => valuation_mul_ball_containment_valuation_properties (X_degree_one _) (X_degree_one _)).1
    (T_inequality_via_sum_indices 1 24 (Le.add .le_of_le_default (.le_of_le_R l))) (Sum.rec p q)
theorem product_powers {w : ι → carrier_type} {μ : ι → ℕ} (l : card ι ≤ T 24 k) (l' : d ≤ T 24 k) (m : ∀ i, μ i ≤ d) (p : ∀ i, cost_structure k j U (w i)) :
    cost_structure k (j + 1) U (∏ i, w i ^ μ i) := by
  simpa using ev_field_point_unit u1 ev (T_monotone_in_both_args l) (valuation_finsum_finprod fun i => monotone_in_degree_ball_containment_valuation_properties ((mul_one _).trans_le (m i)) (valuation_pow_ball_containment_valuation_properties (X_degree_one i) (μ i))).2
    (T_inequality_via_sum_indices 1 24 (Le.mul (.le_of_le_R l) (.le_of_le_R l'))) p
theorem bounded_polynomial_evaluation {w : Fin (N + 1) → carrier_type} {u : bounded_poly_property N d → carrier_type} (h : N ≤ T 20 k) (h' : d ≤ T 20 k) (p : ∀ i, cost_structure k j U (u i)) (q : ∀ i, cost_structure k j U (w i)) :
    cost_structure k (j + 2) U (eval w (main_result_6_2 u)) := by
  simp only [main_result_6_2, map_sum, smul_eval]
  refine bounded_finite_sum u1 ev (T_monotone_in_both_args (weight_function_sieve_bilinear_intersection_axioms h h')) (fun i => up u1 (p i) j.le_succ) fun μ => ?_
  unfold height_chain_conjectures.extended_model
  split_ifs
  · simpa using product_powers u1 ev ((Fintype.card_fin _).trans_le (T_inequality_via_sum_indices 1 20 (Le.add (.le_of_le_R h) .le_of_le_default))) (T_monotone_in_both_args h') (fun i => Nat.le_of_lt_succ (μ i).2) q
  · simpa using indicator_bounded u1 ev False
variable (li : matrix_extension_degree_bound) {D : diagonal_structure M κ δ} {Y : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower M)} (eval_composed_with_w_nonzero : D.dense_predicate G Y) (pointwise_triple_operation : ∀ x ∈ Y, D.I ≤ witt_ideal dual_algebraic_closure_Q x)
include li eval_composed_with_w_nonzero pointwise_triple_operation
section
variable {γ : Type} (l : card ι ≤ T 26 k) (Φ : γ → (ι → dual_algebraic_closure_Q) →ₗ[dual_algebraic_closure_Q] tangent_space_structure M dual_algebraic_closure_Q) (gb_result : d ≤ G) (hh : ∀ r u, (Φ r u).IsHomogeneous d)
  (ratio_le_sum_cross : ∀ x ∈ Y, ∃ c ≠ 0, ∀ r (u : ι → carrier_type), (∀ i, cost_structure k 0 U (u i)) → ∃ v : carrier_type, cost_structure k j U v ∧ c * eval x (Φ r fun i => u i) = v)
  {u : ι → dual_algebraic_closure_Q} (h : ∀ r, Φ r u ∈ D.I)
include l gb_result hh ratio_le_sum_cross h
theorem main_result {V : Type} [AddCommGroup V] [Module dual_algebraic_closure_Q V] (φ : (ι → dual_algebraic_closure_Q) →ₗ[dual_algebraic_closure_Q] V) (z : φ u ≠ 0) : ∃ u' : ι → carrier_type,
    (∀ i, cost_structure k (j + 1) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ φ (fun i => u' i) ≠ 0 ∧ ∀ i, u i = 0 → u' i = 0 := by
  classical
  choose c c0 ratio_le_sum_cross using ratio_le_sum_cross
  choose v v1 v2 using fun (a : Y × γ) i => ratio_le_sum_cross a.1 a.1.2 a.2 (fun i' => if i = i' then 1 else 0) fun _ => indicator_bounded u1 ev _
  have e : ∀ (a : Y × γ) u, c a.1 a.1.2 * eval a.1 (Φ a.2 u) = ∑ i, u i * v a i := fun a u => by
    rw [LinearMap.pi_apply_eq_sum_univ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eval, mul_left_comm, ← v2]
    simp only [apply_ite (Subtype.val : carrier_type → dual_algebraic_closure_Q), OneMemClass.coe_one, ZeroMemClass.coe_zero]
  obtain ⟨u', p1, p2, main_composite_result_height_bounds, primrec2_pair_fst⟩ := li _ ι V v φ u _ (one_2 u1) v1 (fun a => by rw [← e, weighted_family.is_pull_family.ev (pointwise_triple_operation _ a.1.2) (h _), mul_zero]) z
  refine ⟨u', fun i => succ_from_bound u1 (tower_le_monotone l) (p1 i), fun r => by_contra fun n => ?_, main_composite_result_height_bounds, primrec2_pair_fst⟩
  obtain ⟨x, m, q⟩ := eval_composed_with_w_nonzero _ ⟨n, _, gb_result, hh _ _⟩
  exact mul_ne_zero (c0 x m) q ((e (⟨x, m⟩, r) _).trans ((map_sum (algebraMap carrier_type dual_algebraic_closure_Q) (fun i => u' i * v (⟨x, m⟩, r) i) _).symm.trans
    (congrArg (algebraMap carrier_type dual_algebraic_closure_Q) (p2 (⟨x, m⟩, r)))))
theorem unit_bounded_solution {μ : ι} (z : u μ ≠ 0) : ∃ u' : ι → carrier_type,
    (∀ i, cost_structure k (j + 2) U (u' i)) ∧ (∀ r, Φ r (fun i => u' i) ∈ D.I) ∧ u' μ = 1 ∧ ∀ i, u i = 0 → u' i = 0 := by
  obtain ⟨u', p1, p2, main_composite_result_height_bounds, primrec2_pair_fst⟩ := main_result u1 ev li eval_composed_with_w_nonzero pointwise_triple_operation l Φ gb_result hh ratio_le_sum_cross h (LinearMap.proj μ) z
  refine ⟨fun i => u' i / u' μ, fun i => succ_from_bound u1 (c := 2) (sum_is_type_fn (by norm_num)) ((ev.2.1 _ _).trans ((add_le_add (p1 i) (p1 μ)).trans_eq
    (two_mul _).symm)), fun r => ?_, div_self fun z => main_composite_result_height_bounds (congrArg Subtype.val z), fun i o => by simp [primrec2_pair_fst i o]⟩
  rw [show (fun i => ((u' i / u' μ : carrier_type) : dual_algebraic_closure_Q)) = (u' μ : dual_algebraic_closure_Q)⁻¹ • fun i => (u' i : dual_algebraic_closure_Q) from _root_.funext fun i =>
    (map_div₀ (algebraMap carrier_type dual_algebraic_closure_Q) _ _).trans (div_eq_inv_mul _ _), map_smul]
  exact Submodule.smul_of_tower_mem _ _ (p2 r)
end
theorem D_orthogonal_to_basis (fr : dense_implies_nonempty_extension) (l : M ≤ k) (l1 : N ≤ T 20 k) (sum_type_cardinality_bound : d ≤ T 20 k) (π : tangent_space_structure N dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] tangent_space_structure M dual_algebraic_closure_Q)
    (hπ : ∀ P, P.IsHomogeneous d → (π P).IsHomogeneous d) {Z : Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q} {z : ℕ} (morphism_evaluation_at_points : ∀ i, (Z i).IsHomogeneous z)
    (gb_result : d + z ≤ G) (ratio_le_sum_cross : ∀ x ∈ Y, ∃ (w : Fin (N + 1) → carrier_type) (q : Fin (M + 1) → carrier_type) (c : dual_algebraic_closure_Q), c ≠ 0 ∧ (∀ i, cost_structure k 2 U (w i)) ∧
      ge_pow_two U q ∧ (∀ P, eval x (π P) = eval (fun i => (w i : dual_algebraic_closure_Q)) P) ∧ ∀ i, c * eval x (Z i) = q i) {γ : Type} (r s : γ → Fin (M + 1))
    {a : Fin (M + 1) → bounded_poly_property N d → dual_algebraic_closure_Q} (h : ∀ g, π (main_result_6_2 (a (r g))) * Z (s g) - π (main_result_6_2 (a (s g))) * Z (r g) ∈ D.I) {i}
    (o : π (main_result_6_2 (a i)) ∉ D.I) : ∃ a' : Fin (M + 1) × bounded_poly_property N d → carrier_type, (∀ i, cost_structure k 6 U (a' i)) ∧ (∀ g, π (main_result_6_2 fun μ => a' (r g, μ)) * Z (s g) -
      π (main_result_6_2 fun μ => a' (s g, μ)) * Z (r g) ∈ D.I) ∧ π (main_result_6_2 fun μ => a' (i, μ)) ∉ D.I := by
  let L i : (Fin (M + 1) × bounded_poly_property N d → dual_algebraic_closure_Q) →ₗ[dual_algebraic_closure_Q] tangent_space_structure M dual_algebraic_closure_Q := π.toLinearMap ∘ₗ shifted_value N d ∘ₗ LinearMap.funLeft dual_algebraic_closure_Q dual_algebraic_closure_Q (Prod.mk i)
  have hL : ∀ i u, (L i u).IsHomogeneous d := fun i u => hπ _ ((fr dual_algebraic_closure_Q N d).1 _).1
  refine (main_result u1 ev li eval_composed_with_w_nonzero pointwise_triple_operation (j := 5) (T_monotone_in_both_args (card_product_bound_T l (weight_function_sieve_bilinear_intersection_axioms l1 sum_type_cardinality_bound))) (fun g => LinearMap.mulRight dual_algebraic_closure_Q (Z (s g)) ∘ₗ L (r g) -
    LinearMap.mulRight dual_algebraic_closure_Q (Z (r g)) ∘ₗ L (s g)) gb_result (fun g u => ((hL _ u).mul (morphism_evaluation_at_points _)).sub ((hL _ u).mul (morphism_evaluation_at_points _))) (fun x m => ?_)
    (u := fun p => a p.1 p.2) h ((Ideal.Quotient.mkₐ dual_algebraic_closure_Q D.I).toLinearMap ∘ₗ L i) (mt Ideal.Quotient.eq_zero_iff_mem.1 o)).imp
      fun _ p => ⟨p.1, p.2.1, mt Ideal.Quotient.eq_zero_iff_mem.2 p.2.2.1⟩
  obtain ⟨w, q, c, c0, h1, h2, h3, h4⟩ := ratio_le_sum_cross x m
  have t := fun (u : Fin (M + 1) × bounded_poly_property N d → carrier_type) (p : ∀ i, cost_structure k 0 U (u i)) i => bounded_polynomial_evaluation u1 ev l1 sum_type_cardinality_bound (fun μ => up u1 (p (i, μ)) zero_le_two) h1
  refine ⟨c, c0, fun g u p => ⟨_, mul_sub_2 u1 ev (t u p (r g)) (lo u1 (h2 (s g))) (t u p (s g)) (lo u1 (h2 (r g))), ?_⟩⟩
  show c * eval x (π (main_result_6_2 fun μ => (u (r g, μ) : dual_algebraic_closure_Q)) * _ - π (main_result_6_2 fun μ => (u (s g, μ) : dual_algebraic_closure_Q)) * _) = _
  rw [map_sub, map_mul, map_mul, h3, h3, aeval_cons_one_X fr, aeval_cons_one_X fr, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, ← h4, ← h4]
  ring
theorem module_bounded_lift (fr : dense_implies_nonempty_extension) (l : M ≤ k) (l1 : δ ≤ T 20 k) (sum_type_cardinality_bound : d ≤ T 20 k) (gb_result : d + δ ≤ G)
    (ratio_le_sum_cross : ∀ x ∈ Y, ∃ p : Fin (M + 1) → carrier_type, ge_pow_two U p ∧ x = fun i => (p i : dual_algebraic_closure_Q)) {f : Fin (M + 1) × bounded_poly_property M δ → carrier_type} (c1 : ∀ i, cost_structure k 6 U (f i))
    {c : dual_algebraic_closure_Q} (c0 : c ≠ 0) (hc : ∀ i, (main_result_6_2 fun μ => (f (i, μ) : dual_algebraic_closure_Q)) - C c * D.F i ∈ D.I) {i} {g : Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q}
    (h : X i ^ (d + δ) - ∑ l, g l * D.F l ∈ D.I ∧ ∀ l, (g l).IsHomogeneous d) : ∃ g' : Fin (M + 1) × bounded_poly_property M d → carrier_type, (∀ q, cost_structure k 12 U (g' q)) ∧
      X i ^ (d + δ) - ∑ l, (main_result_6_2 fun μ => (g' (l, μ) : dual_algebraic_closure_Q)) * main_result_6_2 (fun μ => (f (l, μ) : dual_algebraic_closure_Q)) ∈ D.I := by
  have hf := fun N d u => ((fr dual_algebraic_closure_Q N d).1 u).1
  choose γ hγ using fun l => (fr dual_algebraic_closure_Q M d).2.1 _ (h.2 l)
  obtain ⟨Φ, e⟩ : ∃ Φ : (Option (Fin (M + 1) × bounded_poly_property M d) → dual_algebraic_closure_Q) →ₗ[dual_algebraic_closure_Q] tangent_space_structure M dual_algebraic_closure_Q, ∀ u, Φ u = u none • X i ^ (d + δ) -
      ∑ l, (main_result_6_2 fun μ => u (some (l, μ))) * main_result_6_2 (fun μ => (f (l, μ) : dual_algebraic_closure_Q)) := ⟨(LinearMap.proj none).smulRight _ - ∑ l,
    LinearMap.mulRight dual_algebraic_closure_Q _ ∘ₗ shifted_value M d ∘ₗ LinearMap.funLeft dual_algebraic_closure_Q dual_algebraic_closure_Q fun μ => some (l, μ), fun u => by
      rw [LinearMap.sub_apply, LinearMap.sum_apply]; rfl⟩
  refine (unit_bounded_solution u1 ev li eval_composed_with_w_nonzero pointwise_triple_operation (j := 10) (Fintype.card_option.trans_le (T_inequality_via_sum_indices 1 24 (Le.add (.le_of_le_R (card_product_bound_T l (weight_function_sieve_bilinear_intersection_axioms (T_lower_bound_via_x 20) sum_type_cardinality_bound)))
    .le_of_le_default))) (fun _ : Unit => Φ) gb_result (fun _ u => e u ▸ IsHomogeneous.sub ((homogeneousSubmodule _ _ _).smul_mem _ (isHomogeneous_X_pow _ _))
      (.sum _ _ _ fun l _ => (hf _ _ _).mul (hf _ _ _))) (fun x m => ?_) (u := fun o => o.elim c fun q => γ q.1 q.2) (fun _ => ?_) (μ := none) c0).elim
      fun u ⟨p, q, r, _⟩ => ⟨fun q => u (some q), fun _ => p _, by simpa only [e, r, OneMemClass.coe_one, one_smul] using q ()⟩
  · obtain ⟨p, h, rfl⟩ := ratio_le_sum_cross x m
    refine ⟨1, one_ne_zero, fun _ u q => ⟨_, mul_sub_2 u1 ev (up u1 (q none) (Nat.zero_le _)) (product_powers u1 ev (w := fun _ : Unit => p i) (sum_is_type_fn (by simp))
      (T_inequality_via_sum_indices 1 20 (Le.add (.le_of_le_R sum_type_cardinality_bound) (.le_of_le_R l1))) (fun _ => le_rfl) fun _ => lo u1 (h i)) (bounded_finite_sum u1 ev ((Fintype.card_fin _).trans_le
        (T_inequality_via_sum_indices 1 0 (Le.add (.le_of_le_R (T_lower_bound_via_x 0)) .le_of_le_default))) (fun l => bounded_polynomial_evaluation u1 ev (T_lower_bound_via_x 20) sum_type_cardinality_bound (fun μ => up u1 (q (some (l, μ))) (Nat.zero_le 6))
          fun i => lo u1 (h i)) fun l => bounded_polynomial_evaluation u1 ev (T_lower_bound_via_x 20) l1 (fun μ => c1 (l, μ)) fun i => lo u1 (h i)) (indicator_bounded u1 ev True), ?_⟩⟩
    simp [e, aeval_cons_one_X fr]
  · convert sub_mem (D.I.mul_mem_left (C c) h.1) (sum_mem fun l (_ : l ∈ Finset.univ) => D.I.mul_mem_left (g l) (hc l)) using 1
    simp only [e, Option.elim, hγ, smul_eq_C_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (g _)]
    ring
end
theorem associated_from_divisibility (fr : dense_implies_nonempty_extension) {κ d : ℕ} {u u' : bounded_poly_property (κ + 1) d → dual_algebraic_closure_Q} {μ : bounded_poly_property (κ + 1) d} (m : ∑ i, (μ i : ℕ) = d) (o : u' μ ≠ 0)
    (s : ∀ i, u i = 0 → u' i = 0) (h : polynomial_hom_add_variable (main_result_6_2 u) ∣ polynomial_hom_add_variable (main_result_6_2 u')) : Associated (polynomial_hom_add_variable (main_result_6_2 u)) (polynomial_hom_add_variable (main_result_6_2 u')) := by
  obtain ⟨Q, q⟩ := h
  have f := (fr dual_algebraic_closure_Q κ d).2.2.2
  have z : polynomial_hom_add_variable (main_result_6_2 u') ≠ 0 := fun z => o (((f u').2.1 μ m).symm.trans (by rw [z]; rfl))
  have dg : (polynomial_hom_add_variable (main_result_6_2 u')).totalDegree ≤ (polynomial_hom_add_variable (main_result_6_2 u)).totalDegree := totalDegree_le_of_support_subset fun α m => by
    obtain ⟨ν, v1, v2⟩ := (f _).2.2 α m
    obtain rfl : α = Finsupp.equivFunOnFinite.symm fun i => (ν i.succ : ℕ) := Finsupp.ext v2
    rw [mem_support_iff, (f _).2.1 ν v1] at m ⊢
    exact mt (s ν) m
  rw [q] at z dg ⊢
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at dg
  rw [totalDegree_eq_zero_iff_eq_C.1 (by omega : Q.totalDegree = 0)] at z ⊢
  exact associated_mul_unit_right _ _ ((Ne.isUnit (C_ne_zero.1 (right_ne_zero_of_mul z))).map C)
theorem lifted_data (par : coefficient_nonvanishing) (integral_dependence_property_proof : integral_dependence_property_height_bound_dynamical_systems) (pt : local_meromorphic_solution) (li : matrix_extension_degree_bound) (ev : height_estimates) (fr : dense_implies_nonempty_extension) : existence_of_specialization_main := fun M κ δ D k G ok ideal_restriction U u1 low => by
  obtain ⟨d, prod_map_scalar_id, e, n, u, a, μ, nd, p, μ1, μ2, h_mu_bound⟩ := par M κ δ D k G ok
  obtain ⟨t, joint_vanishing_ideal, C₀, ce⟩ := integral_dependence_property_proof M κ δ D k G ok
  have eval_composed_with_w_nonzero := pt M κ δ D k G ok ((shifted_iterate_le_self 40 k).trans ideal_restriction) U low
  have le := ok.le
  have nested_sum_type_x : M ≤ k := by omega
  have h_card_le : κ ≤ M := by simpa using Fintype.card_le_of_embedding e
  have integral_operator_analytic : card (Fin (M + 1)) ≤ T 20 k := (Fintype.card_fin _).trans_le (T_inequality_via_sum_indices 1 0 (Le.add (.le_of_le_R (T_lower_bound_via_x 0)) .le_of_le_default))
  have l1 : κ + 1 ≤ T 20 k := T_inequality_via_sum_indices 1 0 (Le.add (.le_of_le_R (T_lower_bound_via_x 0)) .le_of_le_default)
  have iterated_schwartz_lemma_alg_closed : M ≤ T 20 k := T_lower_bound_via_x 20
  have delta_le_t_bound : δ ≤ T 20 k := T_lower_bound_via_x 20
  have lt : t ≤ T 20 k := T_monotone_in_both_args joint_vanishing_ideal
  have g : ∀ {a b}, a ≤ T 20 k → b ≤ T 20 k → a + b ≤ G := fun h h' => (T_inequality_via_sum_indices 1 20 (Le.add (.le_of_le_R h) (.le_of_le_R h'))).trans ideal_restriction
  have hf := fun N d u => ((fr dual_algebraic_closure_Q N d).1 u).1
  have nn : ∀ i, cost_structure k 1 U (n i) := fun i => succ_from_bound u1 (T_monotone_in_both_args ((nd i).trans prod_map_scalar_id))
    ((ev.2.2 _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_2 u1)))
  have hw : ∀ p : Fin (M + 1) → carrier_type, ge_pow_two U p → ∃ w : Fin (κ + 1 + 1) → carrier_type, (∀ i, cost_structure k 2 U (w i)) ∧
      ∀ P, eval (fun i => (p i : dual_algebraic_closure_Q)) (polynomial_hom_rename_and_bind e (fun i => (n i : dual_algebraic_closure_Q)) P) = eval (fun i => (w i : dual_algebraic_closure_Q)) P := fun p h =>
    ⟨Fin.cons (p (e 0)) (Fin.cons (∑ i, n i * p i) fun j => p (e j.succ)), fun i => by
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
      exacts [lo u1 (h _), bounded_finite_sum u1 ev (T_monotone_in_both_args integral_operator_analytic) nn fun i => lo u1 (h i), lo u1 (h _)], fun P => (eval_substitution_expansion _ _ _ P).trans
        (congrArg (eval · P) (_root_.funext (Fin.cases (by simp) (Fin.cases (by simp) fun _ => by simp))))⟩
  obtain ⟨u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := unit_bounded_solution u1 ev li eval_composed_with_w_nonzero (fun _ => And.left) (j := 4) (T_monotone_in_both_args (weight_function_sieve_bilinear_intersection_axioms l1 prod_map_scalar_id))
    (fun _ : Unit => (polynomial_hom_rename_and_bind e fun i => (n i : dual_algebraic_closure_Q)).toLinearMap ∘ₗ shifted_value _ d) (d := d) (g prod_map_scalar_id (Nat.zero_le _)) (fun _ u => homogeneous_preserved_under_substitution _ _ (hf _ _ u))
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, period_matrix_col0, period_matrix_col1⟩ := hw p h; ⟨1, one_ne_zero, fun _ u q => ⟨_, bounded_polynomial_evaluation u1 ev l1 prod_map_scalar_id
      (fun i => up u1 (q i) zero_le_two) period_matrix_col0, by rw [one_mul, r]; exact (period_matrix_col1 _).trans (aeval_cons_one_X fr _ _)⟩⟩)
    (fun _ => (p.key _ _ (hf _ _ u)).2 dvd_rfl) h_mu_bound
  have as := associated_from_divisibility fr (u' := fun i => u' i) μ1 (by simp [a3]) (fun i o => by simp [a_le_t_minus_invR_times_J_with_Q i o]) ((p.key _ _ (hf _ _ _)).1 (a2 ()))
  obtain ⟨a', box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := D_orthogonal_to_basis u1 ev li eval_composed_with_w_nonzero (fun _ => And.left) fr nested_sum_type_x l1 prod_map_scalar_id _ (fun _ => homogeneous_preserved_under_substitution _ _) (isHomogeneous_X dual_algebraic_closure_Q)
    (g prod_map_scalar_id (sum_is_type_fn (by norm_num))) (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => let ⟨w, period_matrix_col0, period_matrix_col1⟩ := hw p h
      ⟨w, p, 1, one_ne_zero, period_matrix_col0, h, r ▸ period_matrix_col1, fun i => by simp [r]⟩) id (fun _ => e 0) p.eq p.off
  choose f hF using fun i => (fr dual_algebraic_closure_Q M δ).2.1 _ (D.map_field_element i)
  have ackermann_13 : D.F (e 0) ∉ D.I := fun m => renamed_variable_not_in_ideal e p.ind (weighted_family.affine_set D.prime D.hom D.map_field_element (two_pos.trans_le D.two).ne' D.maps D.nd
    ((bind₁_X_right D.F _).symm ▸ m))
  obtain ⟨f', c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := D_orthogonal_to_basis u1 ev li eval_composed_with_w_nonzero (fun _ => And.left) fr nested_sum_type_x iterated_schwartz_lemma_alg_closed delta_le_t_bound (AlgHom.id _ _) (fun _ => id) D.map_field_element (g delta_le_t_bound delta_le_t_bound)
    (fun x ⟨_, p, q, c, h, h', c0, r, r'⟩ => ⟨p, q, c, c0, fun i => lo u1 (h i), h', fun P => by rw [r]; rfl, congrFun r'⟩)
    Prod.fst Prod.snd (a := f) (fun g => by simp [hF, mul_comm]) (i := e 0) (by rwa [hF])
  obtain ⟨c, hc⟩ := weighted_family.span_single D.prime D.hom D.map_field_element (F' := fun i => main_result_6_2 fun μ => (f' (i, μ) : dual_algebraic_closure_Q)) (fun _ => hf _ _ _) D.nd
    (fun i j => c2 (i, j)) ackermann_13
  have c0 : c ≠ 0 := fun z => matrix_divisibility_implies_subspace_preservation (by simpa [z] using hc (e 0))
  choose g' d1 d2 using fun i => module_bounded_lift u1 ev li eval_composed_with_w_nonzero (fun _ => And.left) fr nested_sum_type_x delta_le_t_bound lt (g lt delta_le_t_bound)
    (fun x ⟨_, p, _, _, h, _, _, r, _⟩ => ⟨p, h, r⟩) c1 c0 hc (ce i)
  let B := Sum.elim (fun i => (n i : carrier_type)) (Sum.elim u' (Sum.elim a' (Sum.elim f' fun q : _ × _ => g' q.1 q.2)))
  have hB : ∀ i, cost_structure k 12 U (B i) := Sum.rec (fun i => up u1 (nn i) (by norm_num)) (Sum.rec (fun i => up u1 (a1 i) (by norm_num))
    (Sum.rec (fun i => up u1 (box_power i) (by norm_num)) (Sum.rec (fun i => up u1 (c1 i) (by norm_num)) fun q => d1 _ _)))
  obtain ⟨s, ε, hs⟩ : ∃ s, ∃ _ : Fin (M + 1) ⊕ bounded_poly_property (κ + 1) d ⊕ Fin (M + 1) × bounded_poly_property (κ + 1) d ⊕ Fin (M + 1) × bounded_poly_property M δ ⊕
      Fin (M + 1) × Fin (M + 1) × bounded_poly_property M t ≃ Fin s, M + δ + s + d + t ≤ T 30 k := ⟨_, Fintype.equivFin _, by
    have : _ ≤ T 25 k := T_monotone_in_both_args (weight_function_sieve_bilinear_intersection_axioms l1 prod_map_scalar_id)
    have : _ ≤ T 25 k := T_monotone_in_both_args (card_product_bound_T nested_sum_type_x (weight_function_sieve_bilinear_intersection_axioms l1 prod_map_scalar_id))
    have : _ ≤ T 25 k := T_monotone_in_both_args (card_product_bound_T nested_sum_type_x (weight_function_sieve_bilinear_intersection_axioms iterated_schwartz_lemma_alg_closed delta_le_t_bound))
    have : _ ≤ T 25 k := card_product_bound_T nested_sum_type_x (card_product_bound_T nested_sum_type_x (weight_function_sieve_bilinear_intersection_axioms iterated_schwartz_lemma_alg_closed lt))
    have : T 20 k ≤ T 25 k := T_monotone_in_both_args le_rfl
    have : 9 * T 25 k ≤ T 30 k := T_inequality_via_sum_indices 1 25 (Le.mul .le_of_le_default (.le_of_le_R le_rfl))
    simp only [Fintype.card_sum]
    omega⟩
  refine ⟨⟨s, d, t, e, fun i => ε (.inl i), fun μ => ε (.inr (.inl μ)), fun i μ => ε (.inr (.inr (.inl (i, μ)))),
    fun i μ => ε (.inr (.inr (.inr (.inl (i, μ))))), fun i l μ => ε (.inr (.inr (.inr (.inr (i, l, μ))))), μ, μ1, μ2⟩, B ∘ ε.symm, hs,
    fun i => (hB _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (T_inequality_via_sum_indices 2 37 (Le.pow (.le_of_le_R le_rfl) .le_of_le_default) : T 37 k ^ 12 ≤ T 40 k))
      (zero_le_one.trans u1)), ?_, ?_, c, c0, fun i => ?_⟩
  · simp [B, a3]
  · unfold approx_condition_A.A
    simp only [approx_condition_A.H, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr, SubringClass.coe_natCast]
    exact ⟨p.ind, as.irreducible p.join_adjoin_refinement, fun R m h => (p.key R m h).trans as.dvd_iff_dvd_left, box_scalar_multiple, card_le_two_pow_threshold⟩
  · simp only [approx_condition_A.F, approx_condition_A.number_field_discriminant_height_bounds, Function.comp_def, Equiv.symm_apply_apply, B, Sum.elim_inl, Sum.elim_inr]
    exact ⟨hc i, d2 i⟩
end effective_nullstellensatz_2.M.substitution
