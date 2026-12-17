import Proofs.lie_algebra_weight_support
import Proofs.poly_approximation_bounds
import Proofs.archimedean_height_extension
import Proofs.frobenius_root_frame
import Proofs.approximation_integrality
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 lie_adjugation_intertwining.contraction_like_map approximation_integrality

theorem approximation_integrality.lead : lead_condition := fun _ _ _ ackermann_13 z h =>
  ⟨_, Polynomial.leadingCoeff_ne_zero.2 ackermann_13, root_integral_coeff_bound ackermann_13 z h _ (.inl rfl), root_integral_coeff_bound ackermann_13 z h _ (.inr rfl)⟩

theorem unique_solution_bound : field_extension_degree_bound_field_extension_approximation := fun κ κ' _ _ 𝓡 => (bounded_solution_extension approximation_integrality.lead κ κ' 𝓡).elim fun c h => ⟨c + 1, fun x k X fd hX hx s => by
  obtain ⟨z, k', a, b, d, e, f⟩ := h x k X.exp fd (prime_at_least_two hX) hx s
  exact ⟨z, k', a, b, d.trans (Nat.mul_le_mul_right _ c.le_succ), fun i => ⟨(e i).1, (e i).2.mono (exp_power_inequality_approximation_integrality hX _ c)⟩, f⟩⟩

namespace matrix_constraint_torus
variable {n l c : ℕ} (H : frobenius_lift_framework.graded_structure n l) (μ : Fin l → ℤ) (w : List (Fin n × Fin c)) (J : Set (Fin n))
def log_ratio_expr {A : Type} [CommRing A] (z : Fin c → A) : sq_matrix n A := (w.map fun p => algebraic_group_decomposition.x H p.1 (z p.2)).prod
def respects_quadratic_scaling : Set (MvPolynomial ((Fin n × Fin n) ⊕ Fin c) ℚ) := {f | ∃ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ ∧ f = log_ratio_expr H w (fun r => MvPolynomial.X (.inr r)) i j ∨
  i ∈ J ∧ f = (log_ratio_expr H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j)) : sq_matrix n (MvPolynomial _ ℚ)) i j}
theorem vanishing_iff_conditions (M : sq_matrix n ℂ) (z : Fin c → ℂ) : (∀ f ∈ respects_quadratic_scaling H μ w J, MvPolynomial.aeval (Sum.elim (fun q : _ × _ => M q.1 q.2) z) f = 0) ↔
    strict_weight_vanishing H μ (log_ratio_expr H w z) ∧ ∀ i ∈ J, ∀ j, (log_ratio_expr H w z * M) i j = 0 := by
  let φ := (MvPolynomial.aeval (R := ℚ) (Sum.elim (fun q : _ × _ => M q.1 q.2) z)).toRingHom
  have a : φ.mapMatrix (log_ratio_expr H w fun r => MvPolynomial.X (.inr r)) = log_ratio_expr H w z := by
    rw [log_ratio_expr, map_list_prod, List.map_map]
    exact congrArg _ (List.map_congr_left fun p _ => (algebraic_group_decomposition.map_x_component φ ((two_ne_zero' ℚ).isUnit.map (algebraMap ℚ _))
      _ _).trans (congrArg _ (MvPolynomial.aeval_X _ _)))
  have b : φ.mapMatrix (log_ratio_expr H w (fun r => MvPolynomial.X (.inr r)) * of fun i j => MvPolynomial.X (.inl (i, j))) = log_ratio_expr H w z * M := by
    rw [map_mul, a]
    exact congrArg _ (Matrix.ext fun i j => MvPolynomial.aeval_X _ _)
  rw [← b, ← a]
  refine ⟨fun h => ⟨fun i j k => h _ ⟨i, j, .inl ⟨k, rfl⟩⟩, fun i k j => h _ ⟨i, j, .inr ⟨k, rfl⟩⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ _ ⟨i, j, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
  exacts [h i j k, h' i k j]
theorem short_product_in_submodule (h : ∀ p ∈ w, H.wt p.1 ≠ 0) (A : Subring ℂ) (z : Fin c → ℂ) (m : ∀ i, z i ∈ A) : log_ratio_expr H w z ∈ algebraic_group_decomposition.G H ⊤ A :=
  Submonoid.mem_sup_right (list_prod_mem fun _ k => by
    obtain ⟨p, k', rfl⟩ := List.mem_map.1 k
    exact Submonoid.subset_closure ⟨p.1, h p k', trivial, _, m _, rfl⟩)

theorem tor (R : ∀ i, H.wt i ≠ 0 → ∀ ν (u : ℂˣ) (a : ℂ), H.nat_poly_bound_growth_bound_predicates ν u * algebraic_group_decomposition.x H i a = algebraic_group_decomposition.x H i ((u ^ (H.wt i ⬝ᵥ ν) : ℂˣ) * a) * H.nat_poly_bound_growth_bound_predicates ν u)
    {t : sq_matrix n ℂ} (m : t ∈ algebraic_group_decomposition.T H ⊤) : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ s : List (Fin n × ℂ), (∀ p ∈ s, H.wt p.1 ≠ 0) →
      ∃ s' : List (Fin n × ℂ), s'.length = s.length ∧ (∀ p ∈ s', H.wt p.1 ≠ 0) ∧
        (s.map fun p => algebraic_group_decomposition.x H p.1 p.2).prod * t = t * (s'.map fun p => algebraic_group_decomposition.x H p.1 p.2).prod := by
  have : (∃ d, (∀ i, d i ≠ 0) ∧ t = diagonal d) ∧ ∀ i a, H.wt i ≠ 0 → ∃ a', algebraic_group_decomposition.x H i a * t = t * algebraic_group_decomposition.x H i a' := by
    unfold algebraic_group_decomposition.T at m
    induction m using Submonoid.closure_induction with
    | mem g k =>
      obtain ⟨ν, u, -, -, rfl⟩ := k
      exact ⟨⟨_, fun i => Units.ne_zero _, rfl⟩, fun i a k => ⟨(u ^ (H.wt i ⬝ᵥ ν))⁻¹.1 * a, by rw [R i k, Units.mul_inv_cancel_left]⟩⟩
    | one => exact ⟨⟨1, fun _ => one_ne_zero, rfl⟩, fun i a _ => ⟨a, by rw [mul_one, one_mul]⟩⟩
    | mul g g' _ _ a b =>
      obtain ⟨⟨d, d0, e⟩, a⟩ := a
      obtain ⟨⟨d', h_finrank_nonneg_2, e'⟩, b⟩ := b
      refine ⟨⟨_, fun i => mul_ne_zero (d0 i) (h_finrank_nonneg_2 i), by rw [e, e', diagonal_mul_diagonal]⟩, fun i x k => ?_⟩
      obtain ⟨x, a⟩ := a i x k
      obtain ⟨x, b⟩ := b i x k
      exact ⟨x, by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]⟩
  refine ⟨this.1, fun s h => ?_⟩
  induction s with
  | nil => exact ⟨[], rfl, h, by simp⟩
  | cons p s ih =>
    obtain ⟨s', a, b, e⟩ := ih fun q k => h q (List.mem_cons_of_mem _ k)
    obtain ⟨x, e'⟩ := this.2 p.1 p.2 (h p List.mem_cons_self)
    exact ⟨(p.1, x) :: s', congrArg (· + 1) a, List.forall_mem_cons.2 ⟨h p List.mem_cons_self, b⟩, by
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
end matrix_constraint_torus

open matrix_constraint_torus in
theorem galois_image_membership : rational_point_approximation_bound := fun s => by
  classical
  obtain ⟨c₀, -, semiconj_submodule⟩ := algebraic_group_decomposition.differential_order.bounded_root_element_factorization_holds _ _ s.H s.hH.1
  obtain ⟨c₁, -, nat_literal_bound⟩ := algebraic_group_decomposition.approximate_derivation_structure _ _ s.H s.hH.1
  have ok : ∀ c, algebraic_group_decomposition.base_change_data c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have R := (nat_literal_bound ⊤ ℂ ⊤ (ok _)).2
  obtain ⟨c₂, pj⟩ := proj approximation_integrality.lead (fun L _ _ => ring_hom_extension_exists) (Fin 2) (Fin s.s.N)
  choose c hc using fun (w : List (Fin s.s.N × Fin c₀)) J => bounded_solution_extension approximation_integrality.lead _ _ (respects_quadratic_scaling s.H s.μ w J)
  refine ⟨(c₂ + 1) * ((List.finite_length_le _ c₀).toFinset ×ˢ Finset.univ).sup c.uncurry + 1, c₀, fun k X L Λ q m fd hX hL g f e => ?_⟩
  obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := pj k _ L fd (prime_at_least_two hX) hL g
  obtain ⟨u, u1, double_submodule_via_product, t, triple_product_of_t_minus_one_is_zero, u4⟩ := semiconj_submodule ⊤ ℂ ⊤ 1 trivial (ok _) 0 q m (by rwa [algebraic_group_decomposition.one_in_span, algebraic_group_decomposition.one_in_span, one_mul, mul_one])
  obtain ⟨⟨d, d0, rfl⟩, T⟩ := tor s.H (fun i k => (R.2 i k).2.2.1) triple_product_of_t_minus_one_is_zero
  obtain ⟨u', v1, v2, v3⟩ := T u fun p k => (double_submodule_via_product p k).1
  obtain ⟨w, z, rfl⟩ := property_R_monotone_with_params u' (v1.trans_le u1)
  rw [v3, List.map_map] at u4
  rw [List.length_map] at v1
  have w_is_grade_zero : ∀ p ∈ w, s.H.wt p.1 ≠ 0 := fun p k => v2 _ (List.mem_map_of_mem k)
  have shifted_finsupp_construction : ∀ a, a ∈ weight_support_set s Λ ↔ a ∈ Submodule.pi {i | s.H.wt i ∉ Λ} fun _ => (⊥ : Submodule ℂ ℂ) := fun a =>
    forall_congr' fun i => not_imp_comm
  obtain ⟨b, k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := hc w {i | s.H.wt i ∉ Λ} (fun q => M q.1 q.2) k _ fd
    ((prime_at_least_two hX).trans (le_self_pow₀ (by linarith [prime_at_least_two hX]) c₂.succ_ne_zero)) (fun q => m1 _ _) ⟨z, (vanishing_iff_conditions _ _ _ _ _ _).2
      ⟨fun i j h => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans ((congrFun₂ u4 i j).symm.trans (f i j h)))).resolve_left (d0 i),
        fun i h j => (mul_eq_zero.1 ((diagonal_mul d _ i j).symm.trans (by
          rw [← mul_assoc, show diagonal d * log_ratio_expr s.H w z = q from u4.symm]
          exact (shifted_finsupp_construction _).1 ((e fun r => M r j).2 fun l => funext fun r => congrFun₂ (double_poly_map l) r j) i h))).resolve_left (d0 i)⟩⟩
  rw [vanishing_iff_conditions] at K_difference_in_span
  have cl := Finset.le_sup (f := c.uncurry) (Finset.mk_mem_product ((List.finite_length_le _ c₀).mem_toFinset.2 (v1.trans_le u1))
    (Finset.mem_univ {i | s.H.wt i ∉ Λ}))
  have make_tuple : ∀ v, (∀ l, L l *ᵥ v = 0) → log_ratio_expr s.H w b *ᵥ v ∈ weight_support_set s Λ := fun v h => (shifted_finsupp_construction _).2 fun i a => by
    rw [← ad_J_is_idempotent_cubed v h, mulVec_mulVec]
    exact (Submodule.mem_bot ℂ).2 (Finset.sum_eq_zero (s := .univ) fun j _ => mul_eq_zero_of_left (K_difference_in_span.2 i a j) (v j))
  refine ⟨k', b, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma.trans (Nat.mul_le_mul_right _ (cl.trans ((Nat.le_mul_of_pos_left _ c₂.succ_pos).trans (Nat.le_succ _)))),
    fun i => ⟨(pair_four_eq_neg_2 i).1, denominable_element.mono (denominable_element.up (prime_at_least_two hX) (Nat.mul_le_mul_left _ cl) (by rw [pow_mul]; exact (pair_four_eq_neg_2 i).2)) (exp_power_inequality_approximation_integrality hX _ _)⟩,
    _, short_product_in_submodule _ w w_is_grade_zero _ b fun i => Subring.subset_closure ⟨i, rfl⟩, K_difference_in_span.1, fun v => ⟨fun h => (e v).1 ((shifted_finsupp_construction _).2 (unit_matrix_submodule_membership (R.1 q m).1.1
      (R.1 _ (short_product_in_submodule _ w w_is_grade_zero ⊤ b fun _ => trivial)).1.1 _ (fun v a => (shifted_finsupp_construction _).1 (make_tuple v ((e v).1 ((shifted_finsupp_construction _).2 a)))) v ((shifted_finsupp_construction _).1 h))), make_tuple v⟩⟩
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
