import Proofs.height_bound_statements
import Proofs.growth_function_iterate_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open NumberField Height MvPolynomial Module diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.valuation_derivation_height_inequality
open Fintype (card)

namespace lift_valuation_bound

theorem iterated_lift_v_bound (hT : properties_algebraic_number_theory_minkowski) {G G' : ℕ → ℕ} (h_iso : Lift G G') (F : Type) [Field F]
    [NumberField F] (g : ℕ) : 1 + height_error_bound (G (G (G (G g)))) F ≤ height_error_bound (G' g) F := by
  obtain ⟨-, hmono, independent_on_Z, -, hmul⟩ := hT F
  have hG : good_function_structure_probabilistic_independence_bounds G := h_iso.1
  have hb : 1 ≤ G (G (G (G g))) := le_trans (by omega) (g_lower_bound_plus_two hG (G (G (G g))))
  have h1 : (1 : ℝ) ≤ height_error_bound (G (G (G (G g)))) F :=
    le_trans (by exact_mod_cast hb) (independent_on_Z _)
  have h2 : ((2 : ℕ) : ℝ) * height_error_bound (G (G (G (G g)))) F ≤ height_error_bound (2 * G (G (G (G g)))) F := hmul _ 2
  have h3 : 2 * G (G (G (G g))) ≤ G' g :=
    (g_lower_bound_double hG _).trans (iterate_le_lift h_iso (by norm_num : 5 ≤ 99) g)
  have h4 := hmono _ _ h3
  push_cast at h2
  linarith

end lift_valuation_bound

open lift_valuation_bound in
theorem main_result_v_bound : lift_valuation_bound := by
  intro h_final_hypothesis G G' h_iso hL hR hF g P T B _ u theta_in_nonunits h_dual_derivations hB hu left_kernel_of_one_minus_eps
  classical
  obtain ⟨ht_component, ht_component_2, -, -, -, -, h_invariant, derivation_bound, -⟩ := hL
  have hG : good_function_structure_probabilistic_independence_bounds G := h_iso.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  have hx : ∀ b, bounded_dependence_with_constant g E.y (P.x b) := theta_in_nonunits.2.2.1
  have hT : Function.Injective T := theta_in_nonunits.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := theta_in_nonunits.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := theta_in_nonunits.1; omega
  have hg2 : g + 2 ≤ G g := g_lower_bound_plus_two hG g
  have h_g4_le_a : G g + 2 ≤ G (G g) := g_lower_bound_plus_two hG (G g)
  have h_exponent_ge_six : G (G g) + 2 ≤ G (G (G g)) := g_lower_bound_plus_two hG (G (G g))
  have iterate_lower_bound_2 : G (G (G g)) + 2 ≤ G (G (G (G g))) := g_lower_bound_plus_two hG (G (G (G g)))
  have h_subset_4 : ∀ β i, bounded_dependence_with_constant (G g) E.y (u β i) := fun β i =>
    (ht_component_2 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    left_kernel_of_one_minus_eps β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb h_log_height_nonneg_2 h_q_plus_one_bound using fun p : B × Fin P.n => h_invariant E (G g) (u p.1 p.2) (h_subset_4 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have xi_comp_inl_eq : ∀ p, ξ ∘ sum_map_id_inl p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (sum_map_id_inl p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, xi_comp_inl_eq]
    exact h_log_height_nonneg_2 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := product_le_growth_function hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have h_xi_in_s : ∀ l, bounded_dependence_with_constant (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact property_monotone_degree_transcendence_basis_existence_3_3 (growth_function_lower_bound_b hG g) (hx (T t))
    · exact h_subset_4 p.1 p.2
  obtain ⟨h_r_exists_2, h_r_bound_2, h_approx_bound_12⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => property_monotone_degree_transcendence_basis_existence_3_3 (growth_function_lower_bound_b hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact h_xi_in_s l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.adjoin_eq_top]
      exact IntermediateField.mem_top)

  have pade_approx_main : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → bounded_dependence_with_constant (G^[k] g) E.y f → bounded_dependence_with_constant (G' g) E.y f :=
    fun hk hf => property_monotone_degree_transcendence_basis_existence_3_3 (iterate_le_lift h_iso hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, bounded_dependence_with_constant k E.y f → bounded_dependence_with_constant (G k) E.y f⁻¹ :=
    fun hf => (ht_component E _ _ _ hf hf).2.2.2.1
  have h_theta_transform : ∀ s (p : B × Fin P.n), bounded_dependence_with_constant (G (G (G g))) E.y (P.shift_deriv s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → bounded_dependence_with_constant (G (G g)) E.y (m : P.K) := fun m hm =>
      (ht_component E _ _ _ (h_subset_4 p.1 p.2) (h_subset_4 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine derivation_bound E (G (G g)) (P.shift_deriv s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (property_monotone_degree_transcendence_basis_existence_3_3 (growth_function_lower_bound_b hG _) (h_subset_4 p.1 p.2))
    show bounded_dependence_with_constant (G (G g)) E.y (P.shift_deriv s (P.x (T l)))
    rw [h_dual_derivations l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have h_extra_33 : ∀ β, bounded_dependence_with_constant (G^[6] g) E.y (P.determinant_ratio (u β))⁻¹ := by
    intro β
    have h_p_divides : ∀ i j, bounded_dependence_with_constant (G (G (G (G g)))) E.y (P.shift_deriv j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (ht_component E _ _ _ (h_theta_transform j (β, i))
        (property_monotone_degree_transcendence_basis_existence_3_3 (growth_function_lower_bound_b hG _) (hInv (h_subset_4 β i)))).2.1
    have det_bound_divisibility := (ht_component_2 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.shift_deriv j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) h_p_divides
    exact hInv det_bound_divisibility
  have h_q_lt_two_pow : ∀ p : B × Fin P.n, bounded_dependence_with_constant (G^[5] g) E.y (aeval (ξ ∘ sum_map_id_inl p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((ht_component_2 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ sum_map_id_inl p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, integrality_degree_monotone_polynomial_homogenization_lift (g_lower_bound_double hG _) (degree_pderiv (hQb p) none),
        one_has_property _, by simp, by simp⟩)
    rw [xi_comp_inl_eq]
    cases o with
    | none => exact property_monotone_degree_transcendence_basis_existence_3_3 ((growth_function_lower_bound_b hG _).trans (growth_function_lower_bound_b hG _)) (h_subset_4 p.1 p.2)
    | some t => exact property_monotone_degree_transcendence_basis_existence_3_3 (iterate_monotone_field_jacobian_criterion_main hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let lie_adjugation_intertwining := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let weight_decomposition_proximity := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.shift_deriv q.1 (u q.2.1 q.2.2)
  let valuation_integrality_spectral := Finset.univ.image fun β => (P.determinant_ratio (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ sum_map_id_inl p) (pderiv none (Q p)))⁻¹
  refine ⟨h_r_exists_2 ∪ Finset.univ.image ξ ∪ lie_adjugation_intertwining ∪ weight_decomposition_proximity ∪ valuation_integrality_spectral ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := h_r_bound_2.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have matrix_divisibility_implies_subspace_preservation : lie_adjugation_intertwining.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have four_element_fin_vector : weight_decomposition_proximity.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact product_le_growth_function hG (by omega) (by omega))
    have shifted_cl_index : valuation_integrality_spectral.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have main_result_89 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (h_r_exists_2 ∪ Finset.univ.image ξ ∪ lie_adjugation_intertwining ∪ weight_decomposition_proximity ∪ valuation_integrality_spectral ∪ E6).card ≤
        h_r_exists_2.card + (Finset.univ.image ξ).card + lie_adjugation_intertwining.card + weight_decomposition_proximity.card + valuation_integrality_spectral.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have reduction_coordinate_height_dichotomy : 6 * G (G g) ≤ G (G (G g)) := product_le_growth_function hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := iterate_le_lift h_iso (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, lie_adjugation_intertwining, weight_decomposition_proximity, valuation_integrality_spectral, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact pade_approx_main (k := 2) (by norm_num) (h_r_bound_2.2 f hf)
    · exact pade_approx_main (k := 1) (by norm_num) (h_xi_in_s l)
    · exact pade_approx_main (k := 2) (by norm_num) (hInv (h_subset_4 p.1 p.2))
    · exact pade_approx_main (k := 3) (by norm_num) (h_theta_transform q.1 q.2)
    · exact pade_approx_main (by norm_num) (h_extra_33 β)
    · exact pade_approx_main (by norm_num) (h_q_lt_two_pow p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ h_r_exists_2 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ lie_adjugation_intertwining ∨ f ∈ weight_decomposition_proximity ∨ f ∈ valuation_integrality_spectral ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have h_in_or_inv : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have h_inv_f_in_a : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have h_shift_deriv_mem : ∀ s l, P.shift_deriv s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.shift_deriv s (P.x (T t)) ∈ z.A
      rw [h_dual_derivations t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have h_is_integral_4 : ∀ β, (P.determinant_ratio (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have bounded_section_degree : ∀ p, (aeval (ξ ∘ sum_map_id_inl p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have h_q_exists_4 : ∀ p, z.val (aeval (ξ ∘ sum_map_id_inl p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (val_inverse z (val_aeval_on_A z (ξ ∘ sum_map_id_inl p) (fun o => h_in_or_inv _) _).1 (bounded_section_degree p) (by rw [xi_comp_inl_eq]; exact h_q_plus_one_bound p)).1
  have htan := implicit_function_theorem_val (fun s => P.shift_deriv s) ξ ρ hρ (fun s t => h_dual_derivations t s) z h_in_or_inv h_shift_deriv_mem
    (jacobian_determinant_nonzero_valuation_derivation_height_inequality ξ Q z h_in_or_inv h_q_exists_4)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ p, main_estimates_and_descent (G (G (G g))) (ρ p) := fun p =>
    degree_bound_rename_injective (sum_map_id_inl_injective p) (integrality_degree_monotone_polynomial_homogenization_lift (growth_function_lower_bound_b hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) homogeneous_poly_eval_bound_galois_valuation_analytic_structure F _ _ htan with hex | hineq
  · exact Or.inl (eval_vanishes_monotone (iterate_le_lift h_iso (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.determinant_ratio (u β)) ∈ z.A ∧ cauchy_determinant (fun l => z.val (ξ l))
      (fun s l => z.val (P.shift_deriv s (ξ l))) (I β) = z.val (P.determinant_ratio (u β)) := fun β =>
    derivation_wronskian_valuation_membership (fun s => P.shift_deriv s) ξ z (I β) (fun t => hu0 β t) (fun t => h_in_or_inv _) (fun t => h_inv_f_in_a (β, t))
      (fun s t => h_shift_deriv_mem s _)
  have kernel_nonzero : ∀ β, cauchy_determinant (fun l => z.val (ξ l)) (fun s l => z.val (P.shift_deriv s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (val_inverse z (hfr β).1 (h_is_integral_4 β) (left_kernel_of_one_minus_eps β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => kernel_nonzero (a w)) (fun w => kernel_nonzero (b w))
  have heq : height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b =
      height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (fun l => z.val (ξ l)) (fun s l => z.val (P.shift_deriv s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.determinant_ratio (u β))) =
        fun β => cauchy_determinant (fun l => z.val (ξ l)) (fun s l => z.val (P.shift_deriv s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (product_four_le_g hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := height_inequality_number_field (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, valuation_one_is_one_height_bound_algebraic_independence]) (G (G g)) g (G (G (G g)))
    (fun l => h_approx_bound_12 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  have h_log_height_bound_3 := iterated_lift_v_bound h_final_hypothesis h_iso F g
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left h_log_height_bound_3 moller_character_formula
  rw [mul_add, mul_one] at hdt
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
