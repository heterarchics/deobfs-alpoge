import Proofs.matrix_congruence_bounds
import Proofs.graded_analytic_functions
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex almost_complex_lattice_automorphic.Z.OpSubgroupStructure
open frobenius_lift_framework (rule_entry OpSubgroupStructure integrated matrix_reduction_relation map_int_to_rat)
open W (integrality_conditions_main nonvanishing_up_to_scalar)
open lie_adjugation_intertwining (compatible_embedding_structure support_function_maximizer_membership complex_structure_data)

def polynomial_expression_quadratic_form_packing_bounds {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
def quadratic_form_expr {R : Type} [CommSemiring R] (w P : R) : R := (1 + ((1 + w) * P + w)) * P + ((1 + w) * P + w)
open Classical in
def special_mu_set {D₀ D : data_bundle_almost_complex_lattice_automorphic} (A : Finset (compatible_embedding_structure D₀ D)) (s t : Finset (sq_matrix D₀.n ℚ)) (u : vec_2 D₀.n ℝ) : Finset (vec_2 D.n ℝ) :=
  (A ×ˢ s ×ˢ t).image fun q => integrality_conditions_main (q.1 * q.2.1 * q.2.2) u
theorem x_in_eigenspace {D₀ D : data_bundle_almost_complex_lattice_automorphic} {A : Finset (compatible_embedding_structure D₀ D)} {s t u b} :
    b ∈ special_mu_set A s t u ↔ ∃ α ∈ A, ∃ g ∈ s, ∃ g' ∈ t, integrality_conditions_main (α * g * g') u = b := by
  classical
  exact Finset.mem_image.trans ⟨fun ⟨q, m, e⟩ => let ⟨a, c⟩ := Finset.mem_product.1 m
    ⟨_, a, _, (Finset.mem_product.1 c).1, _, (Finset.mem_product.1 c).2, e⟩, fun ⟨α, a, g, c, g', d, e⟩ =>
      ⟨(α, g, g'), Finset.mem_product.2 ⟨a, Finset.mem_product.2 ⟨c, d⟩⟩, e⟩⟩
theorem product_image_card_bound {D₀ D : data_bundle_almost_complex_lattice_automorphic} (A : Finset (compatible_embedding_structure D₀ D)) (s t u) : (special_mu_set A s t u).card ≤ A.card * (s.card * t.card) := by
  classical
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_product, Finset.card_product])
theorem main_inequality_bound_quadratic_form_packing_bounds {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (derivation_integrality : 2 ≤ U) (eisenstein_lambert_series : 0 < J) (kappa_injective : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (spec_condition_a : 0 ≤ T)
    (height_zero_real : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊polynomial_expression_quadratic_form_packing_bounds c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * polynomial_expression_quadratic_form_packing_bounds c U := by rw [polynomial_expression_quadratic_form_packing_bounds]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) eisenstein_lambert_series

theorem main_hypothesis_bundle_holds_for_all_states (S : zeta_measure_structure) : analytic_functions_and_graded_rings.main_hypothesis_bundle_2_analytic_functions_and_graded_rings S := by
  intro holds_quadratic_form_packing_bounds aux compatibility_condition_holds_lattice_conjugation_properties vanishing_characterization pl lp cls seminorm_vanishes_on_j D₀ cr n
  classical
  by_cases al : polynomial_data_structure (S.C D₀)
  swap
  · exact ⟨0, fun _ X _ _ _ _ _ x _ _ _ _ _ _ _ _ _ _ _ _ one_point_to_k => (al ⟨x, one_point_to_k.1.1, X, bounded_growth_implies_nonvanishing one_point_to_k.1.1 one_point_to_k.2.1⟩).elim⟩
  obtain ⟨c₁, holds_quadratic_form_packing_bounds⟩ := holds_quadratic_form_packing_bounds D₀ cr al n
  obtain ⟨c₂, aux⟩ := aux n
  obtain ⟨c₃, lp⟩ := lp D₀ cr
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_destructured_2, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + quadratic_form_expr U (polynomial_expression_quadratic_form_packing_bounds c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (property_monotone_in_cover ((4 * .X ^ 2 + .X + quadratic_form_expr .X (polynomial_expression_quadratic_form_packing_bounds c₂ .X + 1)) ^ c₂)).imp fun e h U q => le_of_eq_of_le ?_ (h U q)
    simp only [quadratic_form_expr, polynomial_expression_quadratic_form_packing_bounds, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  generalize 2 * D₀.n ^ 2 = a at cls
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 star_preserves_lie_bracket one_point_to_k one_point_to_pair_snd x_proj_special _ cp hX st st' ad_orthogonality transfer_prop_b
  obtain ⟨h_remaining_16, bounded_of_succ, lv, span_of_pair, iterated_schwartz_lemma_alg_closed, lambda_slope, ι, Y₀, h_eval_nonzero, box_nat, hA⟩ := id s0
  have real_power_identity : ∀ q, M.Coprime q → OpSubgroupStructure q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have g_indexed_property_equiv := real_power_identity p (Nat.coprime_mul_iff_right.1 cp).1
  have inf_step_bound_mid := real_power_identity p' (Nat.coprime_mul_iff_right.1 cp).2
  have mu_prime_at_base := weighted_sum_implies_E_positive st
  obtain ⟨etale_mod_p_lifting, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨ring_axiom_rules, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 g_indexed_property_equiv.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 inf_step_bound_mid.2.2
  have fin : ∀ Q : vec_2 D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (integrality_conditions_main (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ support_function_maximizer_membership D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ special_mu_set A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (transfer_prop_b (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [pushforward_witness_existence (m₁ (a α i)) (m₂ (a' α i)), pushforward_witness_existence (zero_set_in_family mu_prime_at_base) (zero_set_in_family mu_prime_at_base)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, x_in_eigenspace.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! tower_one_lower_bound
  have psi_alpha : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (nat_plus_one_le_pow_of_two_le span_of_pair (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans span_of_pair)) l')
  rw [pow_mul, pow_mul] at tower_one_lower_bound
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at tower_one_lower_bound psi_alpha
  push_cast at psi_alpha
  have variable_inr : 0 ≤ a * X := by positivity
  have unit_X_power : X ≤ U := (pow_one X).symm.trans_le (psi_alpha X 1 (by linarith) (by linarith) (by omega))
  have derivation_integrality := span_of_pair.trans unit_X_power
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, span_inclusion, ch, w₁, w₂, lw, pb⟩ := holds_quadratic_form_packing_bounds D ι Y₀ h_remaining_16 bounded_of_succ h_eval_nonzero
  have base_u_squared : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (psi_alpha (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have tail_zero_implies_bounded := base_u_squared w (le_self_add.trans em.pos.2.2.2.2)
  have projective_bounded_module := base_u_squared r (le_add_self.trans em.pos.2.2.2.2)
  have base_u_squared_2 := base_u_squared w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ compatible_subring_structure D₀ p E (M ^ 3), rho_structure ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := matrix_product_denominator_bound (hA α i).1 lv.1 (hA α i).2.1 (fractional_ideal_det_implies q) dg
    obtain ⟨p1, p2, two_pow_le_ack_three, -, f, pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition⟩ := pb _ _ bound_iterated k_leq_R_bound (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, two_pow_le_ack_three, by linarith, f, pow_four_le_two_pow, ad_H_is_diagonalizable, fun i => monotonicity_in_bound (hecke_Hv_satisfies_condition i) (psi_alpha _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have pi_type_subset : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ compatible_subring_structure D₀ p E (M ^ 3) → ↑t ⊆ compatible_subring_structure D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(special_mu_set A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := x_in_eigenspace.1 m
    rw [matrix_product_composition_filtered_ring_approximation]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have one_le_I_one : ↑({1} : Finset (sq_matrix D₀.n ℚ)) ⊆ compatible_subring_structure D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ zero_set_in_family mu_prime_at_base
  obtain ⟨Ξ, h_xi_subset, i0, i_two_ge_one, inv_gamma_mul_eq_one, h_lift_cond_2⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (integrality_conditions_main · x) ⊆ Ξ ∧ special_mu_set A {1} s₁ y ⊆ Ξ ∧ special_mu_set A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (integrality_conditions_main · x) ∪ special_mu_set A {1} s₁ y ∪ special_mu_set A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x one_point_to_k.1.1) fun m => pi_type_subset one_le_I_one m₁ one_point_to_pair_snd.1.1 m) fun m => pi_type_subset m₁ m₂ x_proj_special.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, log_n_upper_bound span_of_pair lambda_slope etale_mod_p_lifting n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (product_image_card_bound _ _ _ _))) (product_image_card_bound _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, matrix_entry_bound_conjTranspose, wr⟩ := ch Ξ h_xi_subset
  have p_adic_prime_nonzero : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at h_lift_cond_2
  replace matrix_entry_bound_conjTranspose := monotone_in_bound_schwarz_lemma_monotonicity_4 matrix_entry_bound_conjTranspose (psi_alpha _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := vector_bound_propagation matrix_entry_bound_conjTranspose
  have hp : ∀ b ∈ A.image (integrality_conditions_main · x), nonvanishing_up_to_scalar (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (zero_set_in_family mu_prime_at_base))).1 x one_point_to_k.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact monotone_in_bound_schwarz_lemma_monotonicity_3 (hs _ (h_xi_subset (i0 m)) _ (this (implies_nonvanishing_schwarz_lemma_monotonicity em (h_xi_subset (i0 m))) (bounded_growth_implies_nonvanishing one_point_to_k.1.1 one_point_to_k.2.1)))
      (by nlinarith [mul_le_mul base_u_squared_2 unit_X_power (by linarith) (by linarith)])
  obtain ⟨K, K0, F, main_upper_bound_expression, approx_zero_diophantine_approximation_main_3, tail_span, shift_deriv, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h bounded_of_succ ⟨⟨r, _, z, (base_u_squared _ le_rfl).trans UY, em, span_inclusion,
    monotone_in_bound_schwarz_lemma_monotonicity_4 matrix_entry_bound_conjTranspose UY⟩, wr, lv, by linarith, by linarith, h_xi_subset, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (special_mu_set A s₁ s₂ x') d Z R (quadratic_form_expr w (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1)) 0 hp
    (ad_orthogonality.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ polynomial_expression_quadratic_form_packing_bounds c₂ U by rw [polynomial_expression_quadratic_form_packing_bounds]; positivity)
        have := ZX.trans unit_X_power
        have : 0 ≤ polynomial_expression_quadratic_form_packing_bounds c₂ U := by rw [polynomial_expression_quadratic_form_packing_bounds]; positivity
        simp only [quadratic_form_expr]
        push_cast
        gcongr) (he U derivation_integrality)) d.cast_nonneg) tower_one_lower_bound)
  have block_embed : ∀ α ∈ A, ∀ δ ∈ D₀.tag_of (M ^ 3), ∃ γ ∈ Γ, ∀ (g : sq_matrix D₀.n ℚ) u, integrality_conditions_main (α * (map_int_to_rat δ.1 * g)) u = multiplicative_action_instance γ (integrality_conditions_main (α * g) u) :=
    fun α i δ q => ((compatibility_condition_holds_lattice_conjugation_properties D₀ D n X Γ M A h_destructured_2 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, matrix_product_composition_filtered_ring_approximation, mapped_eval_equals_eigenvalue]⟩
  have delta_mul_preserves_relation := (vanishing_characterization D).2.2 Γ lv.2.2.2 _ F main_upper_bound_expression
  have construct_submodule_family : ∀ {q} (u : rule_entry q) (t₀ t₁ : Finset (sq_matrix D₀.n ℚ)) u₀ u₁ (j : ℕ), OpSubgroupStructure q (M ^ 3) → complex_structure_data S M 𝒢 k X u₀ → complex_structure_data S M 𝒢 k X u₁ →
      matrix_reduction_relation (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ compatible_subring_structure D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.tag_of 3,
        ∃ δ ∈ D₀.tag_of (M ^ 3), ∃ g' ∈ t₀, map_int_to_rat γ.1 * g * map_int_to_rat γ⁻¹.1 = map_int_to_rat δ.1 * g') →
      (∀ g ∈ compatible_subring_structure D₀ q E (M ^ 3), ∃ δ ∈ D₀.tag_of (M ^ 3), ∃ g' ∈ t₁, g = map_int_to_rat δ.1 * g') → special_mu_set A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, integrated D F (integrality_conditions_main (α * g) u₀) ((K + j) * (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, integrated D F (integrality_conditions_main (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 matrix_conjugate ad_scaling_real_extended sub o α i
    by_contra! no
    obtain ⟨k', G, span_of_algebra_map_image, constraint_function, cone_membership_divisibility, norm_squared_bound, h_coeff_bound_5⟩ := shift_deriv j (special_mu_set {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := x_in_eigenspace.1 m
      sub (x_in_eigenspace.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := x_in_eigenspace.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G constraint_function.1.1
      ((seminorm_vanishes_on_j _ _ _ _ _ _ _ _ _ _ z one_pos cone_membership_divisibility).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.matrix_determinant_and_nullspace.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, inv_apply_2⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := star_preserves_lie_bracket γ c (aeval_monomial_in_V lq.1 𝒢 (inv_apply_2 _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := matrix_conjugate g m γ c
        obtain ⟨γ₁, c2, e1⟩ := block_embed α i δ c1
        have extended_sum_with_sigma := (pb α i g' (m0 m')).1.2 _ (scaled_sum_in_lattice c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (scaled_sum_in_lattice c p0.1.1)).2 _ (h_coeff_bound_5 _ extended_sum_with_sigma _ ((delta_mul_preserves_relation γ₁ c2 _ extended_sum_with_sigma _).1 ?_))
        have := (delta_mul_preserves_relation γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change integrated D F (multiplicative_action_instance γ₁ (integrality_conditions_main (α * g') _)) _
        change integrated D F (multiplicative_action_instance γ' (integrality_conditions_main (β * g) _)) _ at this
        rwa [← e1, ← e', ← mapped_eval_equals_eigenvalue, ← matrix_product_composition_filtered_ring_approximation, Matrix.mul_assoc, Matrix.mul_assoc, inverse_property, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, matrix_product_composition_filtered_ring_approximation, mapped_eval_equals_eigenvalue]) (by
        push_cast
        simp only [mul_one]
        exact main_inequality_bound_quadratic_form_packing_bounds derivation_integrality (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (psi_alpha _ _ E.cast_nonneg (by linarith) (by omega)))) span_of_algebra_map_image
          (base_u_squared w₁ (le_self_add.trans lw)) base_u_squared_2 (psi_alpha _ _ (by positivity) (by linarith) (by omega)) projective_bounded_module)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := ad_scaling_real_extended g c
    obtain ⟨δ', c2, g', m', e'⟩ := matrix_conjugate g₀ m δ⁻¹ (transfer_structure_congruence.set_antitone_in_M lq.2.1 (inv_mem c1))
    obtain ⟨γ, abs_le_one_cases, e1⟩ := block_embed α i _ (mul_mem c1 c2)
    have mm := x_in_eigenspace.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := integrality_conditions_main (α * g' * g₁) u₁)⟩
    have e2 : integrality_conditions_main (α * g₀) (integrality_conditions_main (map_int_to_rat δ.1 * g₁) u₁) = multiplicative_action_instance γ (integrality_conditions_main (α * g' * g₁) u₁) := by
      rw [matrix_product_composition_filtered_ring_approximation (α * g'), ← e1, mul_integral_extension_automorphism_2, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (map_int_to_rat δ.1),
        ← Matrix.mul_assoc (map_int_to_rat δ.1), show map_int_to_rat δ.1 * map_int_to_rat δ⁻¹.1 = 1 from gamma_map_mul_inverse δ, Matrix.one_mul, matrix_product_composition_filtered_ring_approximation (map_int_to_rat δ.1), ← matrix_product_composition_filtered_ring_approximation,
        Matrix.mul_assoc]
    have := constraint_function.2 γ⁻¹ (inv_mem abs_le_one_cases) _ (scaled_sum_in_lattice (lv.2.2.2 abs_le_one_cases) (h_xi_subset (sub (x_in_eigenspace.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [transfer_structure_congruence.action_inv_right, ← e2, show G (integrality_conditions_main (α * g₀) (integrality_conditions_main (map_int_to_rat δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact norm_squared_bound _ mm this
  obtain ⟨h_dense_subspace, l, fr, q⟩ := fin (integrated D F · (w * K)) (construct_submodule_family v' s₁ s₂ y x' _ inf_step_bound_mid one_point_to_pair_snd x_proj_special st' m₁ n₁
    (fun g m γ c => e₁ _ (ring_axiom_rules g (m₁ m) γ c).1) e₂ inv_gamma_mul_eq_one fun α i => by
      obtain ⟨_, m, o⟩ := construct_submodule_family v {1} s₁ x y ((K + w * K) * (⌊polynomial_expression_quadratic_form_packing_bounds c₂ U⌋₊ + 1) + w * K) g_indexed_property_equiv one_point_to_k one_point_to_pair_snd st one_le_I_one (Nat.one_le_pow _ _ mu_prime_at_base)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← mul_integral_extension_automorphism_2, mul_inv_cancel, Matrix.mul_one]⟩) e₁ i_two_ge_one
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [quadratic_form_expr]; ring)).mp (approx_zero_diophantine_approximation_main_3 _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := tail_span h_dense_subspace (fun b m => ⟨1, one_mem _, b, (q b m).2, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one b).symm⟩) l fr
  exact o (q b m).1

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
