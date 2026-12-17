import Proofs.nonvanishing_witness_degree
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
variable {N L W c₀ p₀ : ℕ}
theorem real_inequality_cds {W G U H u x : ℝ} (w : 2 ≤ W) (g : 1 ≤ G) (subfield_containment_prop : 1 ≤ U) (h : U ≤ H) (x0 : 0 ≤ x) (C0prime_lower_bound : x ≤ 2) (hu : u ≤ W * H) :
    x * U + G * (U + u) ≤ G * W ^ 3 * H := by
  have a : H ≤ W * H := le_mul_of_one_le_left (by linarith) (by linarith)
  have b : W * H ≤ G * (W * H) := le_mul_of_one_le_left (by linarith) g
  have c : G * (U + u) ≤ G * (W * H + W * H) := by gcongr; linarith
  have d : 4 * (G * (W * H)) ≤ W ^ 2 * (G * (W * H)) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  nlinarith
theorem real_inequality_cLDS {R n : ℕ} (r : 2 ≤ R) (h : n ≤ R + 1) : (1 + 1 / (R : ℝ)) ^ n * (n + 1) ≤ 16 * R := by
  have r' : (2 : ℝ) ≤ R := by exact_mod_cast r
  have h' : (n : ℝ) ≤ R + 1 := by exact_mod_cast h
  have a : (1 + 1 / (R : ℝ)) ^ n ≤ Real.exp 1 ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) n).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ (by linarith)]
    push_cast; linarith
  have b : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (mul_le_mul (a.trans b) (show (n : ℝ) + 1 ≤ 2 * R by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
theorem valuation_subadditivity_algebraic_independence_heights_3 (inverse_determinant_scalar : mu_valuation_properties) {E D θ} (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) (c ψ) (a b a' b' : Fin N → dual_algebraic_closure_Q) :
    μ.weight_of_pair c ψ a b' ≤ μ.weight_of_pair c ψ a b + μ.weight_of_pair c ψ a' b + μ.weight_of_pair c ψ a' b' := by
  obtain ⟨d1, d2, -⟩ := inverse_determinant_scalar E p₀ D θ μ
  exact (d2 _ _ _).trans (add_le_add ((d2 _ _ _).trans (add_le_add le_rfl (d1 _ _).le)) le_rfl)
def good_pair_condition_algebraic_independence_heights_3 {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (P : clifford_algebra_relations N) (k : ℕ) (ξ η : Fin N → Ω) : Prop :=
  period_lift_condition ξ ∧ period_lift_condition η ∧ is_pull_family (divisibility_at_point P k) (Sum.elim ξ η)
def periodicity_data_structure {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (P : clifford_algebra_relations N) (k : ℕ) (η η' : Fin N → Ω) : Prop := ∃ ξ, good_pair_condition_algebraic_independence_heights_3 P k ξ η ∧ good_pair_condition_algebraic_independence_heights_3 P k ξ η'
theorem fold_list (int : polynomial_transfer_property) (hq : cubic_height_bound) (inverse_determinant_scalar : mu_valuation_properties) (precompose_injective : log_determinant_comparison_inequality) (bounded_cover_monotone : pairwise_projection_bound) (N n₀ ρ σ : ℕ) (product_triple_le : 1 ≤ ρ) : ∃ L k₁ k₂ : ℕ, n₀ ≤ L ∧
    ∀ W c₀ p₀ (w : parameter_conditions N L W c₀ p₀) (J : Type) [Fintype J] (vec_to_int : J → w.μ.X → dual_algebraic_closure_Q) (ψ : J → _) (P₀ : clifford_algebra_relations N) (T k : ℕ)
    (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω], N ≤ W → construction_data_foundations w.f L W w.U → construction_data_foundations w.f' L W w.U → c₀ ≤ σ → T ≤ W ^ ρ →
    bounded_height_property_algebraic_independence_heights_3 (divisibility_at_point P₀ T) N → Fintype.card J ≤ W ^ σ → (∀ j, ∃ B, test_data w.E (W ^ σ) (ψ j) B ∧ B ≠ 0) →
    (∀ a b, w.Dg a b → ∀ j, w.μ.weight_of_pair (vec_to_int j) (ψ j) a b ≤ 0) → (∀ a b, (∃ b₀, w.Dg a b₀) → density_condition_good_points_density w.f' 0 n₀ b →
      vector_height (orbit_action w.f' 0 b n₀) ≤ w.U + w.U → (∀ j, w.μ.weight_of_pair (vec_to_int j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ)) → P₀ a b) →
    (∀ q : poly_q N, q ≠ 0 → q.totalDegree ≤ W ^ k₂ → ∃ a, (∃ b, w.Dg a b) ∧ eval a q ≠ 0) →
    (∀ ξ η : Fin N → Ω, good_pair_condition_algebraic_independence_heights_3 w.Dg k ξ η → approximation_existence_algebraic_independence_heights_3 ξ η (W ^ k₁) w.Dg) → ∀ n ≤ W ^ ρ, ∀ ξ h_complexity_nn η : Fin N → Ω, good_pair_condition_algebraic_independence_heights_3 w.Dg k ξ h_complexity_nn →
      transitive_closure_n_steps (periodicity_data_structure w.Dg k) n h_complexity_nn η → period_lift_condition η ∧ is_pull_family (divisibility_at_point P₀ T) (Sum.elim ξ η) ∧ poly_degree_bound_structure ξ η (W ^ k₁) fun a b => (∃ b₀, w.Dg a b₀) →
        vector_height b ≤ w.U + w.U ∧ ∀ j, w.μ.weight_of_pair (vec_to_int j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ) := by
  obtain ⟨c₃, precompose_injective⟩ := main_diophantine_approximation_algebraic_independence_heights_3 precompose_injective N
  obtain ⟨h_witness_38, bounded_cover_monotone⟩ := iterative_composition_bound bounded_cover_monotone N
  obtain ⟨c₆, path⟩ := main_composition_existence_algebraic_independence_heights_3 int N
  obtain ⟨n', en⟩ : ∃ a, a = (σ + ρ + 2) * c₃ + n₀ := ⟨_, rfl⟩
  obtain ⟨c', aeval_tower_composition_algebra_tower_analytic_eval⟩ : ∃ a, a = ρ + 4 + (ρ * h_witness_38 + 3) * 3 := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ a, a = n' + (c' + 1) := ⟨_, rfl⟩
  obtain ⟨k₁, eval2_hom_from_base⟩ : ∃ a, a = 2 * L * h_witness_38 + 3 * L + 2 * n' * c₃ + σ + 3 := ⟨_, rfl⟩
  refine ⟨L, k₁, (k₁ + 3) * c₆, by omega, fun W c₀ p₀ w J _ vec_to_int ψ P₀ T k Ω _ _ _ hN s s' hσ hT ratio_le_sum_cross cd transpose_J_fromRows_identity integrality_of_jacobian_radical_rat bas gen r1 => ?_⟩
  haveI := w.fin
  have h := s.two
  have subfield_containment_prop := s.one
  have period_matrix_col1 : (2 : ℝ) ≤ W := by exact_mod_cast h
  have multi_convolution_from_vector : ∀ {t}, ρ ≤ t → filtered_ring_structure_witt_verschiebung_filtration (divisibility_at_point P₀ T) (W ^ t) := fun l _ p => p.1.trans (hT.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h l))
  have hx : ∀ (a : Fin N → dual_algebraic_closure_Q) (H : ℝ), w.U ≤ H → (∀ l, pair_height (a l) ≤ H) → vector_height a ≤ W * H := fun a H u l =>
    ((hq.2.1 N a).2.2 H l).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (by linarith))
  have eval_composed_with_w_nonzero : ∀ {f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N}, construction_data_foundations f L W w.U → ∀ a, density_condition_good_points_density f 0 L a → vector_height (orbit_action f 0 a L) ≤ W * (W ^ c' * w.U) →
      vector_height (orbit_action f 0 a n') ≤ w.U + w.U := fun s a o e => s.eval_composed_with_w_nonzero (c' + 1) (by omega) (o.le eL.ge) (by
        rw [← eL, pow_succ', mul_assoc]; linarith)
  have l' : 0 + n' ≤ L := by omega
  have sum_is_type_fn : ∀ {f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N}, construction_data_foundations f L W w.U → ∀ a, density_condition_good_points_density f 0 L a → vector_height (orbit_action f 0 a L) ≤ W * (W ^ c' * w.U) →
      cost_structure (iterate_system f 0 n') (w.U + w.U) a := fun s a o e => s.sum_is_type_fn l' (o.le (by omega)) (eval_composed_with_w_nonzero s a o e)
  have dl : ∀ a, (∃ b, w.Dg a b) → density_condition_good_points_density w.f 0 L a ∧ vector_height (orbit_action w.f 0 a L) ≤ w.U := fun a ⟨b, d⟩ =>
    ⟨(w.dg a b d).1, ((w.dg a b d).2.2 L le_rfl).1⟩
  obtain ⟨x, ex⟩ : ∃ x : ℝ, x = 1 + 1 / (W ^ ρ : ℕ) := ⟨_, rfl⟩
  obtain ⟨δ, h_delta_eq⟩ : ∃ x : ℝ, x = 1 / (W ^ (σ + ρ + 2) : ℕ) := ⟨_, rfl⟩
  obtain ⟨G, gb_result⟩ : ∃ x : ℝ, x = W ^ (ρ * h_witness_38) := ⟨_, rfl⟩
  have ideal_dimension_formula : 1 ≤ G := gb_result ▸ one_le_pow₀ (by linarith)
  have galois_root_adjoin : (2 : ℝ) ≤ (W ^ ρ : ℕ) := by exact_mod_cast two_le_power h product_triple_le
  have x1 : 1 ≤ x := ex ▸ le_add_of_nonneg_right (by positivity)
  have C0prime_lower_bound : x ≤ 2 := by have := (div_le_one (by linarith)).2 (one_le_two.trans galois_root_adjoin); linarith
  have δ0 : 0 ≤ δ := by rw [h_delta_eq]; positivity
  have intermediate_field_witness : ∀ n ≤ W ^ ρ, 3 * n * δ + δ ≤ 1 / (W ^ σ : ℕ) := fun n hn => by
    have : 3 * n + 1 ≤ W ^ (ρ + 2) := by have := two_le_power h product_triple_le; rw [pow_add]; nlinarith [Nat.mul_le_mul h h]
    rw [← add_one_mul, h_delta_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast submodule_power_mul h this le_rfl (by omega)
  have n1 := fun H u => real_inequality_cds (H := H) (u := u) period_matrix_col1 ideal_dimension_formula subfield_containment_prop (x := x)
  have product_manifold_block_decomposition : 1 ≤ G * W ^ 3 := one_le_mul_of_one_le_of_one_le ideal_dimension_formula (one_le_pow₀ (by linarith))
  have real_combined_power_bound : ∀ n ≤ W ^ ρ + 1, x ^ n * (n + 1) * (G * W ^ 3 * (G * W ^ 3 * (G * W ^ 3 * w.U))) ≤ W ^ c' * w.U := fun n hn => by
    have : (2 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) period_matrix_col1 4
    refine (mul_le_mul_of_nonneg_right ((ex ▸ real_inequality_cLDS (two_le_power h product_triple_le) hn).trans (mul_le_mul_of_nonneg_right
      (show (16 : ℝ) ≤ W ^ 4 by linarith) (by positivity))) (by positivity)).trans_eq ?_
    rw [aeval_tower_composition_algebra_tower_analytic_eval, gb_result]; push_cast; ring
  generalize G * W ^ 3 = Q at n1 product_manifold_block_decomposition real_combined_power_bound
  have u1 : w.U ≤ Q * w.U := le_mul_of_one_le_left (by linarith) product_manifold_block_decomposition
  have primrec_snd_unpair : Q * w.U ≤ Q * (Q * w.U) := le_mul_of_one_le_left (by linarith) product_manifold_block_decomposition
  have witt_vector_generator_root_height_bounds_3_2 : Q * (Q * w.U) ≤ Q * (Q * (Q * w.U)) := le_mul_of_one_le_left (by linarith) product_manifold_block_decomposition
  have u4 : w.U ≤ W * w.U := le_mul_of_one_le_left (by linarith) (by linarith)
  have exp_to_GL : 0 ≤ x * w.U := by positivity
  have degree_triple := n1 _ _ (u1.trans primrec_snd_unpair) (by linarith) C0prime_lower_bound le_rfl
  obtain ⟨H, H0, H1, H2⟩ : ∃ H : ℕ → ℝ, (∀ n, Q * (Q * (Q * w.U)) ≤ H n) ∧ (∀ n ≤ W ^ ρ + 1, H n ≤ W ^ c' * w.U) ∧
      ∀ n, x * H n + Q * (Q * (Q * w.U)) ≤ H (n + 1) := ⟨_, fun n => le_mul_of_one_le_left (by linarith)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (by simp)), real_combined_power_bound, fun n => by
      have := le_mul_of_one_le_left (show 0 ≤ Q * (Q * (Q * w.U)) by linarith) (one_le_pow₀ x1 (n := n + 1))
      push_cast; rw [pow_succ] at this ⊢; linarith⟩
  have h_snd_bound := (H0 0).trans (H1 0 (by omega))
  clear real_combined_power_bound
  generalize (W : ℝ) ^ c' * w.U = M at eval_composed_with_w_nonzero sum_is_type_fn H1 h_snd_bound
  have h_inv_pow6_lower : W * (Q * (Q * w.U)) ≤ W * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_u_pow_7_le_one : W * w.U ≤ W * (Q * (Q * w.U)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have ideal_generation_bounds : ∀ n u, u ≤ W * (Q * (Q * w.U)) → x * H n + G * (w.U + u) ≤ H (n + 1) := fun n u hu => by
    linarith [H2 n, mul_le_mul_of_nonneg_left (add_le_add (le_refl w.U) hu) (zero_le_one.trans ideal_dimension_formula)]
  let valuation_ring_structure : ℝ → ℝ → clifford_algebra_relations N := fun t β a b => (∃ b₀, w.Dg a b₀) ∧ density_condition_good_points_density w.f' 0 L b ∧ (∀ l, pair_height (orbit_action w.f' 0 b L l) ≤ t) ∧
    ∀ j, w.μ.weight_of_pair (vec_to_int j) (ψ j) a b ≤ β
  have d := s.product_degree_bounds_product_degree_height_induction l'
  have d' := power_le_exp_ge_two h d.2 (b := c₃) le_rfl
  have exs : ∀ (ξ η : Fin N → Ω) (t β : ℝ), w.U ≤ t → t ≤ M → β ≤ 1 / (W ^ σ : ℕ) → period_lift_condition ξ → period_lift_condition η → approximation_existence_algebraic_independence_heights_3 ξ η (W ^ k₁) (valuation_ring_structure t β) →
      is_pull_family (divisibility_at_point P₀ T) (Sum.elim ξ η) ∧ poly_degree_bound_structure ξ η (W ^ k₁) fun a b => density_condition_good_points_density w.f' 0 L b ∧
        (∀ l, pair_height (orbit_action w.f' 0 b L l) ≤ x * t + G * (w.U + vector_height (orbit_action w.f 0 a L))) ∧ (vector_height (orbit_action w.f 0 a L) ≤ W * M →
          (∀ l, pair_height (orbit_action w.f' 0 b L l) ≤ M) → ∀ j, w.μ.weight_of_pair (vec_to_int j) (ψ j) a b ≤ β + δ) := fun ξ η t β t1 t2 box_power i i' g => by
    have pointwise_subset_of_family_eq : ∀ a b, valuation_ring_structure t β a b → vector_height (orbit_action w.f' 0 b L) ≤ W * M := fun a b p => hx _ M (t1.trans t2) fun l => (p.2.2.1 l).trans t2
    have o := (g.mono (fun a b p => bas a b p.1 (p.2.1.le (by omega)) (s'.height_bound_at_all_prefixes (by linarith) l' (p.2.1.le (by omega))
      (eval_composed_with_w_nonzero s' b p.2.1 (pointwise_subset_of_family_eq a b p)) (by omega)) fun j => (p.2.2.2 j).trans box_power) (hT.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)))).on
    refine ⟨o, ((bounded_cover_monotone _ _ _ L W L ρ w.U t Ω ξ η s s' (w.denominator_equality (by omega)) le_rfl product_triple_le (by omega) (by linarith) (multi_convolution_from_vector le_rfl)
      (ratio_le_sum_cross.top_from_openness i o) i (ratio_le_sum_cross.eq i i' o ▸ subset_alg_indep_closure _) (g.mono (fun a b p => ⟨(dl a p.1).1, p.2.1, (dl a p.1).2, p.2.2.1⟩)
        (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)))).holds_for_and (precompose_injective _ _ _ _ w.μ _ _ Ω ξ η (W ^ (σ + ρ + 2)) _ β J vec_to_int ψ (two_le_power h (by omega))
      ((power_le_exp_ge_two h le_rfl (by omega)).trans d.1) (w.denominator_equality l') (w.finrank_conditions.1.trans (Nat.le_self_pow (by omega) W)) (by linarith)
      (w.threshold_bound_indexing_construction h (by omega)) i (fun j => (transpose_J_fromRows_identity j).imp fun B ⟨⟨A, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩, n⟩ => ⟨⟨A, a1, a2,
        a3.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)), a_le_t_minus_invR_times_J_with_Q.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)), iterated_double_bound_ackermann_five⟩, mt (algebraicIndependent_iff.1 i' B) n⟩)
      (g.mono (fun a b p => ⟨sum_is_type_fn s a (dl a p.1).1 (by linarith [(dl a p.1).2]), sum_is_type_fn s' b p.2.1 (pointwise_subset_of_family_eq a b p), p.2.2.2⟩)
        (d'.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)))))).mono (fun a b ⟨p, q⟩ => ⟨p.2.1, by rw [ex, gb_result]; exact p.2.2, fun y z =>
          h_delta_eq ▸ q (sum_is_type_fn s a p.1 y) (sum_is_type_fn s' b p.2.1 (hx _ M (t1.trans t2) z))⟩) (sum_le_exp_ge_two h le_rfl (submodule_power_mul h cd d' le_rfl) (by omega))⟩
  have g_at_base : ∀ (ξ η : Fin N → Ω) t β, w.U ≤ t → 0 ≤ β → good_pair_condition_algebraic_independence_heights_3 w.Dg k ξ η → approximation_existence_algebraic_independence_heights_3 ξ η (W ^ k₁) (valuation_ring_structure t β) := fun ξ η t β a b r =>
    (r1 ξ η r).mono (fun x y p => ⟨⟨y, p⟩, (w.dg _ _ p).2.1, fun l => ((hq.2.1 N _).2.1 l).trans
      (((w.dg _ _ p).2.2 L le_rfl).2.1.trans a), fun j => (integrality_of_jacobian_radical_rat _ _ p j).trans b⟩) le_rfl
  have e0 := fun (ξ η : Fin N → Ω) (r : good_pair_condition_algebraic_independence_heights_3 w.Dg k ξ η) => exs ξ η w.U 0 le_rfl (by linarith) (by positivity) r.1 r.2.1
    (g_at_base ξ η _ _ le_rfl le_rfl r)
  have main : ∀ n ≤ W ^ ρ, ∀ ξ h_complexity_nn η : Fin N → Ω, good_pair_condition_algebraic_independence_heights_3 w.Dg k ξ h_complexity_nn → transitive_closure_n_steps (periodicity_data_structure w.Dg k) n h_complexity_nn η →
      period_lift_condition η ∧ approximation_existence_algebraic_independence_heights_3 ξ η (W ^ k₁) (valuation_ring_structure (H n) (3 * n * δ)) := fun n => by
    have base : ∀ n (ξ η : Fin N → Ω), good_pair_condition_algebraic_independence_heights_3 w.Dg k ξ η → period_lift_condition η ∧ approximation_existence_algebraic_independence_heights_3 ξ η (W ^ k₁) (valuation_ring_structure (H n) (3 * n * δ)) := fun n ξ η r =>
      ⟨r.2.1, g_at_base ξ η _ _ (by linarith [H0 n]) (by positivity) r⟩
    induction n with
    | zero => rintro - ξ η _ r rfl; exact base 0 ξ η r
    | succ n ih =>
      rintro hn ξ h_complexity_nn η r (rfl | ⟨η₁, ⟨index_map_x, r', r''⟩, p⟩)
      · exact base _ ξ h_complexity_nn r
      obtain ⟨i, g⟩ := ih (by omega) index_map_x η₁ η r'' p
      obtain ⟨one_le_I1, s1⟩ := e0 ξ h_complexity_nn r
      obtain ⟨one_le_two_pow_nat, s2⟩ := e0 index_map_x h_complexity_nn r'
      obtain ⟨one_le_Co_choice_cardinality_bounds_2, main_theorem_chain_2_main_implication_chains⟩ := exs index_map_x η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [intermediate_field_witness n (by omega)]) r'.1 i g
      have main_theorem_chain_3_main_implication_chains := (bounded_cover_monotone _ _ _ L W L ρ w.U w.U Ω h_complexity_nn index_map_x s' s (w.denominator_equality (by omega)).symm le_rfl product_triple_le (by omega) (by linarith)
        (by rintro _ ⟨q, hq, rfl⟩; exact (totalDegree_rename_le _ _).trans (multi_convolution_from_vector le_rfl q hq)) (ratio_le_sum_cross.top_from_openness r'.1 one_le_two_pow_nat).swap r.2.1
        (ratio_le_sum_cross.eq r'.1 r.2.1 one_le_two_pow_nat ▸ subset_alg_indep_closure _) ((r1 _ _ r').swap.mono (fun b a p => ⟨(w.dg _ _ p).2.1, (w.dg _ _ p).1,
          ((w.dg _ _ p).2.2 L le_rfl).2.1, fun l => ((hq.2.1 N _).2.1 l).trans (dl a ⟨b, p⟩).2⟩) (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)))).swap
      rw [← ex, ← gb_result] at main_theorem_chain_3_main_implication_chains
      have ceil_t_pow : W ^ k₁ ≤ W ^ (k₁ + 1) := pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)
      refine ⟨i, (path (W ^ (k₁ + 3)) (W ^ (k₁ + 1)) _ _ Ω ξ h_complexity_nn index_map_x η _ _ _ _ (two_le_power h (by omega)) (multi_convolution_from_vector (by omega))
        ((add_assoc _ _ _).trans_le (sum_le_exp_ge_two h (sum_le_exp_ge_two h le_rfl le_rfl (c := k₁ + 2) (by omega))
          (sum_le_exp_ge_two h le_rfl le_rfl (c := k₁ + 2) (by omega)) (by omega))) ratio_le_sum_cross r.1 r.2.1 r'.1 i one_le_I1 one_le_two_pow_nat one_le_Co_choice_cardinality_bounds_2
        (s1.mono (fun _ _ p => p) ceil_t_pow) ((s2.holds_for_and main_theorem_chain_3_main_implication_chains).mono (fun _ _ p => p) (sum_le_exp_ge_two h le_rfl le_rfl (by omega)))
        (main_theorem_chain_2_main_implication_chains.mono (fun _ _ p => p) ceil_t_pow) fun q a b => gen q a (b.trans_eq (pow_mul _ _ _).symm)).mono
        (fun a b' ⟨D, b, a', p1, ⟨p2, primrec2_pair_fst⟩, main_composite_result_height_bounds⟩ => ?_) le_rfl⟩
      have residual_vector := (dl a D).2
      have parameter_y_at_least_one := fun l => (p1.2.1 l).trans (n1 _ _ le_rfl (by linarith) C0prime_lower_bound (residual_vector.trans u4))
      have y2 := hx _ _ (u1.trans primrec_snd_unpair) fun l => (primrec2_pair_fst.2.2 l).trans (n1 _ _ u1 (by linarith) C0prime_lower_bound (hx _ _ u1 parameter_y_at_least_one))
      have h_zero_set_cover := fun l => (main_composite_result_height_bounds.2.1 l).trans (ideal_generation_bounds n _ y2)
      have def_delta_weighted_term := fun l => (parameter_y_at_least_one l).trans (show _ ≤ M by linarith)
      refine ⟨D, main_composite_result_height_bounds.1, h_zero_set_cover, fun j => (valuation_subadditivity_algebraic_independence_heights_3 inverse_determinant_scalar _ _ _ a b a' b').trans ?_⟩
      have := p1.2.2 (by linarith) def_delta_weighted_term j
      have := p2.2.2 (by linarith) def_delta_weighted_term j
      have := main_composite_result_height_bounds.2.2 (by linarith) (fun l => (h_zero_set_cover l).trans (H1 _ (by omega))) j
      push_cast; linarith
  intro n hn ξ h_complexity_nn η r p
  obtain ⟨i, g⟩ := main n hn ξ h_complexity_nn η r p
  obtain ⟨o, t⟩ := exs ξ η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [intermediate_field_witness n hn]) r.1 i g
  refine ⟨i, o, t.mono (fun a b p D => ?_) le_rfl⟩
  have residual_vector := (dl a D).2
  have h_zero_set_cover := fun l => (p.2.1 l).trans ((ideal_generation_bounds n _ (by linarith)).trans (H1 _ (by omega)))
  exact ⟨(sum_is_type_fn s' b p.1 (hx _ M (by linarith) h_zero_set_cover)).2.1, fun j => (p.2.2 (by linarith) h_zero_set_cover j).trans (intermediate_field_witness n hn)⟩

end height_chain_conjectures.K
