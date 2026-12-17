module
public import Proofs.threshold_lattice_eval
public import Proofs.bounded_degree_homogeneous_poly
public import Proofs.derivation_lift_existence

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open MvPolynomial graded_ideal_witt_constructions
open scoped NNReal

def ring_hom_agreement_on_vanishing_elements (m r₀ B l s κ : ℕ) (nonneg_real_field transition_from_sum_type : ℝ≥0) (t : ℝ) : natural_params_struct where
  n := m + 1
  r₀ := r₀
  B := B
  θ := t / (20 * (m + 1))
  g e := t * ((e - 1) * l - (s + 2) * e)
  nonneg_real_field := nonneg_real_field
  transition_from_sum_type := transition_from_sum_type
  γ₁ := t * ((nonneg_real_field + transition_from_sum_type) * (l + s) + 1)
  g₂ := t * (2 * κ + 4 - 1 / 2)
  γ₂ := t * (3 / 5 * (3 * κ + 5))
  real_to_complex := (t / (20 * (m + 1)) / 2) ^ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (special_index_seq (m + 1)))

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {N : ℝ}

theorem eval_le_implies_normalized_rank_zero {x y : boolean_formula (move_type (triplet_structure (ZMod (p ^ (m + 1)))))}
    (h : x.eval (zmod_to_submodule p (probabilistic_independence_bounds.positive_valuation_set p) (m + 1) N) ≤ y.eval (zmod_to_submodule p (probabilistic_independence_bounds.positive_valuation_set p) (m + 1) N)) : normalized_relative_rank p (m + 1) N x y = 0 := by
  rw [normalized_relative_rank, index_zero_of_le h, zero_div]

theorem span_t_le_R_one {K : Type} [Field K] [CharP K p] {d B : ℕ} {Ξ : (Fin d → ℤ) → triplet_structure ℤ} {T : Finset (Fin 7)} {θ θ' : ℝ}
    {y : triplet_structure (ZMod (p ^ (m + 1)))} {z : Fin d → ℤ} (hy : ∀ l, y l = (Ξ z l : ZMod (p ^ (m + 1))))
    (h : ∀ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (special_index_seq (m + 1)) K 1 N, (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (Ξ ω)) (coefficients_small_mod_p T) (θ * N)) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (Ξ z)) (coefficients_small_mod_p T) (θ' * N)) :
    (boolean_formula.atom (move_type.t y T θ')).eval (zmod_to_submodule p K (m + 1) N) ≤
      (up _ (boolean_formula.supList (.atom (.t (Ξ 0) T θ)) ((scaled_product_sum d B).map fun ω => .atom (.t (Ξ ω) T θ)))).eval
        (zmod_to_submodule p K (m + 1) N) := by
  rw [lift_eval_compat, annihilator_antitone]
  intro Q hQ
  have hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (Ξ ω)) (coefficients_small_mod_p T) (θ * N) ⊓ forall_D_t_T_o_m_x_R p _ K N := by
    intro ω hb
    have := (mem_discriminant_set_insert_iff.1 hQ).2 _ (List.mem_map.2 ⟨ω, mem_box_of_bounds hb, rfl⟩)
    rwa [boolean_formula.eval_atom, submodule_map_from_constructors, annihilator_of_image_eq_meet] at this
  have hO := (hω 0 fun _ => ⟨le_rfl, Int.natCast_nonneg B⟩).2
  rw [boolean_formula.eval_atom, zmod_to_submodule, annihilator_of_image_eq_meet, zmod_lift_invariance_graded_ideal_witt_constructions fun l _ => hy l]
  exact ⟨h Q (monotone_in_degree_graded_ideal_witt_constructions hO) fun ω hb => (hω ω hb).1, hO⟩

theorem unit_mod_p_pow_implies_not_divisible {z : ℤ} (h : IsUnit (z : ZMod (p ^ (m + 1)))) : ¬ (p : ℤ) ∣ z := by
  intro hz
  have h1 := h.map (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p))
  rw [map_intCast, (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 hz] at h1
  exact not_isUnit_zero h1

theorem exists_partition_with_bounds {l κ δ T₁ : ℕ} {T : ℝ} (analytic_approx_3 : 1 ≤ T₁) (hδ : δ ≤ κ) (hT : T₁ * (l + 1) + 20 ≤ T) :
    20 ≤ T ∧ ∃ k G G' : ℕ, (k : ℝ) * T₁ ≤ T ∧ (T - k * T₁) * l ≤ T ∧ δ * k ≤ G' ∧ δ * k + G ≤ 2 * G' ∧
      (2 * κ + 4) * T ≤ G ∧ 2 * (G' : ℝ) ≤ (3 * κ + 4) * T + 3 := by
  have h1 : (1 : ℝ) ≤ T₁ := by exact_mod_cast analytic_approx_3
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have height_discriminant : (δ : ℝ) ≤ κ := by exact_mod_cast hδ
  have h_t_le_sq : 20 ≤ T := by nlinarith
  have hq : 0 ≤ T / T₁ := div_nonneg (by linarith) (by linarith)
  set k := ⌊T / T₁⌋₊
  set G := ⌈(2 * κ + 4) * T⌉₊
  have from_membership : (k : ℝ) * T₁ ≤ T := (le_div_iff₀ (by linarith)).1 (Nat.floor_le hq)
  have transfer_prop_a : T < (k + 1) * T₁ := (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_length_bound_4 : (k : ℝ) ≤ T := by nlinarith
  have wronskian_valuation_bounds : (2 * κ + 4) * T ≤ G := Nat.le_ceil _
  have term_vzvylp : (G : ℝ) < (2 * κ + 4) * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdk : (δ : ℝ) * k ≤ κ * T := mul_le_mul height_discriminant h_length_bound_4 transition_matrix_existence (Nat.cast_nonneg κ)
  have h_delta_k_le_g : δ * k ≤ G := by
    have : ((δ * k : ℕ) : ℝ) ≤ G := by push_cast; nlinarith
    exact_mod_cast this
  refine ⟨h_t_le_sq, k, G, (δ * k + G + 1) / 2, from_membership, ?_, by omega, by omega, wronskian_valuation_bounds, ?_⟩
  · have : (T - k * T₁) * l ≤ T₁ * l := mul_le_mul_of_nonneg_right (by linarith) hl
    nlinarith
  · have h2 : 2 * ((δ * k + G + 1) / 2) ≤ δ * k + G + 1 := Nat.mul_div_le _ _
    have h3 : ((2 * ((δ * k + G + 1) / 2) : ℕ) : ℝ) ≤ ((δ * k + G + 1 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    nlinarith

theorem multivariate_polynomial_height_bound {r₀ B₀ l s κ : ℕ} {nonneg_real_field transition_from_sum_type : ℝ≥0} {t : ℝ} (ha : nonneg_real_field ≤ 3 / 5) (hb : transition_from_sum_type ≤ 3 / 5) (ht : 0 < t)
    (hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = 1)
    (hN : (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20 ≤ t * N) (hN' : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (special_index_seq (m + 1))) : ℝ) ≤ N)
    {h : MvPolynomial (Fin 2) (probabilistic_independence_bounds.positive_valuation_set p)} {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (hc : conjugate_tau p _ _ h ∈ span_product_submodule p (probabilistic_independence_bounds.positive_valuation_set p) m (r₀ ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ)
    (x y : ZMod (p ^ (m + 1))) (hy : IsUnit y) (hxy : IsUnit (x + y)) :
    (ring_hom_agreement_on_vanishing_elements m r₀ B₀ l (s + 1) κ nonneg_real_field transition_from_sum_type t).real_to_complex ≤ normalized_relative_rank p (m + 1) N
      (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ (ring_hom_agreement_on_vanishing_elements m r₀ B₀ l (s + 1) κ nonneg_real_field transition_from_sum_type t).θ))
      (up _ (ring_hom_agreement_on_vanishing_elements m r₀ B₀ l (s + 1) κ nonneg_real_field transition_from_sum_type t).k₂) := by
  set c := ring_hom_agreement_on_vanishing_elements m r₀ B₀ l (s + 1) κ nonneg_real_field transition_from_sum_type t
  obtain ⟨hu, k, G, G', from_membership, transfer_prop_a, moller_column_decomposition, modular_difference_expression_derivative, hG, hG'⟩ :=
    exists_partition_with_bounds (T₁ := 8 * (m + 1) ^ 2) (Nat.one_le_iff_ne_zero.2 (by positivity)) hδ hN
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have valuation_bound_submodule_2 : 0 < N := by nlinarith
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have hw : 0 < c.θ * N := mul_pos hθ valuation_bound_submodule_2
  have theta_s_le_theta : 20 * ((m + 1) * (c.θ * N)) = t * N := by
    show 20 * ((m + 1) * (t / (20 * (m + 1)) * N)) = t * N
    field_simp
  have hw1 : c.θ * N ≤ (m + 1) * (c.θ * N) := by nlinarith
  have hKN : t * N * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s + 1 : ℕ)) + 3 * κ + 6) = N := by
    rw [mul_comm t N, mul_assoc, hK, mul_one]
  have h_pair_elim : conjugate_tau p _ _ (h ^ k) ∈ span_product_submodule p (probabilistic_independence_bounds.positive_valuation_set p) m (r₀ ^ 2) l (t * N) (s + 1) (δ * k : ℕ) := by
    have := power_in_filtration hc k
    rw [← map_pow] at this
    refine filtration_monotone_graded_ideal_witt_constructions (weighted_poly_set_monotone_in_degree hl (Nat.cast_nonneg s) (by positivity) from_membership transfer_prop_a) (le_of_eq (by push_cast; ring)) this
  have key : ∀ Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p (special_index_seq (m + 1)) (probabilistic_independence_bounds.positive_valuation_set p) 1 (c.θ * N),
      combined_map_def p _ m G' * Q ∈ coannihilator_map_to_series p _ _ N (c.k₂.eval (submodule_map_from_constructors p (probabilistic_independence_bounds.positive_valuation_set p) m N)) := fun Q hQ =>
    product_in_eval_k2 c (pow_ne_zero k h0) (hh.pow k) moller_column_decomposition modular_difference_expression_derivative h_pair_elim hw.le ha hb (by positivity)
      (fun e he _ => by
        have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
        have h2 : (m + 1) * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := le_mul_of_one_le_left (by positivity) coroot_commutes_with_other_e
        have h3 : e * (c.θ * N) ≤ e * ((m + 1) * (c.θ * N)) := mul_le_mul_of_nonneg_left hw1 (by positivity)
        show (t * ((e - 1) * l - ((s + 1 : ℕ) + 2) * e) + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤ _
        push_cast
        nlinarith)
      (by
        show (nonneg_real_field + transition_from_sum_type : ℝ) * (t * N * (l + (s + 1))) + 4 * (c.θ * N) < t * ((nonneg_real_field + transition_from_sum_type) * (l + (s + 1 : ℕ)) + 1) * N
        push_cast
        nlinarith)
      (by
        simp only [show c.r₀ = r₀ from rfl]
        push_cast at hKN ⊢
        nlinarith)
      (by
        show (t * (2 * κ + 4 - 1 / 2) + 2 * c.θ) * N + 3 * (c.θ * N) < G
        nlinarith)
      (by
        show 3 / 5 * (2 * (G' : ℝ)) + c.θ * N ≤ t * (3 / 5 * (3 * κ + 5)) * N
        nlinarith) hQ
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hF : ev _ _ (zmod_to_lattice_vector p (probabilistic_independence_bounds.positive_valuation_set p) ![x, y, x, y, 0, 0, 0]) (combined_map_def p _ m G') ≠ 0 :=
    auxiliary_poly_nonvanishing G' (unit_mod_p_pow_implies_not_divisible (m := m) (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_zero] using hy)) (unit_mod_p_pow_implies_not_divisible (m := m) (by simpa only [Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hxy))
  have hpos : (0 : ℝ) < Module.finrank (probabilistic_independence_bounds.positive_valuation_set p) (filtration_dual p (special_index_seq (m + 1)) (probabilistic_independence_bounds.positive_valuation_set p) N) := by
    have hfin : {a : spanning_communicator_condition (special_index_seq (m + 1)) | degree_2 p 1 a < N}.Finite :=
      (sublevel_set_finite_graded_ideal_witt_constructions_4 (p := p) (dep := special_index_seq (m + 1)) N).subset fun a (h : degree_2 p 1 a < N) => le_of_lt h
    have h0 : (0 : spanning_communicator_condition (special_index_seq (m + 1))) ∈ {a : spanning_communicator_condition (special_index_seq (m + 1)) | degree_2 p 1 a < N} := by
      show Finsupp.weight _ 0 < N
      rw [map_zero]
      exact valuation_bound_submodule_2
    rw [Subspace.dual_finrank_eq, finrank_bounded_eq_ncard]
    exact Nat.cast_pos.2 ((Set.ncard_pos hfin).2 ⟨0, h0⟩)
  have hr := finrank_bound_by_dimension hF key
  rw [normalized_relative_rank, lift_eval_compat, boolean_formula.eval_atom, le_div_iff₀ hpos]
  exact (rank_lower_bound_with_factor hθ valuation_bound_submodule_2 hN').trans hr

theorem integrality_transfer_through_injective_map : main_existence_statement_module_map_teichmuller normalized_relative_rank := by
  obtain ⟨s₀, hs₀⟩ := existence_bounded_degree_homogeneous_polynomial
  refine ⟨2 * s₀ + 3, fun r₀ L nonneg_real_field transition_from_sum_type _ ha _ hb => ?_⟩
  have ha' : (nonneg_real_field : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (transition_from_sum_type : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hs : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg s₀
  obtain ⟨m, κ, h_analytic_at_10⟩ := hs₀ ⌈L⌉₊
  have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set l := ⌈L⌉₊
  have hden : (0 : ℝ) < 2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6 := by positivity
  set t : ℝ := 1 / (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6)
  have ht : 0 < t := one_div_pos.2 hden
  have hK : t * (2 * ((r₀ ^ 2 : ℕ) + 1) * (l + (s₀ + 1 : ℕ)) + 3 * κ + 6) = 1 := one_div_mul_cancel hden.ne'
  set M := ⌈20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t⌉₊
  obtain ⟨B₁, hB₁⟩ := exists_comb_extension 3 (m + 1) M
  obtain ⟨B₂, hB₂⟩ := exists_comb_extension 2 (m + 1) M
  set c := ring_hom_agreement_on_vanishing_elements m r₀ (max B₁ B₂) l (s₀ + 1) κ nonneg_real_field transition_from_sum_type t
  have hθ : 0 < c.θ := by show 0 < t / (20 * (m + 1)); positivity
  have h_eval_zero_6 : ((r₀ ^ 2 + 1 : ℕ) : ℝ) ≤ M * c.θ := by
    push_cast
    have hM : 20 * (m + 1) * ((r₀ ^ 2 : ℕ) + 1) / t ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ ht] at hM
    show _ ≤ (M : ℝ) * (t / (20 * (m + 1)))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    push_cast at hM
    linarith
  set full_theorem_hypotheses_bundle : ℝ := (8 * (m + 1) ^ 2 : ℕ) * (l + 1) + 20
  refine ⟨c, t, l, full_theorem_hypotheses_bundle / t + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (special_index_seq (m + 1))), (max B₁ B₂ + r₀ ^ 2 + κ + 1 : ℕ),
    rfl, rfl, rfl, Nat.succ_pos m, ht, Nat.le_ceil L, hθ, by show 0 < (c.θ / 2) ^ _; positivity, fun e he _ => ?_,
    by show 0 ≤ t * _; positivity, ?_, by show 0 ≤ t * _; positivity, ?_, fun p _ N hp hN _ => ?_⟩
  · have coroot_commutes_with_other_e : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    show t * ((e - 1) * l - (2 * s₀ + 3) * e) ≤ t * ((e - 1) * l - ((s₀ + 1 : ℕ) + 2) * e)
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * ((nonneg_real_field + transition_from_sum_type) * (l + (s₀ + 1 : ℕ)) + 1) ≤ t * ((nonneg_real_field + transition_from_sum_type) * l + (2 * s₀ + 3))
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  · show t * (3 / 5 * (3 * κ + 5)) < t * (2 * κ + 4 - 1 / 2)
    exact mul_lt_mul_of_pos_left (by linarith) ht
  have hp' : max B₁ B₂ + r₀ ^ 2 + κ + 1 ≤ p := by exact_mod_cast hp
  have h_witness_72 : 0 < full_theorem_hypotheses_bundle := by positivity
  have hN' : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (special_index_seq (m + 1))) : ℝ) ≤ N := by
    have := div_pos h_witness_72 ht
    linarith
  have valuation_bound_submodule_2 : 0 < N := by
    have := div_pos h_witness_72 ht
    have := (Nat.cast_nonneg (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule (special_index_seq (m + 1)))) : (0 : ℝ) ≤ _)
    linarith
  have aeval_cone_gen_resultant : full_theorem_hypotheses_bundle ≤ t * N := by
    have : full_theorem_hypotheses_bundle / t ≤ N := by linarith
    rw [div_le_iff₀ ht] at this
    linarith
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have theta_s_le_theta : 0 < c.θ * N := mul_pos hθ valuation_bound_submodule_2
  have complex_sign_to_zmod2 : ∀ {d : ℕ} (z : Fin d → ZMod (p ^ (m + 1))), (fun i => (((z i).val : ℤ) : ZMod (p ^ (m + 1)))) = z :=
    fun z => funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun z z' T T' θ' hT hz _ => eval_le_implies_normalized_rank_zero ?_, fun z z' T T' θ' hT hz _ => eval_le_implies_normalized_rank_zero ?_,
    fun q hq z => eval_le_implies_normalized_rank_zero ?_, fun v z => eval_le_implies_normalized_rank_zero ?_, fun x y hy hxy => ?_⟩
  · exact bound_t_monotone hT hz
  · exact bound_t_shifted hT hz
  · have he : q.2 ≤ r₀ ^ 2 := (Finset.mem_Icc.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2).2
    rw [natural_params_struct.a]
    refine span_t_le_R_one (Ξ := sig q.1 q.2) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => sig q.1 q.2 w l) (complex_sign_to_zmod2 z)).symm.trans (sig_eval_commutes _ _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 3 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₁) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ _
        (int_to_witt_vector p _ fun l => eval ω (sig q.1 q.2 X l)) (coefficients_small_mod_p one_2) (4 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [eval_sig_eq_sig, show 4 * c.θ * N + c.θ * N = 5 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_left B₁ B₂)⟩
    have := hB₁ p (by omega) _ (Fin 7) (special_index_seq (m + 1)) (fun l => sig q.1 q.2 X l) (r₀ ^ 2 + 1) one_2 N (c.θ * N)
      (4 * c.θ * N) Q (bound_graded_ideal_witt_constructions m) (fun l => (sig_total_degree_bound _ _ l).trans (by omega)) theta_s_le_theta
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_eval_zero_6 valuation_bound_submodule_2.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [eval_sig_eq_sig] at this
  · rw [natural_params_struct.d]
    refine span_t_le_R_one (Ξ := element_construction_module_map_teichmuller v) (z := fun i => ((z i).val : ℤ))
      (fun l => (congrArg (fun w => element_construction_module_map_teichmuller v w l) (complex_sign_to_zmod2 z)).symm.trans (eval_commutes_graded_ideal_witt_constructions _ _ l)) fun Q hQ hω => ?_
    have hg : ∀ ω : Fin 2 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B₂) → Q ∈ comap_submodule_graded_ideal_witt_constructions _ _
        (int_to_witt_vector p _ fun l => eval ω (element_construction_module_map_teichmuller v X l)) (coefficients_small_mod_p Finset.univ) (2 * c.θ * N + c.θ * N) := fun ω hb => by
      rw [eval_eq_graded_ideal_witt_constructions, show 2 * c.θ * N + c.θ * N = 3 * c.θ * N by ring]
      exact hω ω fun i => ⟨(hb i).1, (hb i).2.trans (by exact_mod_cast le_max_right B₁ B₂)⟩
    have := hB₂ p (by omega) _ (Fin 7) (special_index_seq (m + 1)) (fun l => element_construction_module_map_teichmuller v X l) 1 Finset.univ N (c.θ * N)
      (2 * c.θ * N) Q (bound_graded_ideal_witt_constructions m) (total_degree_bound_graded_ideal_witt_constructions v) theta_s_le_theta
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((by simp : ((1 : ℕ) : ℝ) ≤ ((r₀ ^ 2 + 1 : ℕ) : ℝ)).trans h_eval_zero_6) valuation_bound_submodule_2.le) hQ hg (fun i => ((z i).val : ℤ))
    rwa [eval_eq_graded_ideal_witt_constructions] at this
  · obtain ⟨h, δ, h0, hh, hδ, hc⟩ := h_analytic_at_10 p (probabilistic_independence_bounds.positive_valuation_set p) (r₀ ^ 2) (by omega) (by omega)
    exact multivariate_polynomial_height_bound ha hb ht hK aeval_cone_gen_resultant hN' h0 hh hδ hc x y hy hxy

end entropy_decomposition_determinant.module_map_teichmuller
