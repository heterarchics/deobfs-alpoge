import Proofs.growth_bound_predicates
import Proofs.equiv_positive_definite

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric fast_growing_bounds_algebraic.H fast_growing_bounds_algebraic.H.G
open fast_growing_bounds_algebraic.K (Sc sc_reaches_class count_in_set)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length sub_module_closure_inductive relation_base_case_iff_equality relation_path_successor_decomposition relation_path_length_one_iff)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open almost_complex_lattice_automorphic.N (is_good_transform)
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R)
variable {s : Sc} {D : data_bundle_almost_complex_lattice_automorphic}
theorem equivalence_on_closed_ball {c : ℕ} (h : h_apply_property_1 D c) : ∀ (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) (a : bounded_by_iterated g), a.integral_at_top → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact equiv_monotone_scale (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.analytic j).comp ha.2.1 ha.2.2) t b)
theorem condition_implies_derivation_property_equivalence {c : ℕ} (u : h_apply_property_1 D c) : identity_on_E D c := fun g R k a ha => by
  have h := equivalence_on_closed_ball u
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, h_witness_60, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => relation_base_case_iff_equality.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := relation_path_successor_decomposition.1 hb
      have r := h1.1
      have reduction_coordinate_height_dichotomy : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ reduction_coordinate_height_dichotomy j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) reduction_coordinate_height_dichotomy, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact equiv_trans_mul (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : relation_path_of_length weight_split_data (L.length * (k + 1) + 1) a (a.map_submodule_by_linear L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact relation_path_length_one_iff.2 (relation_eq_on_ball_implies ha rfl rfl fun t _ => (action_of_identity_is_identity _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (h_witness_60 δ List.mem_cons_self)).trans (relation_preserved_under_map_derivation_property_equivalence (ih fun x hx => h_witness_60 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (relation_path_length_one_iff.2 (relation_eq_on_ball_implies (b := a.map_submodule_by_linear (δ.1 * L.prod.1)) (property_preserved_under_action (property_preserved_under_action ha _) _) rfl rfl fun t ht =>
          (action_is_multiplicative_derivation_property_equivalence _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.pad_prefix (by gcongr) (relation_eq_on_ball_implies (property_preserved_under_action ha _) rfl rfl fun _ _ => rfl)
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure

namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties Filter fast_growing_bounds_algebraic.H.G
open fast_growing_bounds_algebraic.K (Sc sc_reaches_class count_in_set)
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec)
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out p_adic_valuation_bound_spectral_decomposition_core)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real mul_closed_in entrywise_bound_add_group_action_estimates entrywise_bound_neg_group_action_estimates entrywise_bound_transpose_group_action_estimates entrywise_bound_int_cast_iff exists_nat_ceil_dominates_power bounded_matrix_trace_bound posSemidef_implies_symm zero_from_trace_condition trace_product_symm reindex_family_via_equiv_structure_transfer_via_reindexing commuting_element_trace_bound det_divisible_right_mul
  det_divisible_left_mul)
variable {s : Sc} {D : data_bundle_almost_complex_lattice_automorphic}
theorem opaque_result (twist_unit : Z s D) : root_system_parameters s 15 (predicate_via_on_resultant_eval_hom_growth_bounds_and_matrix_sequences_3 D) := by
  have := twist_unit.q_nonneg
  let W := (transpose_relation D.L ℤ).det • (transpose_relation D.L ℤ).adjugate
  have he := ((((bounded_at_stage.projection_2 (s := s) (w := fun (p : sq_matrix D.n ℝ × sq_matrix D.n ℝ) B => shift_le_out B p.1 ∧ shift_le_out B p.2) fun _ _ => And.left).b_matrix_equality_from_gamma
    (.const (C := int_to_real_matrix W) twist_unit.w)).b_matrix_equality_from_gamma (bounded_at_stage.projection_2 fun _ _ => And.right).transpose_2).b_matrix_equality_from_gamma (.const twist_unit.proj_second_component.1)).up 3
  unfold bounded_at_stage fast_growing_bounds_algebraic.H.growth_bound_def at he
  have := sc_reaches_class.tower_10_pow_100 (s := s) (j := 3)
  generalize s.tower_10_pow_100 3 = e at *
  obtain ⟨c, _, hc⟩ := sum_of_coefficients s ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n)))
    (D.n * D.n * ((D.n * D.n).factorial * (D.n + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((transpose_relation D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (M_nonsingular (R := ℝ) D.mem))
  have h_finset_exists : int_to_real_matrix W * transpose_relation D.L ℝ = ((transpose_relation D.L ℤ).det : ℝ) ^ 2 • 1 := (cast_mul_2 W (transpose_relation D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← cast_one_2]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have quarter_min : ∀ a b, ((a * W * bᵀ * transpose_relation D.L ℤ).trace : ℤ) = reindex_family_via_equiv_structure_transfer_via_reindexing (int_to_real_matrix W) (transpose_relation D.L ℝ) (int_to_real_matrix a) (int_to_real_matrix b) := fun a b => by
    rw [← trace_int_cast_commutes]
    change (int_to_real_matrix _).trace = _
    rw [cast_mul_2, cast_mul_2, cast_mul_2]
    rfl
  refine ⟨c, ⟨count_in_set s _ _⟩, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1
  have q_bracket_bound := four_point_cayley_matrix h_finset_exists o.1
  have c0 : Commute (ad D.L ℝ y) (int_to_real_matrix v) := sub_eq_zero.1 ((bilinear_form_vanishes_iff_adjoint_stability p o y).2 o.2.2)
  have c1 : left_mult_conjugation D.L y * int_to_real_matrix v = int_to_real_matrix v * left_mult_conjugation D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (sq_matrix D.n ℝ) := LinearMap.mulRight ℝ (int_to_real_matrix v) - LinearMap.mulLeft ℝ (int_to_real_matrix v)
  have hφ : ∀ z, φ (int_to_real_matrix z) = int_to_real_matrix (z * v - v * z) := fun z => by rw [cast_sub_2, cast_mul_2, cast_mul_2]; rfl
  let good_rank_condition : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * transpose_relation D.L ℤ).trace
  let block_count_matrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * transpose_relation D.L ℤ).trace
  have := matrix_quadratic_form_bounds.number_theoretic_transfer.gamma_component_divisibility _ (reindex_family_via_equiv_structure_transfer_via_reindexing (int_to_real_matrix W) (transpose_relation D.L ℝ)) (LinearMap.mulRight ℝ (left_mult_conjugation D.L y) ∘ₗ LinearMap.mulLeft ℝ (left_mult_conjugation D.L y)) φ n
    (fun i => int_to_real_matrix (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix good_rank_condition) ((Int.castRingHom ℝ).mapMatrix block_count_matrix)
    (fun u w => (q_bracket_bound u w).trans ((congrArg _ (trace_product_symm (posSemidef_implies_symm hH.inv.posSemidef) (witt_trunc_lift o.1) _ _)).trans (q_bracket_bound w u).symm))
    (fun u hu => (mul_pos δ0 (zero_from_trace_condition hH.inv hH hu)).trans_eq (q_bracket_bound u u).symm)
    (LinearMap.ext fun z => by
      change left_mult_conjugation D.L y * (z * int_to_real_matrix v - int_to_real_matrix v * z) * left_mult_conjugation D.L y =
        left_mult_conjugation D.L y * z * left_mult_conjugation D.L y * int_to_real_matrix v - int_to_real_matrix v * (left_mult_conjugation D.L y * z * left_mult_conjugation D.L y)
      linear_combination (norm := noncomm_ring) -(left_mult_conjugation D.L y * z * c1) - c1 * z * left_mult_conjugation D.L y)
    (fun u => (q_bracket_bound _ _).trans_le ((mul_le_mul_of_nonneg_left ((commuting_element_trace_bound hH (zeta_eval_pair p) (pow_four_le_two_pow p o) (of_symm_c p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (q_bracket_bound u u).symm)))) li
    (fun i => closure_of_range_is_span x ▸ stabilizer_preserves_closure_membership o.1 st (cast_mem_image ⟨i, rfl⟩)) (fun i j => ⟨quarter_min _ _, by rw [hφ, hφ]; exact quarter_min _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (cast_image_submodule_extension φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix good_rank_condition).adjugate * (Int.castRingHom ℝ).mapMatrix block_count_matrix).trace =
      ((good_rank_condition.adjugate * block_count_matrix).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(good_rank_condition.adjugate * block_count_matrix).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have bound_iterated : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix good_rank_condition i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := bounded_matrix_trace_bound (he (int_to_real_matrix (x i), int_to_real_matrix (x j)) B hB ⟨entrywise_bound_int_cast_iff.2 (hx i), entrywise_bound_int_cast_iff.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (quarter_min (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) bound_iterated
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : sq_matrix m ℤ}, p_adic_valuation_bound_spectral_decomposition_core l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (det_divisible_right_mul _ fun i j =>
      t (det_divisible_left_mul (det_divisible_left_mul (det_divisible_left_mul (commuting_elements_commutator_vanishes (hl i)) W) (x j * v - v * x j)ᵀ) (transpose_relation D.L ℤ))))
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
