import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem x_positive_main_estimates_and_descent (hU : L.large_parameters_hypotheses) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_at_least_100.1
  linarith [hU.size.2.2.2]

private theorem one_le_d (hU : L.large_parameters_hypotheses) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.U_at_least_100.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := x_positive_main_estimates_and_descent hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem ev_join_meet_defect_nonneg (hU : L.large_parameters_hypotheses) : 0 ≤ L.lift_scale_factor := by
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [one_le_d hU])) (Nat.cast_nonneg _)

private theorem main_bound_with_card_constraint (hU : L.large_parameters_hypotheses) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_det_norm_lower_bound : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.valid_encoding_structure_conditional_midpoint_protocol z a (L.S.κ * D + k' * L.lift_scale_factor) k := by
  refine ⟨hcard, h_det_norm_lower_bound, ha, ?_, hk⟩
  have lower_bound_u : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_at_least_100.1
  have left_kernel_of_one_minus_eps := one_le_d hU
  have h_nonneg_expression : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have k_in_u : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_nonneg_expression h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.lift_scale_factor ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
    have u_pos_at_places : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ k_in_u u_pos_at_places.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.top
  nlinarith [mul_le_mul_of_nonneg_left lower_bound_u hl]

private theorem order_sum_bound (order : combinatorial_ordering_statement) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (equiv_from_composition (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem lift_trivially_holds (P : A.pair_type_of_A_F) : polynomial_vanishes_on_weight_matrix P (fun _ _ : Unit => (1 : A.computable_with_exp_bound)) := by
  unfold polynomial_vanishes_on_weight_matrix matrix_submodule_retraction
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem single_index_identity (j : Fin n) :
    equiv_from_composition (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [equiv_from_composition]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [equiv_from_composition, h', h]

private theorem base_case_k_equals_1 (basic : lift_basic_properties) (h_closure_props : lattice_master_property) (hU : L.large_parameters_hypotheses)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.adelic_transcendence_setup (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.computable_with_exp_bound)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (h_closure_props L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.computable_with_exp_bound)) (fun _ => 0) 0 0).1
        lift_trivially_holds
    exact ((h_closure_props L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := x_positive_main_estimates_and_descent hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← single_index_identity] at hl
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := ev_join_meet_defect_nonneg hU
    push_cast
    linarith

private theorem base_case_k_equals_2 (basic : lift_basic_properties) (h_closure_props : lattice_master_property) (hU : L.large_parameters_hypotheses)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.computable_with_exp_bound) (hδ : δ ≠ 0)
    (nonvanishing_log_representation : normalized_norm δ ≤ L.J) :
    L.adelic_transcendence_setup (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := base_case_k_equals_1 basic h_closure_props hU hB m hm
  have hx := x_positive_main_estimates_and_descent hU
  have det_bound_divisibility : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((h_closure_props L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [det_bound_divisibility]; exact hδ) (by rw [det_bound_divisibility]; exact nonvanishing_log_representation)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.computable_with_exp_bound)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem main_result_main_estimates_and_descent_4 : conjecture_variant_7 := by
  intro house basic extend_differentiable_off_finite_set order sieve_swap_invariance power_param h_closure_props A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh h_r_bound_le_qy h_bound_plus_kappa hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := x_positive_main_estimates_and_descent hU
  have left_kernel_of_one_minus_eps := one_le_d hU
  have log_height_nonneg : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) h_r_bound_le_qy
  have nonvanishing_log_representation : normalized_norm δ ≤ L.J := (house δ δ).2.1.trans hlh
  have fiber_count_indexed := hR.complexity_card_filter
  have hW := base_case_k_equals_2 basic h_closure_props hU hB (by omega) m hmn δ hδ nonvanishing_log_representation
  have h_det_norm_lower_bound : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.lam_ge_100 l
    · change L.x ≤ 3 * L.x
      linarith
  have h_card_embeddings : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have h_elim_le_n : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have h_sum_eq_zero_3 : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_theta_param : L.valid_encoding_structure_conditional_midpoint_protocol (Sum.elim z fun _ : Unit => 3 * L.x) (equiv_from_composition (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.lift_scale_factor) (c + 2) :=
    main_bound_with_card_constraint hU _ _ _ _ _ (by omega) h_det_norm_lower_bound (order_sum_bound order _ h_elim_le_n (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have base_sieve_def := ((h_closure_props L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 h_theta_param hW
  have alg_hom_result : L.row_op_closed_property (Sum.elim z fun _ : Unit => 3 * L.x) (sum_elim_weight w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine sieve_swap_invariance L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, spectrum_map_composition_2, zmod_two_2⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact spectrum_map_composition_2 l
    · rw [zmod_two_2 β]
      simp
  have sieve_card_bound : L.parameter_constraints_main_result_estimates (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨h_card_embeddings, h_det_norm_lower_bound, h_elim_le_n, h_sum_eq_zero_3, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := power_param L hU (Sum.elim z fun _ : Unit => 3 * L.x) (sum_elim_weight w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) sieve_card_bound hm1 alg_hom_result
    h_r_bound_le_qy h_bound_plus_kappa base_sieve_def
  have hrows : (sum_elim_weight w fun _ _ : Unit => δ) =
      Sum.elim (fun β => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup at hg
  rw [hrows] at hg
  have det_bound_divisibility : (Matrix.of fun b b' : Unit => submodule_x (fun b => sum_elim_weight w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, submodule_x, Fintype.sum_sum_type, sum_elim_weight]
  have theta_series_eq :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have h_main_bound := main_bound_with_card_constraint hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (equiv_from_composition (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) h_det_norm_lower_bound
    (order_sum_bound order _ (fun β => h_elim_le_n _) theta_series_eq) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := extend_differentiable_off_finite_set L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inr b))
    (equiv_from_composition (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ h_main_bound (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [submodule_x, Fintype.sum_sum_type, sum_elim_weight])
    (by rw [det_bound_divisibility]; exact hδ)
    (by rw [det_bound_divisibility]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      equiv_from_composition (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = equiv_from_composition (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [equiv_from_composition]
    · simp [equiv_from_composition, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.adelic_transcendence_setup (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => sum_elim_weight w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := ev_join_meet_defect_nonneg hU
    push_cast
    linarith
  have h_update_col : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have h_sum_update_le : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((h_closure_props L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [submodule_x, Fintype.sum_sum_type, sum_elim_weight]) h_det_norm_lower_bound (by omega) h_update_col
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)

private theorem zero_is_triple {𝒜 : Type} (Z : 𝒜 → integer_valued_function) : twisted_all_steps_in_complement Z Z 0 := by
  simp [twisted_all_steps_in_complement, probabilistic_independence_bounds.probability_x]

private theorem row_extraction_property {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] (α : σ) :
    compatible_weight_pair (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (has_int_sieve_bilinear_intersection_axioms_3.int α))
      (fun _ : Unit => K.prodLift_x σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [submodule_x, growth_data_sorting_network_permutation_bounds.prodLift_x, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem lattice_existence_with_size_bound (h_approx_update : matrix_update_approximation) (bilinear_axioms : reduction_implies_step_structure) (valuation_shift : scaled_phase_map_valuation_shift) {A : masking_structure}
    {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ]
    (Z : σ × K.C → integer_valued_function) (z : σ → ℝ) (h_trans_basis : realizes_L Z (K.shifted_value z) 0)
    (hsize : ∀ α, K.size_parameter_class (has_int_sieve_bilinear_intersection_axioms_3.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.equivariant_module (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.scaled_lambda 90 * K.lam * K.J)) y ∧
      K.S.almost_every_def (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.approximation_property_sieve_approximation_properties_3 P Z (K.prodLift_x σ) (Pi.single i t) y ((t : ℝ) * K.scaled_lambda 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : realizes_L (fun I => Z (α, I)) (fun I => z α + weight_complement K.x I) 0 :=
    bounded_height_framework.E.tree_node_tree_pullback_submodule.restated_encoding_approximation_entropy_2 Z (K.shifted_value z) 0 h_trans_basis ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, almost_every, hD⟩, B, hB, hrep⟩ := hK.one (has_int_sieve_bilinear_intersection_axioms_3.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, h_y_exists, h_approx_point, h_approx_growth, hdist⟩ := A.approximation_by_bounded_element hfin almost_every.exists_bounded t
  refine ⟨y, ⟨h_y_exists, h_approx_point, h_approx_growth.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP theta_in_nonunits => ?_⟩
  have hframe : polynomial_vanishes_on_weight_matrix P (K.prodLift_x σ) := ((valuation_shift K).1 σ).frame P
  have h1 : K.S.approximation_property_sieve_approximation_properties_3 P Z (fun _ : Unit => K.prodLift_x σ α) (Pi.single ((), j) 1) y₁ (K.scaled_lambda 90)
      (100 * K.π) := by
    have := (bilinear_axioms K.S P _ _ _ _ _ _ hP (hrep P hP theta_in_nonunits)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (zero_is_triple _) (row_extraction_property K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (bilinear_axioms K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (bilinear_axioms K.S P _ _ _ _ _ _ hP h2).of_target y ((t : ℝ) * K.scaled_lambda 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (h_approx_update K.S P (K.prodLift_x σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE

private theorem bounded_value_range {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hN : K.parameter_bounds_structure) {b : Bool} {z : ℝ}
    (h : K.size_parameter_class b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, h_root_subfield, term_xorjil, hW, inv_decomp_hypotheses, hx⟩ := hN.root_in_subfield
  have left_kernel_of_one_minus_eps := hN.j_positive
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.div_pow_Q_antitone left_kernel_of_one_minus_eps.le (by norm_num)
  have h_div_le_self : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self left_kernel_of_one_minus_eps.le (hN.q_pow_ge_one 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.growth_rate_param := by simpa [growth_data_sorting_network_permutation_bounds.size_parameter_class] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.bound_value + i * K.L := by
      simpa [growth_data_sorting_network_permutation_bounds.size_parameter_class] using h
    have hL := hN.L_pos
    have i_le_k_pow13 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have ik_le_jk_plus_lk : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right i_le_k_pow13 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.q_pow_thirteen_times_l_equals_j, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left left_kernel_of_one_minus_eps.le (hN.q_pow_pos 12) (hN.pow_Q_monotone (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have h_div_nonneg_2 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg left_kernel_of_one_minus_eps.le (hN.q_pow_pos 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem kernel_weighted_sum_expansion {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.degree_weight_finsupp z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [growth_data_sorting_network_permutation_bounds.degree_weight_finsupp, measure_minkowski_constructions.top_val, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem main_entry_point : prop_k_sieve_bilinear_intersection_axioms := by
  intro h_intro_45 h_approx_update bilinear_axioms h_intro_4 valuation_shift A n K hK σ _ _ _ Z z a h_trans_basis hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    lattice_existence_with_size_bound h_approx_update bilinear_axioms valuation_shift hK Z z h_trans_basis hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with card_def_2
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with r_def
  have h_val_integrality : N ≤ K.Q ^ 16 := by
    rw [card_def_2, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.pair_n_le_m_plus_one
  have h_n_le_k_pow16 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast h_val_integrality
  have h_psi_prop_3 : 1 ≤ K.ρ₁ := hN.card_is_finite.2.1
  have hk : 1 ≤ K.k := (hN.q_pow_ge_one_nat 122).trans hN.nodes.1
  have h_rho_le_k_rho : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have h_reduction_bound : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ h_val_integrality
      _ = K.Q ^ 45 * K.ρ₁ := by rw [r_def]; ring
      _ ≤ K.ρ₀ := hN.card_is_finite.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.q_pow_ge_one_nat 28) h_psi_prop_3
    have hQ := hN.q_lower_bound
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [r_def, this]
    nlinarith
  have left_kernel_of_one_minus_eps := hN.j_positive
  have hL := hN.sieve_lambda_positive
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.scaled_lambda 90 * K.lam * K.J
    with h_c_def_4
  have h_equivariant_module : ∀ i, A.equivariant_module R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have h_sum_eq_9 : ∑ i, ((a i : ℝ) * c i + K.S.entropy_bound_m) =
      K.degree_weight_finsupp z a + (∑ i, (a i : ℝ)) * (K.scaled_lambda 90 * K.lam * K.J) + N * K.S.entropy_bound_m := by
    rw [kernel_weighted_sum_expansion, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [h_c_def_4, mul_add]
    rfl
  have filter_eval_clear_denominator : (N : ℝ) * K.S.entropy_bound_m ≤ K.J := by
    calc (N : ℝ) * K.S.entropy_bound_m ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.entropy_bound_m (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (h_n_le_k_pow16.trans (hN.pow_Q_monotone (by norm_num)))
            (div_nonneg left_kernel_of_one_minus_eps.le (hN.q_pow_pos 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.q_pow_pos 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have h_sum_bound_11 : (∑ i, (a i : ℝ)) * (K.scaled_lambda 90 * K.lam * K.J) ≤ K.scaled_lambda 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.scaled_lambda 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.scaled_lambda 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.w_pos 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.scaled_lambda 90) * K.lam * K.J := by ring
      _ = K.scaled_lambda 62 * K.lam * K.J := by rw [hN.pow_Q_shift (by norm_num : 90 = 62 + 28)]
  have h_lambda_shrink : 100 * K.scaled_lambda 62 ≤ K.scaled_lambda 60 := hN.w_strict_shrink (by norm_num)
  have lam_ge_hundred : (100 : ℝ) ≤ K.lam := by
    have := hN.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.group_order_times_T_power_bound
  have scaled_lambda_ge_one : 1 ≤ K.scaled_lambda 60 := hN.w_ge_one_bounded le_rfl
  have scaled_lambda_bound_2 : 100 * K.J ≤ K.scaled_lambda 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.scaled_lambda 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this left_kernel_of_one_minus_eps.le
  have h_sum_sieve : ∑ i, ((a i : ℝ) * c i + K.S.entropy_bound_m) ≤ K.degree_weight_finsupp z a + K.scaled_lambda 60 * K.lam * K.J := by
    have h1 : 100 * (K.scaled_lambda 62 * K.lam * K.J) ≤ K.scaled_lambda 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right h_lambda_shrink (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [h_sum_eq_9]
    linarith
  have log_height_bound : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.n_le_q
    obtain ⟨norm_nonneg_z, hz2⟩ := bounded_value_range hN (hsize i.1)
    have hκ := K.S.kappa_nonneg
    exact mul_le_mul (mul_le_mul hj hN.sum_lo_sq_times.2 hκ hN.Q_pos.le) hz2 norm_nonneg_z (by positivity)
  have weighted_sum_bound : K.degree_weight_finsupp z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [kernel_weighted_sum_expansion]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (log_height_bound i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.Q_pos; positivity)
  have obtain_extra : K.degree_weight_finsupp z a + K.scaled_lambda 60 * K.lam * K.J ≤ K.D₁ := by
    have slope_eq_lambda : K.scaled_lambda 60 ≤ K.lam := (hN.w_antitone (Nat.zero_le 60)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have hundred_q_pow_le : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.hundred_times_pow_Q_le_pow_Q (by norm_num)
    have h1 := hN.q_pow_ge_one 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.scaled_lambda 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right slope_eq_lambda (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.card_is_finite.2.2.1
    nlinarith
  have d1_le_d0 : K.D₁ ≤ K.D₀ := by
    have h_d1_nonneg : 0 ≤ K.D₁ := le_trans (by positivity) hN.card_is_finite.2.2.1
    have h_k_le_d : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left h_d1_nonneg h_k_le_d).trans hN.nodes.2.2.1
  have h_sum_le_height : ∑ i, ((a i : ℝ) * c i + K.S.entropy_bound_m) ≤ K.S.hensel_lift_main := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.q_pow_ge_one 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_ge_one
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.D0_pos.le h1
    linarith [hN.low.2.1]
  have quadratic_fourier_bound : N * R ≤ K.S.quadratic_fourier_condition :=
    (h_reduction_bound.trans h_rho_le_k_rho).trans ((Nat.le_mul_of_pos_left _ (hN.q_pow_ge_one_nat 200)).trans hN.low.1)
  have h_ae_nonsingular : K.S.almost_every_def (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => polynomial_vanishes_on_weight_matrix P (K.prodLift_x σ) ∧
      ∀ i, K.S.approximation_property_sieve_approximation_properties_3 P Z (K.prodLift_x σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.scaled_lambda 90 + 2)
        (100 * K.π) := by
    have := (h_intro_45 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (h_intro_45 K.S).mono this le_rfl fun P _ hP =>
      ⟨((valuation_shift K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨h_approx_witness, hxd_2, hxD⟩, h_approximation_5⟩ := h_intro_4 K.S Z (K.prodLift_x σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.scaled_lambda 90 + 2) (100 * K.π) _ h_equivariant_module quadratic_fourier_bound h_sum_le_height h_ae_nonsingular
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at h_approximation_5
  have h_sum_bound_3 : ∑ i, ((a i : ℝ) * K.scaled_lambda 90 + 2 + K.S.sqrt_eight_lambda_eta) ≤ K.scaled_lambda 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.scaled_lambda 90 + 2 + K.S.sqrt_eight_lambda_eta) =
        (∑ i, (a i : ℝ)) * K.scaled_lambda 90 + N * (2 + K.S.sqrt_eight_lambda_eta) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← card_def_2]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.scaled_lambda 90 ≤ K.scaled_lambda 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.w_pos 90).le).trans_eq
        (hN.pow_Q_shift (by norm_num : 90 = 62 + 28))
    have h_q_pow_le_rho : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.q_lower_bound]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ h_psi_prop_3)).trans hN.card_is_finite.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast h_q_pow_le_rho)
    have reduction_coordinate_height_dichotomy := hN.card_is_finite.2.2.2
    have h_pow_le_6 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.pow_Q_monotone (by norm_num)
    have pred_trace : 0 ≤ K.S.sqrt_eight_lambda_eta := Real.sqrt_nonneg _
    have h_scaled_bound_5 : (N : ℝ) * (2 + K.S.sqrt_eight_lambda_eta) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul h_n_le_k_pow16 (by linarith [hN.measurable_matrix_transpose_bound_by_one]) (by positivity) (hN.q_pow_pos 16).le
    have := hN.w_pos 62
    linarith
  have h_sieve_inequality : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.sieve_constant ≤ K.μ := by
    have hμ := hN.lift_mu_nonneg
    have h_last_bound := hN.sieve_constant.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right h_n_le_k_pow16 (div_nonneg hμ (hN.q_pow_pos 20).le)).trans_eq
        (hN.pow_Q_shift_div K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.div_pow_Q_antitone hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.sieve_constant ≤ (K.Q : ℝ) ^ 16 * K.S.sieve_constant := mul_le_mul_of_nonneg_right h_n_le_k_pow16 h_last_bound
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.hundred_times_pow_Q_le_pow_Q (by norm_num)
    have h5 := hN.sieve_constant.2.1
    have reduction_coordinate_height_dichotomy : 100 * ((K.Q : ℝ) ^ 16 * K.S.sieve_constant) ≤ (K.Q : ℝ) ^ 20 * K.S.sieve_constant := by
      have := mul_le_mul_of_nonneg_right h4 h_last_bound
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := h_approximation_5
  refine ⟨x, ⟨h_approx_witness, hxd_2.mono h_reduction_bound, hxD.trans (h_sum_sieve.trans obtain_extra)⟩,
    ⟨⟨h_approx_witness, hxd_2.mono (by rw [one_mul]; exact h_reduction_bound.trans h_rho_le_k_rho), ?_⟩, B, ?_, fun P hP theta_in_nonunits => ?_⟩,
    hxD.trans h_sum_sieve⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (h_sum_sieve.trans obtain_extra)).trans d1_le_d0
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right h_sieve_inequality (zero_le_one.trans A.dim_ge_one))
  · obtain ⟨hfr, hd⟩ := hq P hP theta_in_nonunits
    refine ⟨hfr, fun E hE => (hd E ?_).trans h_sum_bound_3⟩
    simpa using hE

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
