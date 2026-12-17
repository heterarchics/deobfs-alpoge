module
public import Proofs.galois_field_construction_2
public import Proofs.independent_family_cone
public import Proofs.repr_coefficient_house_bound
public import Proofs.projection_contraction_props
public import Proofs.quotient_seminorm_projection
public import Proofs.bilinear_integral_bound
public import Proofs.zmod_lift_independence
public import Proofs.probabilistic_independence_bounds_4


@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.seminorm_bounds_and_subadditivity
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc approximation_step_frobenius_approximation_convergence (q α) (S α).iterative_join}
  {p : place_type_measure_minkowski_constructions L} {s : σ → ℝ} {cS : ℕ}

theorem subadditivity_of_seminorm {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h := op_lipschitz x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem trivial_inequality_from_cardinality (w : main_construction_data_additive_combinatorics_sieve L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  nlinarith


theorem log_q_at_least_one (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ (by linarith)).trans ST.t_pow_le_h
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have implies_chain_step : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
  have pow_pos_bound_2 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (100 : ℝ) ≤ q α := by
    have := ST.q_lower_bound_3 α
    have H_product_rule : (1 : ℝ) * 1 * 1 * 100 ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem growth_bound_for (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    weighted_integral_sum_additive_combinatorics_sieve ST.scale_params_2.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
        (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.scale_params_2.e * ST.scale_params_2.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hspec := constructed_object_properties_additive_combinatorics_sieve sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.scale_params_2.n = sc.n := ST.t_eq_two_sc_t.2.1
  have hg : weighted_integral_sum_additive_combinatorics_sieve ST.scale_params_2.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.scale_params_2.n * (g.K * g.η) := bilinear_form_bound_additive_combinatorics_sieve_3 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.log_q_lower_bound α
  have he : 100 * ST.scale_params_2.e * ST.scale_params_2.T ≤ 1 := by
    rw [ST.e'', ST.t_eq_two_sc_t.2.2.2.2]
    have implies_chain_step : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact implies_chain_step
  have := log_q_at_least_one ST α
  linarith

theorem bound_weighted_zmod_sum (w : main_construction_data_additive_combinatorics_sieve L) {sc₁ : sieve_parameter_context} {qq : σ → ℕ} [∀ α, NeZero (qq α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (option_product_coproduct_index : ∀ α, w.field_sieve_data sc₁ approximation_step_frobenius_approximation_convergence (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s' α ≤ s₀) {z : ℝ} (hg : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z)
    (Y : ∀ α, product_finite_type → vec_mod_q w.D (qq α)) (hY : uniform_random_variable fun ω α => Y α ω) :
    norm_from_origin (w.weighted_operator_sum option_product_coproduct_index s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := main_construction_data_additive_combinatorics_sieve.operator_sum_norm_bound w option_product_coproduct_index hs hY
  have hsum : ∑ α, (weighted_integral_sum_additive_combinatorics_sieve sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (weighted_integral_sum_additive_combinatorics_sieve sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm_from_origin (w.weighted_operator_sum option_product_coproduct_index s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc norm_from_origin (w.weighted_operator_sum option_product_coproduct_index s' Y) = √(norm_from_origin (w.weighted_operator_sum option_product_coproduct_index s' Y) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem bound_to_norm (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) {G : product_finite_type → ST.local_data_modular_frame_parameters} (hG : Loc G) :
    norm_from_origin (kernel_quotient_path_construction w.W G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hpos : ∀ α, (0 : ℝ) < (ST.exponent_bound α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) := fun α => by
    have h_bound_56 : (0 : ℝ) < ST.exponent_bound α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hD0 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hloc : ∀ α, Real.log ((ST.exponent_bound α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ≤
      4 * Real.log (q α) := by
    intro α
    have h_growth_bound_6 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have pow_pos_bound_2 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have implies_chain_step : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have h_bound_56 : (0 : ℝ) ≤ ST.exponent_bound α := Nat.cast_nonneg _
    have tail_in_u : (ST.exponent_bound α : ℝ) ≤ q α := by nlinarith [ST.h_pow_bound_39 α]
    have h_not_in_bounds : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.q_lower_bound_3 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    have hle : (ST.exponent_bound α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ (q α : ℝ) ^ 4 := by
      calc (ST.exponent_bound α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
            gcongr
        _ = (q α : ℝ) ^ 4 := by ring
    calc _ ≤ Real.log ((q α : ℝ) ^ 4) := Real.log_le_log (hpos α) hle
      _ = 4 * Real.log (q α) := by rw [Real.log_pow]; norm_num
  have hcard : (Fintype.card ST.local_data_modular_frame_parameters : ℝ) =
      ∏ α, ((ST.exponent_bound α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ^ Fintype.card w.D := by
    simp only [auxiliary_structure_for_main_construction.local_data_modular_frame_parameters, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
    push_cast
    ring
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.local_data_modular_frame_parameters) := entropy_upper_bound_log_card hG
      _ = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.exponent_bound α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) := by
          rw [hcard, Real.log_prod fun α _ => (pow_pos (hpos α) _).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by nlinarith [hq α, hloc α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm_from_origin (kernel_quotient_path_construction w.W G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [norm_sq_W_eq_H hG]; exact hH
  calc norm_from_origin (kernel_quotient_path_construction w.W G) = √(norm_from_origin (kernel_quotient_path_construction w.W G) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem bound_scaled_to_sum (w : main_construction_data_additive_combinatorics_sieve L) {z : ℝ} {theta_value : σ → Type} [∀ α, Fintype (theta_value α)]
    [∀ α, Nonempty (theta_value α)] [∀ α, DecidableEq (theta_value α)] (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (boolean_component_weight : ∀ α, Real.log (Fintype.card (theta_value α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, vec_mod_q w.D (q α) × theta_value α → Γ α) (X : product_finite_type → ∀ α, vec_mod_q w.D (q α))
    (Rx : product_finite_type → ∀ α, theta_value α) (hU : uniform_random_variable (shifted_pair X Rx)) :
    norm_from_origin (span_of_finset_pairwise Finset.univ fun α => s' α • kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, product_finite_type → vec_mod_q w.D (q α) × theta_value α := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, vec_mod_q w.D (q α)) × (∀ α, theta_value α)) ≃ (∀ α, vec_mod_q w.D (q α) × theta_value α) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_mem_z : uniform_random_variable fun ω α => Z α ω := independent_family_measure.indep_equiv_map hU e
  have hI : mutually_independent Z := (indep_pi_iff.mp h_mem_z).2
  have hL : ∀ α, Loc (Z α) := fun α => ((indep_pi_iff.mp h_mem_z).1 α).1
  have h_sum_elim_eq : ∀ α, measurable_wrt (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have h_val_bound_9 : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.pair_relation_base (hL α) (h_sum_elim_eq α)
  have hC := w.tomasking_structure.toExt.norm_add_nonneg_smul
  have hc : ∀ α, is_nonpositive_on_special_set (s' α • kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ∧
      stabilizer_of_coloring (Z α) (s' α • kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) := fun α =>
    ⟨hC.2.2 _ _ (loc_implies_of_construction (h_val_bound_9 α)), (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate (h_val_bound_9 α)).mono (h_sum_elim_eq α))⟩
  obtain ⟨-, hn, -⟩ := block_2 (h := w.tomasking_structure) hI hc hc
  have hper : ∀ α, norm_from_origin (s' α • kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have one_le_h : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := entropy_deterministic_map (hL α) (h_sum_elim_eq α)
    have h_coeff_vanishes_2 : H (Z α) ≤ Real.log (Fintype.card (vec_mod_q w.D (q α) × theta_value α)) := entropy_upper_bound_log_card (hL α)
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have cons_le_sum_pairs : (0 : ℝ) < Fintype.card (theta_value α) := by exact_mod_cast Fintype.card_pos
    have norm_inv_two_complex_le_one : Real.log (Fintype.card (vec_mod_q w.D (q α) × theta_value α)) =
        (Fintype.card w.D : ℝ) * Real.log (q α) + Real.log (Fintype.card (theta_value α)) := by
      rw [Fintype.card_prod, w.card_finite_type_eq_q_pow, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_pos zero_character_bounded_denominator _).ne' cons_le_sum_pairs.ne', Real.log_pow]
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have pfaffian_as_determinant_of_submatrix : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have h_coeff_degree : norm_from_origin (kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [norm_sq_W_eq_H (h_val_bound_9 α)]; linarith [hq α, boolean_component_weight α]
    rw [norm_smul_nnreal, mul_pow]
    have h0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left h_coeff_degree (sq_nonneg _)
  have h2 : norm_from_origin (span_of_finset_pairwise Finset.univ fun α => s' α • kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(norm_from_origin (span_of_finset_pairwise Finset.univ fun α => s' α • kernel_quotient_path_construction w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

end additive_combinatorics_sieve.Field.field_galois_approximation.seminorm_bounds_and_subadditivity
