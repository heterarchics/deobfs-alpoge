module

public import Proofs.auxiliary_scaling_construction
public import Proofs.mixed_radix_combining
public import Proofs.distance_weight_triangle_bounds
public import Proofs.bilinear_integral_bound
public import Proofs.zmod_lift_independence

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds mixed_radix_combining_and_crt

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → CoefficientData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

def combine_zmod_components (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) (V₀ : product_finite_type → ∀ _ : σ, ZMod (ST.h ^ 2))
    (H : product_finite_type → ∀ _ : σ, ZMod ST.h) (L : product_finite_type → ∀ α, ZMod (ST.D α)) : product_finite_type → ∀ α, ZMod (ST.D α * ST.h ^ 2) :=
  fun ω α => (((V₀ ω α + (((H ω α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (L ω α).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def build_measure (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) (s₀ : ℝ≥0) (G : product_finite_type → ST.local_data_modular_frame_parameters) : w.A.M.F :=
  (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal)
        (fun α ω => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G

def compute_threshold_T (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) : ℝ :=
  entropy_growth_bound (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scale_params_2.τ) ST.scale_params_2.T

private theorem subadditivity_of_seminorm {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h := op_lipschitz x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

private theorem witt_vector_coefficient_identity_witt_vector_teichmuller_eval (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) {G : product_finite_type → ST.local_data_modular_frame_parameters} (hG : uniform_random_variable G) :
    (uniform_random_variable fun ω α => (G ω).1 α) ∧
      uniform_random_variable fun ω α => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.local_data_modular_frame_parameters → (∀ α, ZMod (ST.exponent_bound α)) × ((∀ α, ZMod (ST.D α * ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h)) :=
    fun p => (p.1, fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, h_shifted_eval⟩ := he
      subst hu h_shifted_eval
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have log_height_division_bound := congrArg (· / ST.D α) e1
        have infimum_related_value := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α).val_lt, zero_add] at log_height_division_bound
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α).val_lt] at infimum_related_value
        have boolean_component_weight := ZMod.val_injective _ log_height_division_bound
        exact ⟨add_right_cancel boolean_component_weight, ZMod.val_injective _ infimum_related_value⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => (key α).1) (Prod.ext rfl (funext fun α => (key α).2)))
    · simp only [auxiliary_structure_for_main_construction.local_data_modular_frame_parameters, Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have hf := independent_family_measure.indep_equiv_map hG (Equiv.ofBijective f hfb)
  exact ⟨independent_family_measure.indep_fst hf, independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd hf)⟩

private theorem bound_weighted_zmod_sum {sc₁ : sieve_parameter_context} {qq : σ → ℕ} [∀ α, NeZero (qq α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (option_product_coproduct_index : ∀ α, w.field_sieve_data sc₁ (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) {z : ℝ}
    (hg : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z) (Y : ∀ α, product_finite_type → ZMod (qq α))
    (hY : uniform_random_variable fun ω α => Y α ω) : norm_from_origin (w.weighted_operator_sum option_product_coproduct_index s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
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

private theorem log_q_at_least_one (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hP2 : (2 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.two_le
  have norm_le_one_2 : (1 : ℝ) ≤ ST.h := by
    have h_bound_86 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    exact h_bound_86.trans ST.t_pow_le_h
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have pow_pos_bound_2 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (200 : ℝ) ≤ q α := by
    have := ST.q_lower_bound_3 α
    have H_product_rule : (2 : ℝ) * 1 * 1 * 100 ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem growth_bound_for (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    weighted_integral_sum_additive_combinatorics_sieve ST.scale_params_2.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k)
        (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k) + 100 * ST.scale_params_2.e * ST.scale_params_2.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hspec := constructed_object_properties_additive_combinatorics_sieve sc.n g P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.scale_params_2.n = sc.n := ST.t_eq_two_sc_t.2.1
  have hg : weighted_integral_sum_additive_combinatorics_sieve ST.scale_params_2.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k)
      (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k) ≤ Real.log (q α) := by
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

private theorem bound_to_norm (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) {G : product_finite_type → ST.local_data_modular_frame_parameters} (hG : Loc G) :
    norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hcard : (Fintype.card ST.local_data_modular_frame_parameters : ℝ) ≤ ∏ α, (q α : ℝ) ^ 4 := by
    simp only [auxiliary_structure_for_main_construction.local_data_modular_frame_parameters, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => by positivity) fun α _ => ?_
    have h_growth_bound_6 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have pow_pos_bound_2 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have h_bound_56 : (0 : ℝ) ≤ ST.exponent_bound α := Nat.cast_nonneg _
    have tail_in_u : (ST.exponent_bound α : ℝ) ≤ q α := by nlinarith [ST.h_pow_bound_39 α]
    have h_not_in_bounds : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.q_lower_bound_3 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ (P : ℕ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    calc (ST.exponent_bound α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
          gcongr
      _ = (q α : ℝ) ^ 4 := by ring
  have zero_character_bounded_denominator : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.local_data_modular_frame_parameters) := entropy_upper_bound_log_card hG
      _ ≤ Real.log (∏ α, (q α : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard
      _ = ∑ α, 4 * Real.log (q α) := by
          rw [Real.log_prod fun α _ => (pow_pos (zero_character_bounded_denominator α) 4).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by linarith [hq α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [norm_sq_W_eq_H hG]; exact hH
  calc norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G) = √(norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem bound_scaled_to_sum {z : ℝ} {v : σ → ℕ} [∀ α, NeZero (v α)] (hq : ∀ α, Real.log (q α) ≤ z)
    (boolean_component_weight : ∀ α, Real.log (v α) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) (A : matroid_structure_entropy_decomposition_determinant_3)
    {Γ : σ → Type} (F : ∀ α, ZMod (q α) × Fin (v α) → Γ α) (X : product_finite_type → ∀ α, ZMod (q α))
    (Rx : product_finite_type → ∀ α, Fin (v α)) (hU : uniform_random_variable (shifted_pair X Rx)) :
    norm_from_origin (span_of_finset_pairwise Finset.univ fun α => s' α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, product_finite_type → ZMod (q α) × Fin (v α) := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) ≃ (∀ α, ZMod (q α) × Fin (v α)) :=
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
  have hc : ∀ α, (s' α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))).step_mean = 0 ∧
      stabilizer_of_coloring (Z α) (s' α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) := fun α => by
    have hm : (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))).step_mean = 0 :=
      (A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (h_val_bound_9 α))).1
    exact ⟨by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm, mul_zero], (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate (h_val_bound_9 α)).mono (h_sum_elim_eq α))⟩
  obtain ⟨-, hn, -⟩ := block_2 hI hc hc
  have hper : ∀ α, norm_from_origin (s' α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have one_le_h : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := entropy_deterministic_map (hL α) (h_sum_elim_eq α)
    have h_coeff_vanishes_2 : H (Z α) ≤ Real.log (Fintype.card (ZMod (q α) × Fin (v α))) := entropy_upper_bound_log_card (hL α)
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have cons_le_sum_pairs : (0 : ℝ) < v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
    have norm_inv_two_complex_le_one : Real.log (Fintype.card (ZMod (q α) × Fin (v α))) = Real.log (q α) + Real.log (v α) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul zero_character_bounded_denominator.ne' cons_le_sum_pairs.ne']
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have pfaffian_as_determinant_of_submatrix : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have h_coeff_degree : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [norm_sq_W_eq_H (h_val_bound_9 α)]; linarith [hq α, boolean_component_weight α]
    rw [norm_smul_nnreal, mul_pow]
    have h0 : 0 ≤ norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left h_coeff_degree (sq_nonneg _)
  have h2 : norm_from_origin (span_of_finset_pairwise Finset.univ fun α => s' α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(norm_from_origin (span_of_finset_pairwise Finset.univ fun α => s' α • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem measure_equivalence_and_vanishing (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) (s₀ : ℝ≥0) :
    Eqv (build_measure ST s₀) ∧ ∀ G : product_finite_type → ST.local_data_modular_frame_parameters, uniform_random_variable G → (build_measure ST s₀ G).step_mean = 0 ∧ stabilizer_of_coloring G (build_measure ST s₀ G) := by
  refine ⟨fun to_onnf_abbrev G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := witt_vector_coefficient_identity_witt_vector_teichmuller_eval ST hG
    have e1 := main_construction_data_additive_combinatorics_sieve.operator_sum_equivalence w ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) to_onnf_abbrev (fun ω α => (G ω).1 α) hu
    have e2 := main_construction_data_additive_combinatorics_sieve.operator_sum_equivalence w ST.is_special_element_def (fun α => (s α).toNNReal) to_onnf_abbrev
      (fun ω α => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold build_measure
    rw [smul_add_distributive, smul_add_distributive, smul_comm to_onnf_abbrev s₀, W_equivariance to_onnf_abbrev hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := witt_vector_coefficient_identity_witt_vector_teichmuller_eval ST hG
    refine ⟨?_, ?_⟩
    · unfold build_measure
      have hm : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G).step_mean = 0 := (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid hG.1)).1
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, main_construction_data_additive_combinatorics_sieve.operator_sum_in_cone w _ _ hu, main_construction_data_additive_combinatorics_sieve.operator_sum_in_cone w _ _ hy, hm]
      simp
    · unfold build_measure
      have h1 : stabilizer_of_coloring G (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (main_construction_data_additive_combinatorics_sieve.weighted_combination_independent w ST.torsion_character_quotient_representation _ hu).mono fun ω ω' h => by dsimp only; rw [h]
      have h2 : stabilizer_of_coloring G (w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) fun α ω =>
          combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (main_construction_data_additive_combinatorics_sieve.weighted_combination_independent w ST.is_special_element_def _ hy).mono fun ω ω' h => by simp only [combine_zmod_components, h]
      have h3 : stabilizer_of_coloring G (s₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G) := (fixed_set_of_cocycle_nonempty_closed G).1.smul _ _ (W_Z_satisfies_predicate hG.1)
      exact (fixed_set_of_cocycle_nonempty_closed G).1.box _ ((fixed_set_of_cocycle_nonempty_closed G).1.box _ h1 _ h2) _ h3

theorem bound_J_X_norm (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (X : ∀ α, product_finite_type → ZMod (q α)) (hX : uniform_random_variable fun ω α => X α ω) :
    norm_from_origin (w.multi_sieve_apply J X) ≤ 3 * sc.T := by
  have hI : mutually_independent X := (indep_pi_iff.mp hX).2
  have hc : ∀ α, ((J α).Y (X α)).step_mean = 0 ∧ stabilizer_of_coloring (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).mean (X α) ((indep_pi_iff.mp hX).1 α), (J α).fix (X α) ((indep_pi_iff.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := block_2 hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hsq : norm_from_origin (w.multi_sieve_apply J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
    rw [hn]
    calc ∑ α, norm_from_origin ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w (J α) ((indep_pi_iff.mp hX).1 α)
          have h0 := norm_nonneg_normed_cone_structure_3 ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := norm_nonneg_normed_cone_structure_3 (w.multi_sieve_apply J X)
  nlinarith

theorem bound_two_weighted_sums (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, product_finite_type → ZMod (ST.exponent_bound α)) (hU : uniform_random_variable fun ω α => U α ω)
    (Y : ∀ α, product_finite_type → ZMod (ST.D α * ST.h ^ 2)) (hY : uniform_random_variable fun ω α => Y α ω) :
    norm_from_origin (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      norm_from_origin (w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hg : ∀ α (k : ℕ), weighted_integral_sum_additive_combinatorics_sieve ST.scale_params_2.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k)
      (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k) + 100 * ST.scale_params_2.e * ST.scale_params_2.T ≤ 2 * z := fun α k =>
    (growth_bound_for ST hf hs0 α k).trans (by linarith [hq α])
  exact ⟨bound_weighted_zmod_sum ST.torsion_character_quotient_representation hs' (fun α => hg α 0) U hU, bound_weighted_zmod_sum ST.is_special_element_def hs' (fun α => hg α 1) Y hY⟩

theorem norm_bound_ten_times_sqrt (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Ω : σ → ℕ) (witt_map_in_graded_ideal : ∀ α, 1 ≤ Ω α) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (boolean_component_weight : ∀ α, Real.log (v α) ≤ z) (X : product_finite_type → ∀ α, ZMod (q α)) (Rx : product_finite_type → ∀ α, Fin (v α)) (G : product_finite_type → ST.local_data_modular_frame_parameters)
    (hU : uniform_random_variable (shifted_pair (shifted_pair X Rx) G)) :
    norm_from_origin ((span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
                       (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ build_measure ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      norm_from_origin (build_measure ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : uniform_random_variable G := independent_family_measure.pair_independent_snd hU
  have hXR : uniform_random_variable (shifted_pair X Rx) := independent_family_measure.indep_fst hU
  obtain ⟨hu, hy⟩ := witt_vector_coefficient_identity_witt_vector_teichmuller_eval ST hG
  obtain ⟨ha, hb⟩ := bound_two_weighted_sums ST h_remaining_16 hf hP hσ hs hs₀ hspec_applied hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := bound_to_norm ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB := bound_scaled_to_sum hq boolean_component_weight hs' w.A
    (fun α p => (((p.1.val : ℕ) : ZMod (P : ℕ)), p.1.val / Ω α, p.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have h_norm_sq_bound_9 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h_s0_nonneg : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : norm_from_origin (build_measure ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold build_measure
    have e1 := subadditivity_of_seminorm
      (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal)
        (fun α ω => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G)
    have e2 := subadditivity_of_seminorm (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal)
        (fun α ω => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [norm_smul_nnreal] at e1
    rw [h2] at ha hb
    have eval_rename_sum_inr_eq_aeval_map : (s₀ : ℝ) * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF h_s0_nonneg
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg h_s0_nonneg hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have bounded_rational_projection_from_linear_map := subadditivity_of_seminorm (span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
    (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) (build_measure ST s₀ G)
  linarith

end additive_combinatorics_sieve
