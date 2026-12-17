module
public import Proofs.seminorm_subadditivity_bound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field seminorm_bounds_and_subadditivity

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc approximation_step_frobenius_approximation_convergence (q α) (S α).iterative_join}
  {p : place_type_measure_minkowski_constructions L} {s : σ → ℝ} {cS : ℕ}

def combine_zmod_components (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) (V₀ : product_finite_type → ∀ _ : σ, vec_mod_q w.D (ST.h ^ 2))
    (H : product_finite_type → ∀ _ : σ, vec_mod_q w.D ST.h) (Lt : product_finite_type → ∀ α, vec_mod_q w.D (ST.D α)) :
    product_finite_type → ∀ α, vec_mod_q w.D (ST.D α * ST.h ^ 2) :=
  fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (Lt ω α j).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def build_measure (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) (s₀ : ℝ≥0) (G : product_finite_type → ST.local_data_modular_frame_parameters) : w.W.M.F :=
  (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal)
        (fun α ω => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • kernel_quotient_path_construction w.W G

def compute_threshold_T (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) : ℝ :=
  entropy_growth_bound (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scale_params_2.τ) ST.scale_params_2.T

private theorem witt_vector_coefficient_identity_witt_vector_teichmuller_eval (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) {G : product_finite_type → ST.local_data_modular_frame_parameters} (hG : uniform_random_variable G) :
    (uniform_random_variable fun ω α => (G ω).1 α) ∧
      uniform_random_variable fun ω α => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.local_data_modular_frame_parameters →
      (∀ α, vec_mod_q w.D (ST.exponent_bound α)) × ((∀ α, vec_mod_q w.D (ST.D α * ST.h ^ 2)) × (∀ _ : σ, vec_mod_q w.D ST.h)) :=
    fun p => (p.1, fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, h_shifted_eval⟩ := he
      subst hu h_shifted_eval
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have log_height_division_bound := congrArg (· / ST.D α) e1
        have infimum_related_value := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α j).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α j).val_lt, zero_add] at log_height_division_bound
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α j).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α j).val_lt] at infimum_related_value
        have boolean_component_weight := ZMod.val_injective _ log_height_division_bound
        exact ⟨add_right_cancel boolean_component_weight, ZMod.val_injective _ infimum_related_value⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => funext fun j => (key α j).1)
        (Prod.ext rfl (funext fun α => funext fun j => (key α j).2)))
    · simp only [auxiliary_structure_for_main_construction.local_data_modular_frame_parameters, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
        Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
      ring
  have hf := independent_family_measure.indep_equiv_map hG (Equiv.ofBijective f hfb)
  exact ⟨independent_family_measure.indep_fst hf, independent_family_measure.indep_fst (independent_family_measure.pair_independent_snd hf)⟩

theorem measure_equivalence_and_vanishing (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) (s₀ : ℝ≥0) :
    Eqv (build_measure ST s₀) ∧ ∀ G : product_finite_type → ST.local_data_modular_frame_parameters, uniform_random_variable G → is_nonpositive_on_special_set (build_measure ST s₀ G) ∧ stabilizer_of_coloring G (build_measure ST s₀ G) := by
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
    have hC := w.tomasking_structure.toExt.norm_add_nonneg_smul
    refine ⟨?_, ?_⟩
    · unfold build_measure
      exact hC.2.1 _ _ (hC.2.1 _ _ (main_construction_data_additive_combinatorics_sieve.operator_sum_in_cone w _ _ hu) (main_construction_data_additive_combinatorics_sieve.operator_sum_in_cone w _ _ hy))
        (hC.2.2 _ _ (loc_implies_of_construction hG.1))
    · unfold build_measure
      have h1 : stabilizer_of_coloring G (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (main_construction_data_additive_combinatorics_sieve.weighted_combination_independent w ST.torsion_character_quotient_representation _ hu).mono fun ω ω' h => by simp only [h]
      have h2 : stabilizer_of_coloring G (w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) fun α ω =>
          combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (main_construction_data_additive_combinatorics_sieve.weighted_combination_independent w ST.is_special_element_def _ hy).mono fun ω ω' h => by funext α j; simp only [combine_zmod_components, h]
      have h3 : stabilizer_of_coloring G (s₀ • kernel_quotient_path_construction w.W G) := (fixed_set_of_cocycle_nonempty_closed G).1.smul _ _ (W_Z_satisfies_predicate hG.1)
      exact (fixed_set_of_cocycle_nonempty_closed G).1.box _ ((fixed_set_of_cocycle_nonempty_closed G).1.box _ h1 _ h2) _ h3

theorem bound_J_X_norm (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (hX : uniform_random_variable fun ω α => X α ω) :
    norm_from_origin (w.multi_sieve_apply J X) ≤ 3 * sc.T := by
  have hI : mutually_independent X := (indep_pi_iff.mp hX).2
  have hc : ∀ α, is_nonpositive_on_special_set ((J α).Y (X α)) ∧ stabilizer_of_coloring (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).apply_satisfies (X α) ((indep_pi_iff.mp hX).1 α), (J α).fix (X α) ((indep_pi_iff.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := block_2 (h := w.tomasking_structure) hI hc hc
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

theorem bound_two_weighted_sums (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T)
    (U : ∀ α, product_finite_type → vec_mod_q w.D (ST.exponent_bound α)) (hU : uniform_random_variable fun ω α => U α ω)
    (Y : ∀ α, product_finite_type → vec_mod_q w.D (ST.D α * ST.h ^ 2)) (hY : uniform_random_variable fun ω α => Y α ω) :
    norm_from_origin (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      norm_from_origin (w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.beta_pos_x
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hqz : ∀ α, Real.log (q α) ≤ z := fun α =>
    trivial_inequality_from_cardinality w (by linarith [log_q_at_least_one ST α]) (hq α)
  have hg : ∀ α (k : ℕ), weighted_integral_sum_additive_combinatorics_sieve ST.scale_params_2.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.scale_params_2.e * ST.scale_params_2.T ≤ 2 * z :=
    fun α k => (growth_bound_for ST hf hs0 α k).trans (by linarith [hqz α])
  exact ⟨bound_weighted_zmod_sum w ST.torsion_character_quotient_representation hs' (fun α => hg α 0) U hU, bound_weighted_zmod_sum w ST.is_special_element_def hs' (fun α => hg α 1) Y hY⟩

theorem norm_bound_ten_times_sqrt (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (𝔫 : Ideal (𝓞 L)) (Ω : σ → ℕ) (witt_map_in_graded_ideal : ∀ α, 1 ≤ Ω α) {theta_value : σ → Type} [∀ α, Fintype (theta_value α)]
    [∀ α, Nonempty (theta_value α)] [∀ α, DecidableEq (theta_value α)] (boolean_component_weight : ∀ α, Real.log (Fintype.card (theta_value α)) ≤ z)
    (X : product_finite_type → ∀ α, vec_mod_q w.D (q α)) (Rx : product_finite_type → ∀ α, theta_value α) (G : product_finite_type → ST.local_data_modular_frame_parameters)
    (hU : uniform_random_variable (shifted_pair (shifted_pair X Rx) G)) :
    norm_from_origin ((span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • kernel_quotient_path_construction w.W
                       (fun ω => (Ideal.Quotient.mk 𝔫 (w.twisted_module_map approximation_step_frobenius_approximation_convergence (fun o => X o α) ω), quotient_by_omega (Ω α) (X ω α), Rx ω α))) ⊞₂
                     build_measure ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      norm_from_origin (build_measure ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : uniform_random_variable G := independent_family_measure.pair_independent_snd hU
  have hXR : uniform_random_variable (shifted_pair X Rx) := independent_family_measure.indep_fst hU
  obtain ⟨hu, hy⟩ := witt_vector_coefficient_identity_witt_vector_teichmuller_eval ST hG
  obtain ⟨ha, hb⟩ := bound_two_weighted_sums ST h_remaining_16 hf hP hσ hs hs₀ hspec_applied hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := bound_to_norm ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB : norm_from_origin (span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • kernel_quotient_path_construction w.W
      (fun ω => (Ideal.Quotient.mk 𝔫 (w.twisted_module_map approximation_step_frobenius_approximation_convergence (fun o => X o α) ω), quotient_by_omega (Ω α) (X ω α), Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) :=
    bound_scaled_to_sum w hq boolean_component_weight hs'
      (fun α pr => (Ideal.Quotient.mk 𝔫 (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) pr.1), quotient_by_omega (Ω α) pr.1, pr.2)) X Rx hXR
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
      (s₀ • kernel_quotient_path_construction w.W G)
    have e2 := subadditivity_of_seminorm (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal)
        (fun α ω => combine_zmod_components ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [norm_smul_nnreal] at e1
    rw [h2] at ha hb
    have eval_rename_sum_inr_eq_aeval_map : (s₀ : ℝ) * norm_from_origin (kernel_quotient_path_construction w.W G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF h_s0_nonneg
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg h_s0_nonneg hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have bounded_rational_projection_from_linear_map := subadditivity_of_seminorm (span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • kernel_quotient_path_construction w.W
    (fun ω => (Ideal.Quotient.mk 𝔫 (w.twisted_module_map approximation_step_frobenius_approximation_convergence (fun o => X o α) ω), quotient_by_omega (Ω α) (X ω α), Rx ω α)))
    (build_measure ST s₀ G)
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
