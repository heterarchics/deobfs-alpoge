module
public import Proofs.good_section_reindex_nonzero
public import Proofs.covering_contraction
public import Proofs.independent_family_props
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

namespace crt_bijectivity

theorem bijective_crt_decomposition (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0]
    [NeZero M] [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : vec_mod_q D q => (middle_component_mod_M m0 M x, split_high_low m0 M v x)) := by
  subst hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have sym_implies : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => Nat.div_lt_of_lt_mul (Nat.mod_lt a sym_implies)
  have hc : ∀ z : ZMod (m0 * M * v), z.val / (m0 * M) < v := fun z => Nat.div_lt_of_lt_mul (ZMod.val_lt z)
  have key : ∀ a : ℕ, a = m0 * M * (a / (m0 * M)) + (m0 * (a % (m0 * M) / m0) + a % m0) := by
    intro a
    have h1 := Nat.div_add_mod a (m0 * M)
    have h2 := Nat.div_add_mod (a % (m0 * M)) m0
    rw [Nat.mod_mul_right_mod] at h2
    linarith
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    have e1 := congrFun (congrArg Prod.fst h) j
    have e2 := congrFun (congrArg (fun r => r.2.1) h) j
    have eval_rename_sum_inr_eq_aeval_map := congrFun (congrArg (fun r => r.2.2) h) j
    simp only [middle_component_mod_M, split_high_low] at e1 e2 eval_rename_sum_inr_eq_aeval_map
    rw [ZMod.natCast_eq_natCast_iff'] at e1 e2 eval_rename_sum_inr_eq_aeval_map
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    apply ZMod.val_injective
    rw [key (x j).val, key (y j).val, e1, e2, eval_rename_sum_inr_eq_aeval_map]
  · simp only [vec_mod_q, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    ring

end crt_bijectivity

namespace field_section_construction

open Classical in
theorem main_large_establishment (h_aux_construction_prop : auxiliary_construction_property_field_galois_approximation L) :
    ∃ mod_Mprime_lift : ℕ, ∀ {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ}
      [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2] [NeZero w.m0] (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2), mod_Mprime_lift ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : sieve_parameter_context, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.scale_params_2.T → w.full_approximation_property_field_sieve_construction mod_Mprime_lift s D.g →
    ∀ (J : ∀ α, w.valuation_lifting s (D.M α) (fun τ' => (combine_valuations D.σ (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)) ((D.amf_construction α).truncated_function_extension (D.iA α)) τ').iterative_join)) (X : κ × Fin D.N → product_finite_type → vec_mod_q w.D rho_image_in_ball_2), uniform_random_variable (fun o i => X i o) →
    ∃ (tiling_type : Type) (_ : Fintype tiling_type) (Z : product_finite_type → tiling_type) (type_e : w.W.M.F),
      uniform_random_variable (fun o => ((fun i => X i o), Z o)) ∧ uniform_random_variable (fun o i => (reindex_X_x D X i o, D.residue_map_algebraic_independence_transformed_family X i o)) ∧
      Indep (fun o i => (reindex_X_x D X i o, D.residue_map_algebraic_independence_transformed_family X i o)) Z ∧
      is_nonpositive_on_special_set type_e ∧ type_e.step_mean = 0 ∧ stabilizer_of_coloring Z type_e ∧ norm_from_origin type_e ≤ D.scale_params_2.T ^ 4 ∧
      (∀ c', mod_Mprime_lift ≤ c' → w.approximation_sequence type_e (D.scale_params_2.T ^ c') (D.g.β * D.scale_params_2.T ^ c') (D.scale_params_2.T ^ 20)⁻¹) ∧
      ∀ p ∈ D.Ps, (w.pair_equiv_fin_mul p).b ((w.product_over_indexed_galois_families (fun i : κ × Fin D.N => J i.1) (reindex_X_x D X) ⊞₂ type_e) ⊞₂ kernel_quotient_path_construction w.W (fun o i => D.residue_map_algebraic_independence_transformed_family X i o)) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.ne_pair_subtype i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.scale_params_2.T := by
  obtain ⟨cc, hcap⟩ := h_aux_construction_prop
  refine ⟨cc, ?_⟩
  intro w c c₁ k κ _ _ bounding_function_computation_height_and_lattice_definitions _ rho_image_in_ball_2 _ _ D h_witness_62 hk hc s hsn hsY h_mul_le_26 sieve_card_bound J X hX
  have h_sc_lower_bound : 100 ≤ D.sc.T := D.sc.sc_T_lower_bound
  have valuation_subring_integral : 0 ≤ D.sc.T := by linarith
  have analytic_approx : 1 ≤ D.sc.T := by linarith
  have transition_matrix_existence : k ≠ 0 := by omega
  have h_boundary_result : s.T = D.sc.T ^ k := h_mul_le_26.trans D.scaled_config_compat.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := by rw [h_boundary_result]; exact le_self_pow₀ analytic_approx transition_matrix_existence
  have one_le_st : 1 ≤ s.T := analytic_approx.trans hTs
  have beta_ne_zero : 0 < D.g.β := D.g.beta_pos_x
  have one_le_exp_beta : 1 ≤ D.g.β := (one_le_pow₀ analytic_approx).trans D.beta_T_bounds.1.2.2.2.1
  have hη : s.T⁻¹ ≤ D.g.η := (inv_anti₀ (by linarith) hTs).trans D.eta_lower_bound_2
  have log_height_nonneg : 0 ≤ D.sc.Y := by
    obtain ⟨P, hP⟩ : D.sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [D.sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    exact (by positivity : (0 : ℝ) ≤ (P : ℝ)).trans (D.sc.scaled_component_has P hP).2
  have hcard : ((Fintype.card (κ × Fin D.N) : ℕ) : ℝ) ≤ s.T := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, h_boundary_result]
    have h1 := D.card_le
    have h2 := D.lattice_norm_exp_bound
    rw [D.inner'.2.2.2.2.1, ← pow_mul] at h2
    have h3 : D.sc.T ^ (20 * c₁) + 1 ≤ D.sc.T * D.sc.T ^ (20 * c₁) := by
      have := one_le_pow₀ analytic_approx (n := 20 * c₁)
      nlinarith
    calc (Fintype.card κ : ℝ) * D.N ≤ D.sc.T * (D.sc.T * D.sc.T ^ (20 * c₁)) :=
          mul_le_mul h1 (h2.trans h3) (Nat.cast_nonneg _) valuation_subring_integral
      _ = D.sc.T ^ (20 * c₁ + 2) := by ring
      _ ≤ D.sc.T ^ k := pow_le_pow_right₀ analytic_approx hk
  have h_flat_bound : ∀ a : κ × Fin D.N, D.iA a.1 ≤ D.exponential_map_definition a.1 ∧ D.exponential_map_definition a.1 ≤ D.g.K :=
    fun a => ⟨(D.tiles a.1).2.1, (D.tiles a.1).2.2⟩
  have hf : ∀ (a : κ × Fin D.N) i, ((D.amf_construction a.1).truncated_function_extension (D.iA a.1)).f i ≤ s.n := by
    intro a i
    show (if i < D.iA a.1 then (D.amf_construction a.1).min_remainder i else 0) ≤ s.n
    split_ifs
    · rw [hsn]
      unfold flat_sequence.min_remainder
      exact (Nat.sub_le _ _).trans (((D.amf_construction a.1).anti (Nat.zero_le i)).trans (D.construction_degree_le a.1))
    · exact Nat.zero_le _
  have rational_in_zmultiples_implies_zero : ∀ (a : κ × Fin D.N) i, D.iA a.1 ≤ i → ((D.amf_construction a.1).truncated_function_extension (D.iA a.1)).f i = 0 := by
    intro a i h
    show (if i < D.iA a.1 then (D.amf_construction a.1).min_remainder i else 0) = 0
    rw [if_neg (not_lt.mpr h)]
  have hM1 : ∀ α : κ, 1 ≤ (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α := fun α =>
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne (D.M α))
  have hq : ∀ a : κ × Fin D.N, s.Y ^ s.n * (D.g.β * s.T) ^ (cc * (s.n + 1)) ≤ (D.M a.1 : ℝ) := by
    intro a
    rw [hsY, hsn, h_boundary_result]
    have beta_in_t : 1 ≤ D.g.β * D.sc.T := by nlinarith
    have h1 : D.g.β * D.sc.T ^ k ≤ (D.g.β * D.sc.T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta transition_matrix_existence) (pow_nonneg valuation_subring_integral _)
    have exp_nilpotent_intertiner : k * (cc * (D.sc.n + 1)) ≤ c * (D.sc.n + 2) := by
      have h : k * cc ≤ k * c₁ := Nat.mul_le_mul_left _ h_witness_62
      calc k * (cc * (D.sc.n + 1)) = (k * cc) * (D.sc.n + 1) := by ring
        _ ≤ (k * c₁ + 1) * (D.sc.n + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ c * (D.sc.n + 2) := Nat.mul_le_mul hc (by omega)
    have h2 : (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      calc (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ ((D.g.β * D.sc.T) ^ k) ^ (cc * (D.sc.n + 1)) :=
            pow_le_pow_left₀ (mul_nonneg beta_ne_zero.le (pow_nonneg valuation_subring_integral _)) h1 _
        _ = (D.g.β * D.sc.T) ^ (k * (cc * (D.sc.n + 1))) := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_right₀ beta_in_t exp_nilpotent_intertiner
    calc D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1))
        ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg log_height_nonneg _)
      _ ≤ ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := D.h_approx_bound_27
      _ ≤ (((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by
            have := hM1 a.1; rw [h0, mul_zero] at this; omega))
  have hΘ : ∀ a : κ × Fin D.N, Real.log (Fintype.card (D.ne_pair_subtype a.1)) ≤ s.T := by
    intro a
    have h_card_bound_43 : Fintype.card (D.ne_pair_subtype a.1) = (D.v₁ * D.v' a.1 * w.m0) ^ Fintype.card w.D := by
      simp only [large_construction_data.ne_pair_subtype, vec_mod_q, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    have hle : D.v₁ * D.v' a.1 * w.m0 ≤ rho_image_in_ball_2 := by
      calc D.v₁ * D.v' a.1 * w.m0 = D.v₁ * D.v' a.1 * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' a.1 * w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1) := Nat.mul_le_mul_left _ (hM1 a.1)
        _ = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 * D.v₁ * D.v' a.1 := by ring
        _ = bounding_function_computation_height_and_lattice_definitions a.1 * D.v' a.1 := congrArg (· * D.v' a.1) (D.bounding_formula a.1).symm
        _ = rho_image_in_ball_2 := (D.rho_image_in_ball a.1).symm
    have hpos : (0 : ℝ) < ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero (NeZero.ne D.v₁) (NeZero.ne (D.v' a.1))) (NeZero.ne w.m0))
    rw [h_card_bound_43, Nat.cast_pow, Real.log_pow]
    calc (Fintype.card w.D : ℝ) * Real.log ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log rho_image_in_ball_2 :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (Nat.cast_nonneg _)
      _ ≤ D.z := D.card_log_bound_5
      _ ≤ D.sc.T := D.kappa_z_bound
      _ ≤ s.T := hTs
  have hPs : ∀ p ∈ D.Ps, (∀ a : 𝓞 L, p.1.ι (D.σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧ w.supported_by_K_only < ((p.1.P : ℕ) : ℝ) ∧
      (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ s.T ∧
      ∀ a : κ × Fin D.N, 16 * Real.exp (((D.exponential_map_definition a.1 : ℝ) - D.iA a.1) * D.g.η) ≤ (p.1.P : ℕ) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, -⟩ := D.frobenius_condition p hp
    refine ⟨h1, h2, h3.trans hTs, fun a => ?_⟩
    have hpos : 0 < D.g.β * Real.exp (D.iA a.1 * D.g.η) := mul_pos beta_ne_zero (Real.exp_pos _)
    have he : Real.exp (D.exponential_map_definition a.1 * D.g.η) = Real.exp (((D.exponential_map_definition a.1 : ℝ) - D.iA a.1) * D.g.η) *
        Real.exp (D.iA a.1 * D.g.η) := by
      rw [← Real.exp_add]; ring_nf
    have key : 16 * Real.exp (((D.exponential_map_definition a.1 : ℝ) - D.iA a.1) * D.g.η) * (D.g.β * Real.exp (D.iA a.1 * D.g.η)) =
        16 * (D.g.β * Real.exp (D.exponential_map_definition a.1 * D.g.η)) := by
      rw [he]; ring
    exact le_of_mul_le_mul_right (by rw [key]; exact h4 a.1) hpos
  have hs : ∀ (a : κ × Fin D.N) (p : place_type_measure_minkowski_constructions L), 0 ≤ D.s a.1 p ∧ D.s a.1 p ≤ D.g.β * s.T := by
    intro a p
    rcases D.s_bounded a.1 p with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨le_rfl, mul_nonneg beta_ne_zero.le (by linarith)⟩
    · exact ⟨(div_nonneg beta_ne_zero.le valuation_subring_integral).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs beta_ne_zero.le)⟩
  let e : (κ × Fin D.N → vec_mod_q w.D rho_image_in_ball_2) ≃ (∀ i : κ × Fin D.N, vec_mod_q w.D (D.M i.1) × D.ne_pair_subtype i.1) :=
    Equiv.piCongrRight fun i => Equiv.ofBijective _
      (crt_bijectivity.bijective_crt_decomposition w.D w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (q := rho_image_in_ball_2)
        ((D.rho_image_in_ball i.1).trans ((congrArg (· * D.v' i.1) (D.bounding_formula i.1)).trans
          (by simp only [large_construction_data.M, large_construction_data.N₀]; ring))))
  have h_intro_22 : uniform_random_variable (fun o (i : κ × Fin D.N) => (reindex_X_x D X i o, D.residue_map_algebraic_independence_transformed_family X i o)) :=
    independent_family_measure.indep_equiv_map hX e
  obtain ⟨tiling_type, coeff_zero_eq, mul_le_mul_right_2, Z, type_e, hU, shimura_composite_witness, h_intro_var_23, h_red, h_main_goal_2, hb⟩ :=
    hcap w s D.g sieve_card_bound hη D.σ (κ × Fin D.N) hcard (fun i => D.iA i.1) (fun i => D.exponential_map_definition i.1) h_flat_bound
      (fun i => (D.amf_construction i.1).truncated_function_extension (D.iA i.1)) (fun _ _ => rfl) hf rational_in_zmultiples_implies_zero (fun i => D.M i.1) hq
      (fun i => J i.1) (fun i => D.ne_pair_subtype i.1) hΘ (reindex_X_x D X) (D.residue_map_algebraic_independence_transformed_family X) h_intro_22 D.Ps hPs
      (fun i p => D.s i.1 p) hs
  have hUX : uniform_random_variable (fun o => ((fun i => X i o), Z o)) := by
    have h := independent_family_measure.indep_equiv_map hU ((e.symm).prodCongr (Equiv.refl tiling_type))
    have hE : ∀ o, e.symm (fun i => (reindex_X_x D X i o, D.residue_map_algebraic_independence_transformed_family X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using h
  refine ⟨tiling_type, coeff_zero_eq, Z, type_e, hUX, h_intro_22, (indep_pair_iff_probabilistic_independence_bounds_3.mp hU).2.2, shimura_composite_witness, is_nonpositive_on_special_set.step_mean shimura_composite_witness, h_intro_var_23,
    by rw [← h_mul_le_26]; exact h_red, ?_, ?_⟩
  · intro c' hc'
    rw [← h_mul_le_26]
    exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w h_main_goal_2 (pow_le_pow_right₀ one_le_st hc')
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_st hc') beta_ne_zero.le) le_rfl
  · intro p hp
    have hn : (D.ν X).n p = (w.pair_equiv_fin_mul p).base_point (matrix_patch w.W
        (fun (i : κ × Fin D.N) o => (p.1.ι (w.twisted_module_map 1 (reindex_X_x D X i) o), D.residue_map_algebraic_independence_transformed_family X i o))
        (fun i => (D.s i.1 p).toNNReal)) := by
      rw [large_construction_data.ν, mk_finite_support_n_at_prime _ (Finset.mem_union_left _ hp), large_construction_data.place_scaled_matrix, if_pos hp]
      rfl
    rw [hn]
    refine (hb p hp).trans (le_of_eq ?_)
    rw [hsn, h_mul_le_26]
    simp only [Nat.card_eq_fintype_card, mul_assoc]

end field_section_construction
end additive_combinatorics_sieve.Field.field_galois_approximation
