module
public import Proofs.diophantine_approximation_stability
public import Proofs.smoothed_dist_bounds
public import Proofs.operator_norm_and_concentration
public import Proofs.zmod_covering_preservation
public import Proofs.pairing_congruence_lemmas
public import Proofs.zmod_crt_surjectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.negation_lifting_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.sieve_data_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem basis_negation_lifting {D O : Type} [Fintype D] [CommRing O] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : D → ZMod q) (hx : ∀ j, x j ≠ 0) :
    lift_vec_to_O b (-x) = -lift_vec_to_O b x + ∑ j, (q : ℤ) • b j := by
  simp only [additive_combinatorics_sieve.Field.lift_vec_to_O]
  have h : ∀ j, (((-x) j).val : ℤ) = (q : ℤ) - ((x j).val : ℤ) := by
    intro j
    have boolean_component_weight : ((-x) j).val = q - (x j).val := by
      rw [Pi.neg_apply]
      haveI : NeZero (x j) := ⟨hx j⟩
      exact ZMod.val_neg_of_ne_zero (x j)
    rw [boolean_component_weight, Nat.cast_sub (ZMod.val_le (x j))]
  simp only [h, sub_smul, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
theorem negation_distance_bound {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ} (R : sieve_data_structure_spectral_character_approximation w sc c B)
    {m q : ℕ} [NeZero q] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) (hz : probability_x (fun o => ∃ j, X o j = 0) ≤ sc.τ / 8) :
    dist (R.sieve_map_definition a q (fun o => -X o)) (R.sieve_map_definition a q X) ≤ sc.e * sc.T ^ 2 := by
  have hXZ : uniform_random_variable (shifted_pair X (fun _ : product_finite_type => ())) :=
    independent_family_measure.indep_equiv_map hX (Equiv.prodPUnit (vec_mod_q w.D q)).symm
  have hX' : uniform_random_variable (fun o => -X o) := independent_family_measure.indep_equiv_map hX (Equiv.neg (vec_mod_q w.D q))
  have hU : uniform_random_variable (fun _ : product_finite_type => ()) := independent_family_measure.pair_independent_snd hXZ
  have hH : H (fun _ : product_finite_type => ()) ≤ sc.T ^ 2 := by
    rw [uniform_random_variable.H hU]; simp only [Fintype.card_unit, Nat.cast_one, Real.log_one]; positivity
  have hpr : probability_x (fun o => w.twisted_module_map 1 (fun o => -X o) o ≠ (-1 : 𝓞 L) * w.twisted_module_map 1 X o +
      ∑ j, (q : ℤ) • w.basis_poly_term 1 j) ≤ sc.τ / 8 := by
    refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event ?_) hz
    intro o ho
    by_contra kernel_nonzero_2
    push Not at kernel_nonzero_2
    apply ho
    change additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (-X o) = -1 * additive_combinatorics_sieve.Field.lift_vec_to_O (w.basis_poly_term 1) (X o) + ∑ j, (q : ℤ) • w.basis_poly_term 1 j
    rw [basis_negation_lifting (w.basis_poly_term 1) (X o) kernel_nonzero_2, neg_one_mul]
  have h := R.dist_bound_with_local_map hc ha hq hq hXZ hX' hH (-1) (Or.inr (Or.inl rfl))
    (fun _ : Unit => ∑ j, (q : ℤ) • w.basis_poly_term 1 j) hpr
  simpa only [W_const_eq_zero, op_zero_right] using h

theorem existence_of_good_parameter_negation_lifting_invariance : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ (e : ℕ) (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)),
    uniform_random_variable X → probability_x (fun o => ∃ j, X o j = 0) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e X hX => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.beta_T_bounds.1
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hcR
  have h_ball_bound_3 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_bound_122
  have corollary_Q : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) term_rcuemq
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    simp only [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.lower_bound_on_M
    have house_pow_le_pow_house := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have one_point_weighted_sum_probabilistic_independence_bounds : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_b_in_t1 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_bound_plus_kappa : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have alg_indep_result : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ corollary_Q.le
    rwa [inv_mul_cancel₀ corollary_Q.ne'] at this
  have hPe : 1 ≤ E.P ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have h_upsilon_sq_bound : (E.Υ : ℝ) ^ 2 ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_left _ hPe
    exact_mod_cast this
  have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
  have norm_inv_two_rat_le_one : 2 ≤ E.P ^ e * E.Υ ^ 2 := by
    have h4 : (100 : ℝ) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 4]
    have : (2 : ℝ) ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  haveI : NeZero (1 : ZMod (E.P ^ e * E.Υ ^ 2)) := ⟨fun h => by rw [h, ZMod.val_zero] at house_one_le_one_house_function_and_theta_polynomials; exact absurd house_one_le_one_house_function_and_theta_polynomials (by norm_num)⟩
  have hneg1 : (-1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = E.P ^ e * E.Υ ^ 2 - 1 := by
    rw [ZMod.val_neg_of_ne_zero, house_one_le_one_house_function_and_theta_polynomials]
  have himp : ∀ o, (∃ j, X o j = 0) →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val := by
    rintro o ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, zero_sub, hneg1]
  refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds himp).trans ?_
  refine (additive_combinatorics_sieve.Field.row_op_cone_bound.outer_measure_subadditivity_2 _ _).trans ?_
  have hj : ∀ j, probability_x (fun o => E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val) ≤
      1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    intro j
    have witt_vector_exists : uniform_random_variable (fun o => X o j - 1) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 2)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h1 := uniform_random_variable.comp hX (surjective_add_hom_is_measurable _ hs)
      have h2 := independent_family_measure.indep_equiv_map h1 (Equiv.subRight (1 : ZMod (E.P ^ e * E.Υ ^ 2)))
      convert h2 using 1
      funext o
      rfl
    have := additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.val_lower_bound_measure witt_vector_exists (E.P ^ e * E.Υ ^ 2 - 1)
    rwa [Nat.sub_sub_self (by omega), Nat.cast_one] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_dot_product_pos : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast one_le_upsilon_2
  calc (Fintype.card E.w.D : ℝ) * (1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ))
        ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) (h_bound_plus_kappa.trans h_upsilon_sq_bound)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left alg_indep_result (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

theorem evaluation_of_composite_construction (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hasFDeriv_re_of_hasDerivAt : r ≤ e)
    (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (hU : uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.family_independence (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X)
      (fun ω j => -X ω j) T) := by
  have h0 : uniform_random_variable (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) :=
    independent_family_measure.indep_fst (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU
  have hp := crt_uniqueness_and_surjectivity.surjectivity_preservation E r e X Y H T hasFDeriv_re_of_hasDerivAt h0
  let f : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × (vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → vec_mod_q E.w.D (E.P ^ e))) ≃
      vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → vec_mod_q E.w.D (E.P ^ e)) :=
    { toFun := fun p => (p.2.1, -p.1, p.2.2)
      invFun := fun p => (-p.2.1, p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact option_indexed_families.pairing_congruence_from_componentwise E _ _ T (independent_family_measure.indep_equiv_map hp f)

theorem invariance_under_construction (E : main_structure_spectral_character_approximation L) {r e : ℕ} (hasFDeriv_re_of_hasDerivAt : r ≤ e) (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2))
    (H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (o : product_finite_type) :
    E.lift_to_power r (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) o = E.lift_to_power r (fun ω j => -X ω j) o := by
  have term_zasiob : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt) _
  funext j
  conv_lhs => rw [elliptic_crt_lift.is_zmod_reduction]
  simp only [main_structure_spectral_character_approximation.lift_mod_n]
  rw [option_indexed_families.zmod_val_cast_eq_hom term_zasiob, map_natCast]
  push_cast
  rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end spectral_character_approximation.main_structure_spectral_character_approximation.negation_lifting_invariance

namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem distance_bound_with_parameters : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : bounded_measurable_function L) (b : ι → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
          (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_intro_14⟩ := main_structure_spectral_character_approximation.stability_under_perturbation (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, hz⟩ := negation_lifting_invariance.existence_of_good_parameter_negation_lifting_invariance (L := L)
  obtain ⟨c₃, he⟩ := cone_foldr_summability.inverse_power_dominates_error (L := L) (k + 1)
  refine ⟨k', max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ hasFDeriv_re_of_hasDerivAt _ hF0 h_bound_29 _ h_approx_cond_3
    h_norm_bound_9 r_nonneg hR1 hRb hS alg_dep_matroid_closure hU => ?_⟩
  have hc : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_param_size_2 : E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, h_approx_cond_3.2.2.2.2⟩
  have hS2 : E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) := option_indexed_families.power_intermediate E hS alg_dep_matroid_closure
  have hJ1 := option_indexed_families.pairing_congruence_via_swap E hasFDeriv_re_of_hasDerivAt X Y H H' T hU
  have hJ2 := negation_lifting_invariance.evaluation_of_composite_construction E hasFDeriv_re_of_hasDerivAt X Y H H' T hU
  have h_param_bounds : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (option_indexed_families.option_option_indexed_element s₁ s₀ b i)
      (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_approx_cond_3
    · exact h_param_size_2
    · exact h_norm_bound_9 z
  have h_param_size_bounds_4 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (option_indexed_families.option_option_indexed_element s₁ s₀ b i)
      (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_approx_cond_3
    · exact h_bound_29
    · exact h_norm_bound_9 z
  have h1 : dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.sieve_map_definition s₀ _ (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
      (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.sieve_map_definition s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [option_indexed_families.multiset_join_associativity E m s₁ s₀ b _ _ _ _ _ T h_param_bounds hJ1, option_indexed_families.multiset_join_associativity E m s₁ s₀ b _ _ _ _ _ T h_param_size_bounds_4 hJ2]
    refine h_intro_14 E (hE.mono (by omega)) m r _ _ _ _ _ (option_indexed_families.card_D_le_S E hcard) h_param_bounds h_param_size_bounds_4 ?_ ?_ ?_ hJ1 hJ2 ?_
    · rintro (_ | _ | z)
      · exact hR1
      · exact r_nonneg
      · exact hRb z
    · rintro (_ | _ | z)
      · exact alg_dep_matroid_closure
      · exact alg_dep_matroid_closure
      · exact hS
    · rintro (_ | _ | z)
      · exact alg_dep_matroid_closure
      · exact hS2
      · exact hS
    · intro i
      have hτ : 0 < E.sc.τ := E.sc.tau_positive_2
      have h0 : ∀ o, E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e)
          (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
          E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o := by
        intro o
        rcases i with _ | _ | z
        · rfl
        · exact negation_lifting_invariance.invariance_under_construction E hasFDeriv_re_of_hasDerivAt X H' o
        · rfl
      have k_nonneg : (fun o => E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e)
          (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
          E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o) = fun _ => False := by
        funext o
        simp only [h0 o, ne_eq, not_true_eq_false]
      rw [k_nonneg]
      simp only [probability_x, Set.ofPred_false, measureReal_empty]
      linarith
  have hX : uniform_random_variable X := independent_family_measure.indep_fst (independent_family_measure.indep_fst
    (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU)
  have hn := negation_lifting_invariance.negation_distance_bound E.ℛ hc (option_indexed_families.energy_form_bound E h_bound_29) h_bound_29.2.2.2.2 hX
    (hz E (hE.mono (by omega)) e X hX)
  have h2 : dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.sieve_map_definition s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
      (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _).trans ?_
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hn
  have h3 := he E (hE.mono (by omega))
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hfin : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hu : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    have hzi : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    nlinarith
  linarith [dist_triangle
    (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.sieve_map_definition s₀ _ (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
    (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.sieve_map_definition s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
    (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.sieve_map_definition s₀ _ X ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))]

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2

end
