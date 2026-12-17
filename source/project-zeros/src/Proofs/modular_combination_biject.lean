module

public import Proofs.diophantine_approximation_stability
public import Proofs.sum_distance_bounds_2
public import Proofs.equivariant_lattice_pairing
public import Proofs.operator_norm_and_concentration
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mul_add_lt {P r K a b : ℕ} (hP : 0 < P) (hr : r ≤ K) (ha : a < P ^ r) (hb : b < P ^ (K - r)) :
    a + P ^ r * b < P ^ K := by
  have hpos : 0 < P ^ r := pow_pos hP r
  calc a + P ^ r * b < P ^ r + P ^ r * b := by omega
    _ = P ^ r * (b + 1) := by ring
    _ ≤ P ^ r * P ^ (K - r) := Nat.mul_le_mul_left _ hb
    _ = P ^ K := by rw [← pow_add, Nat.add_sub_cancel' hr]

theorem cube_le_ceil_fifth_power (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_iterate_product_bound_2 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (by norm_num)
  exact_mod_cast (hr.trans h_iterate_product_bound_2).trans (Nat.le_ceil _)

theorem is_identity (E : main_structure_spectral_character_approximation L) (r : ℕ) (X : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (o : product_finite_type) : E.lift_to_power r X o = X o :=
  coeff_reduction_divisor (E.w.basis_poly_term 1) (X o)

theorem combine_modular_components (E : main_structure_spectral_character_approximation L) (r : ℕ) {q'' : ℕ} (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r))
    (H : product_finite_type → vec_mod_q E.w.D q'') (N : ℕ) :
    E.lift_mod_n r Ê H N = fun ω j => (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N) := by
  funext ω j
  simp only [main_structure_spectral_character_approximation.lift_mod_n, is_identity]

def zmod_pair_to_top (E : main_structure_spectral_character_approximation L) (r : ℕ) : vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D (E.complement_power r) → vec_mod_q E.w.D E.top :=
  fun x j => (((x.1 j).val + E.P ^ r * (x.2 j).val : ℕ) : ZMod E.top)

theorem val_sum_bounded_by_top (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (a : ZMod (E.P ^ r)) (b : ZMod (E.complement_power r)) :
    a.val + E.P ^ r * b.val < E.top :=
  mul_add_lt E.p.1.P.prop.pos hr a.val_lt b.val_lt

theorem combine_pair_bijective (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) :
    Function.Bijective (zmod_pair_to_top E r) := by
  have hpos : 0 < E.P ^ r := pow_pos E.p.1.P.prop.pos r
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have key : ∀ j, (x j).val = (x' j).val ∧ (y j).val = (y' j).val := by
      intro j
      have h1 := congrArg ZMod.val (congrFun hxy j)
      simp only [zmod_pair_to_top] at h1
      rw [ZMod.val_cast_of_lt (val_sum_bounded_by_top E hr _ _), ZMod.val_cast_of_lt (val_sum_bounded_by_top E hr _ _)] at h1
      have hm := congrArg (· % E.P ^ r) h1
      have hd := congrArg (· / E.P ^ r) h1
      simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (x j).val_lt, Nat.mod_eq_of_lt (x' j).val_lt,
        Nat.div_eq_of_lt (x j).val_lt, Nat.div_eq_of_lt (x' j).val_lt, zero_add] at hm hd
      exact ⟨hm, hd⟩
    refine Prod.ext (funext fun j => ZMod.val_injective _ (key j).1) (funext fun j => ZMod.val_injective _ (key j).2)
  · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    simp only [vec_mod_q, Nat.card_prod, Nat.card_fun, Nat.card_zmod, main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top]
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hr]

theorem measurable_preserved_under_combination (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) {Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)}
    {H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)} (h : uniform_random_variable (fun ω => (Ê ω, H ω))) : uniform_random_variable (E.lift_mod_n r Ê H E.top) := by
  have h1 := independent_family_measure.indep_equiv_map h (Equiv.ofBijective _ (combine_pair_bijective E hr))
  rw [combine_modular_components]
  exact h1

theorem eval_of_combined_decomposition (E : main_structure_spectral_character_approximation L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r))
    (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (o : product_finite_type) :
    E.w.twisted_module_map 1 (E.lift_mod_n r Ê H E.top) o = E.w.twisted_module_map 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H o := by
  rw [combine_modular_components]
  show additive_combinatorics_sieve.Field.lift_vec_to_O _ _ = additive_combinatorics_sieve.Field.lift_vec_to_O _ _ + _ * additive_combinatorics_sieve.Field.lift_vec_to_O _ _
  simp only [additive_combinatorics_sieve.Field.lift_vec_to_O, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_cast_of_lt (val_sum_bounded_by_top E hr _ _)]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem approximation_error_bound_crt_combining_and_approximation_framework : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a : bounded_measurable_function L) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r))
      (A : product_finite_type → vec_mod_q E.w.D E.top), E.parameter_size_constraints_complexity_degree_bounds m a E.top → (r : ℝ) ≤ E.Z ^ 3 →
      uniform_random_variable (fun ω => (Ê ω, H ω)) → uniform_random_variable A →
      probability_x (fun ω => E.w.twisted_module_map 1 A ω ≠ E.w.twisted_module_map 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 H ω) ≤ E.sc.τ / 4 →
      dist (E.eval_S a E.top A) (E.eval_S a E.top (E.lift_mod_n r Ê H E.top)) ≤ (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m r a Ê H A h_good_regime hr h_intro_46 hA hpr
  have h_all_in_k1 := cube_le_ceil_fifth_power E hr
  have hX' := measurable_preserved_under_combination E h_all_in_k1 h_intro_46
  have ha : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  have hq : is_admissible_packing E.w E.sc m E.top := h_good_regime.2.2.2.2
  have hc : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hE.1
  have h_log_height_bound_7 : probability_x (fun o => E.w.twisted_module_map 1 A o ≠ E.w.twisted_module_map 1 (E.lift_mod_n r Ê H E.top) o) ≤ E.sc.τ / 2 := by
    rw [independent_family_measure.probability_congr (B := fun o => E.w.twisted_module_map 1 A o ≠ E.w.twisted_module_map 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) *
      E.w.twisted_module_map 1 H o) fun o => by rw [eval_of_combined_decomposition E h_all_in_k1]]
    linarith [E.sc.tau_positive_2]
  have hd := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_eT_sq E.ℛ hc ha hq hq hA hX' h_log_height_bound_7
  have hT : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have he : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ :=
    E.beta_T_bounds.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hE.1))
  calc dist (E.eval_S a E.top A) (E.eval_S a E.top (E.lift_mod_n r Ê H E.top))
      ≤ dist (E.ℛ.sieve_map_definition a E.top A) (E.ℛ.sieve_map_definition a E.top (E.lift_mod_n r Ê H E.top)) := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _
    _ ≤ E.sc.e * E.sc.T ^ 2 := hd
    _ ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E.sc.T ^ 2)⁻¹ := by field_simp

theorem indep_add_mem : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a : bounded_measurable_function L) (Ê : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (H₁ H₂ : product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      E.parameter_size_constraints_complexity_degree_bounds m a E.top → (r : ℝ) ≤ E.Z ^ 3 → uniform_random_variable (fun ω => (Ê ω, H₁ ω, H₂ ω)) →
      stabilizer_of_coloring (fun ω => (Ê ω, H₁ ω, H₂ ω))
        (E.eval_S a E.top (E.lift_mod_n r Ê H₁ E.top) ⊞₂ E.eval_S a E.top (E.lift_mod_n r Ê H₂ E.top)) := by
  refine ⟨1, ?_⟩
  intro E _ m r a Ê H₁ H₂ h_good_regime hr hU g hg
  have h_all_in_k1 := cube_le_ceil_fifth_power E hr
  have ha : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  have hq : is_admissible_packing E.w E.sc m E.top := h_good_regime.2.2.2.2
  obtain ⟨h_box_reduction, hH, hI⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := Ê) (E' := shifted_pair H₁ H₂)).mp hU
  have h_intro_46 : ∀ {H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)}, measurable_wrt H (shifted_pair H₁ H₂) → uniform_random_variable H →
      uniform_random_variable (fun ω => (Ê ω, H ω)) := fun hf hu =>
    (indep_pair_iff_probabilistic_independence_bounds_3 (E := Ê)).mpr ⟨h_box_reduction, hu, hI.mono (independent_family_measure.indep_self Ê) hf⟩
  have hX₁ := measurable_preserved_under_combination E h_all_in_k1 (h_intro_46 (independent_family_measure.indep_left H₁ H₂) (independent_family_measure.indep_fst hH))
  have hX₂ := measurable_preserved_under_combination E h_all_in_k1 (h_intro_46 (independent_family_measure.indep_right H₁ H₂) (independent_family_measure.pair_independent_snd hH))
  have hcomp : ∀ ω, Ê (g.1.symm ω) = Ê ω ∧ H₁ (g.1.symm ω) = H₁ ω ∧ H₂ (g.1.symm ω) = H₂ ω := by
    intro ω
    have h1 := congrFun hg ω
    simp only [loc_action, Function.comp_apply, Prod.mk.injEq] at h1
    exact h1
  have boolean_component_weight : ∀ {H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)}, (∀ ω, H (g.1.symm ω) = H ω) →
      loc_action g (E.lift_mod_n r Ê H E.top) = E.lift_mod_n r Ê H E.top := by
    intro H h_apply_3
    rw [combine_modular_components]
    funext ω
    simp only [loc_action, Function.comp_apply]
    rw [(hcomp ω).1, h_apply_3 ω]
  have hf₁ := E.ℛ.fix (E.lift_mod_n r Ê H₁ E.top) ha hq hX₁ g (boolean_component_weight fun ω => (hcomp ω).2.1)
  have hf₂ := E.ℛ.fix (E.lift_mod_n r Ê H₂ E.top) ha hq hX₂ g (boolean_component_weight fun ω => (hcomp ω).2.2)
  show g • (E.S.residual_map _ ⊞₂ E.S.residual_map _) = E.S.residual_map _ ⊞₂ E.S.residual_map _
  rw [smul_add_distributive, ← spectral_character_approximation.dense_embedding_data.projection_commutes_with_group_action E.S g, ← spectral_character_approximation.dense_embedding_data.projection_commutes_with_group_action E.S g, hf₁, hf₂]

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework

end
