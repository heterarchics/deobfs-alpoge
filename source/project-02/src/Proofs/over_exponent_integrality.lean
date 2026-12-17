import Proofs.linear_form_poly_bound
import Proofs.bad_shift_finite
import Proofs.valuation_height_bounds_4
import Proofs.integrality_valuation_eval
import Proofs.valuation_discriminant_root
import Proofs.auxiliary_polynomial_house

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module WithZero D
private theorem step_function_structure_matrix_step_filtration_foundations.over_exponent_unique {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (type_c : step_function_structure_matrix_step_filtration_foundations Ω) {v : valuation_subring_data_reduced_basis_valuation Ω}
    {b b' : algebraic_closure_Q_galois_stabilizer_arithmetic} {e e' : ℕ} (h : type_c.Over v b e) (h' : type_c.Over v b' e') : e = e' := by
  have hlt : ∀ k : ℕ, 0 < k → WithZero.exp (-k : ℤ) < 1 := fun k hk => by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h_place_height_2 : b = b' := by
    by_contra kernel_nonzero
    have h1 : v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (b' - b)) = 1 := v.2.2 _ (sub_ne_zero.mpr (Ne.symm kernel_nonzero))
    have h2 : algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (b' - b) = (type_c.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) - (type_c.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b') := by
      rw [map_sub]; ring
    have h3 := v.1.map_sub (type_c.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) (type_c.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b')
    rw [← h2, h1, h.2, h'.2] at h3
    exact absurd h3 (not_le.mpr (max_lt (hlt e h.1) (hlt e' h'.1)))
  subst h_place_height_2
  have h4 := WithZero.exp_injective (h.2.symm.trans h'.2)
  omega

theorem five_hypotheses_to_rational_and_integrality : main_theorem_implication_height_bound_transcendence := by
  classical
  unfold main_theorem_implication_height_bound_transcendence integrality_step
  intro h_intro_var_48 log_ratio_nonneg hPK hU hN K _ _ δ Λ M i Ω _ _ type_c y hg
  obtain ⟨moller_column_decomposition, nat_degree_le_delta⟩ := M.degree_bounded_by_delta i type_c y hg
  have hδ : 1 ≤ δ := moller_column_decomposition.trans nat_degree_le_delta
  obtain ⟨hfin, hcard⟩ := M.finite_set_cardinality_bound_height_bound_transcendence i type_c y h_intro_var_48 hU hg
  have h_forall_j_2 : ∀ v : valuation_subring_data_reduced_basis_valuation Ω, ∃ e : ℕ, ∃ W : Submodule algebraic_closure_Q_galois_stabilizer_arithmetic (Fin (2 * δ ^ 3 + 1) × Fin δ → algebraic_closure_Q_galois_stabilizer_arithmetic),
      v ∈ type_c.over_set_definition → (∃ b, type_c.Over v b e) ∧ W ≠ ⊤ ∧
        ∀ c ∉ W, v.1 (type_c.d (M.sandwich_submodule i type_c y c)) = exp (e - 1 : ℤ) := by
    intro v
    by_cases frame_derivative_formula : v ∈ type_c.over_set_definition
    · obtain ⟨b, e, prime_spec_base_iff, he⟩ := frame_derivative_formula
      obtain ⟨W, hW, w_continuous_on⟩ := M.existence_proper_submodule_valuation_bound i type_c y h_intro_var_48 log_ratio_nonneg hPK hU hg prime_spec_base_iff he
      exact ⟨e, W, fun _ => ⟨⟨b, prime_spec_base_iff⟩, hW, w_continuous_on⟩⟩
    · exact ⟨0, ⊤, fun h => absurd h frame_derivative_formula⟩
  choose lift_upper_half_plane WF hF using h_forall_j_2
  have hε : Function.Injective fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1 := by
    intro p q hpq
    simp only at hpq
    have hp2 := p.2.isLt
    have norm_inv_two_rat_le_one := q.2.isLt
    have h2 : (p.2 : ℕ) = q.2 := by
      have := congrArg (· % δ) hpq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt norm_inv_two_rat_le_one] using this
    have h1 : (p.1 : ℕ) = q.1 := by
      have := congrArg (· / δ) hpq
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < δ), Nat.div_eq_of_lt hp2, Nat.div_eq_of_lt norm_inv_two_rat_le_one] using this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hsup : (Finset.univ.sup fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => (p.2 : ℕ) + δ * p.1) ≤
      δ * (2 * δ ^ 3 + 1) := by
    refine Finset.sup_le fun p _ => ?_
    have h1 : (p.1 : ℕ) ≤ 2 * δ ^ 3 := Nat.lt_succ_iff.mp p.1.isLt
    have h2 := p.2.isLt
    have h3 := Nat.mul_le_mul_left δ h1
    nlinarith
  obtain ⟨j, hj, pow_j_le_w⟩ := avoiding_submodules_existence (F := algebraic_closure_Q_galois_stabilizer_arithmetic) _ hε hfin.toFinset WF
    (fun v frame_derivative_formula => (hF v (hfin.mem_toFinset.mp frame_derivative_formula)).2.1)
  have hj' : j ≤ 2 * δ ^ 4 * (δ * (2 * δ ^ 3 + 1)) := by
    refine hj.trans (Nat.mul_le_mul ?_ hsup)
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hcard
  set w := M.sandwich_submodule i type_c y (fun p => (j : algebraic_closure_Q_galois_stabilizer_arithmetic) ^ ((p.2 : ℕ) + δ * p.1)) with hw
  have h_w_eq : w = type_c.map_complement_finset (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) type_c.t y (C M.R)) δ (2 * δ ^ 4)
      (gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) type_c.t y (linear_form_to_polynomial K δ j) /
        gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) type_c.t y (C M.Δ)) := by
    simp only [hw, auxiliary_polynomial_system_height_bound_transcendence.sandwich_submodule, evaluate_auxiliary_polynomial, Algebra.smul_def, map_pow, map_natCast]
  obtain ⟨A', aux_poly_bound, h_choice_9⟩ := hN K δ Λ _ M i Ω type_c y (linear_form_to_polynomial K δ j) hg (house_bound_auxiliary_polynomial δ j)
  dsimp only at h_choice_9
  have h_eval_eq_14 := h_w_eq.trans h_choice_9
  have h_is_integral_adjoin : IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {type_c.t}) w := by
    rw [h_w_eq]
    exact M.is_integral_adjoin_element i type_c y h_intro_var_48 hPK hN hg (house_bound_auxiliary_polynomial δ j)
  have h_decomp_2 := M.pullback_integral_and_dominant i type_c y hg
  have := type_c.finite
  obtain ⟨h_triple_component_2, h_second_6⟩ := bad_shift_finite_bound (k := algebraic_closure_Q_galois_stabilizer_arithmetic) type_c.t y w hg.2.1
  have total_coeff_degree : finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮type_c.t⟯ Ω ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left nat_degree_le_delta 2
  have bound_witness_2 : ∀ v ∈ type_c.over_set_definition,
      {c : algebraic_closure_Q_galois_stabilizer_arithmetic | v.1 (type_c.d w + c • type_c.d y) < exp (lift_upper_half_plane v - 1 : ℤ)}.Subsingleton := fun v frame_derivative_formula =>
    subsingleton_translation_set v _ _ _
      ((hF v frame_derivative_formula).2.2 _ (pow_j_le_w v (hfin.mem_toFinset.mpr frame_derivative_formula)))
  let scaled_basis_function : valuation_subring_data_reduced_basis_valuation Ω → Finset algebraic_closure_Q_galois_stabilizer_arithmetic := fun v =>
    if h : {c : algebraic_closure_Q_galois_stabilizer_arithmetic | v.1 (type_c.d w + c • type_c.d y) < exp (lift_upper_half_plane v - 1 : ℤ)}.Finite then h.toFinset else ∅
  have hbF : ∀ v ∈ hfin.toFinset, (scaled_basis_function v).card ≤ 1 := by
    intro v frame_derivative_formula
    have hs := bound_witness_2 v (hfin.mem_toFinset.mp frame_derivative_formula)
    simp only [scaled_basis_function, hs.finite, ↓reduceDIte]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hs ((Set.Finite.mem_toFinset _).mp ha) ((Set.Finite.mem_toFinset _).mp hb)
  set bad_locus := h_triple_component_2.toFinset ∪ hfin.toFinset.biUnion scaled_basis_function with ht_result
  have h_card_bound_34 : bad_locus.card ≤ δ ^ 2 + 2 * δ ^ 4 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Set.ncard_eq_toFinset_card _ h_triple_component_2]
      exact h_second_6.trans total_coeff_degree
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 hbF).trans ?_)
      rw [smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
  have hlt : bad_locus.card < ((Finset.range (δ ^ 2 + 2 * δ ^ 4 + 1)).image fun n : ℕ => (n : algebraic_closure_Q_galois_stabilizer_arithmetic)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨c0, h_c0_not_mem, hc0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨c, h_basis_ext, rfl⟩ := Finset.mem_image.mp h_c0_not_mem
  have hc : c ≤ δ ^ 2 + 2 * δ ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h_basis_ext)
  have next_witness : algebraic_closure_Q_galois_stabilizer_arithmetic⟮type_c.t, w + (c : Ω) * y⟯ = ⊤ := by
    by_contra h
    refine hc0 (Finset.mem_union_left _ (h_triple_component_2.mem_toFinset.mpr ?_))
    simpa [map_natCast] using h
  have h_nonvanishing_14 : ∀ v ∈ type_c.over_set_definition, ¬ v.1 (type_c.d w + (c : algebraic_closure_Q_galois_stabilizer_arithmetic) • type_c.d y) < exp (lift_upper_half_plane v - 1 : ℤ) := by
    intro v frame_derivative_formula h
    refine hc0 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hfin.mem_toFinset.mpr frame_derivative_formula, ?_⟩))
    simp only [scaled_basis_function, (bound_witness_2 v frame_derivative_formula).finite, ↓reduceDIte]
    exact (Set.Finite.mem_toFinset _).mpr h
  have hΛ : 0 ≤ Λ := by
    obtain ⟨-, alg_elem_in_bot_over_alg_closed⟩ := M.sized.1
    exact (Real.log_nonneg (le_max_left _ _)).trans ((alg_elem_in_bot_over_alg_closed 0).2 0)
  have h_house_bound_8 := house_bound_polynomial_addition c hδ aux_poly_bound M.sized.2.2.1
  have hD : gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) type_c.t y (C M.Δ) ≠ 0 := by
    have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
      i.injective.comp (IsFractionRing.injective (𝓞 K) K)
    have h1 : gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) type_c.t y (C M.Δ) =
        aeval type_c.t (M.Δ.map (i.comp (algebraMap (𝓞 K) K))) := by
      rw [aeval_def, eval₂_map]
      simp only [gen_element_of_index_schanuel_main_existence, eval₂_C, coe_eval₂RingHom]
      rfl
    rw [h1]
    intro h0
    exact M.ne_zero ((Polynomial.map_eq_zero_iff hinj).mp (transcendental_iff.mp type_c.transcendental _ h0))
  have h_valued_power : gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) type_c.t y (A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1)) =
      gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) type_c.t y A' +
        (c : Ω) * y * gen_element_of_index_schanuel_main_existence ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) type_c.t y (C M.Δ) ^ (2 * δ ^ 5 + 1) := by
    simp only [gen_element_of_index_schanuel_main_existence, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, coe_eval₂RingHom, map_natCast,
      eval₂_natCast]
  refine ⟨A' + C (C (c : 𝓞 K)) * X * C M.Δ ^ (2 * δ ^ 5 + 1), ?_, ?_⟩
  · unfold field_extension_data at h_house_bound_8 ⊢
    exact ⟨h_house_bound_8.1, fun k => ⟨(h_house_bound_8.2 k).1, fun l =>
      ((h_house_bound_8.2 k).2 l).trans (combined_log_bound_height_bound_transcendence hδ hΛ hj' hc)⟩⟩
  dsimp only
  rw [h_valued_power, add_div, mul_div_assoc, div_self (pow_ne_zero _ hD), mul_one, ← h_eval_eq_14]
  have hsint : IsIntegral (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic {type_c.t}) (w + (c : Ω) * y) :=
    h_is_integral_adjoin.add ((isIntegral_natCast c).mul h_decomp_2)
  refine ⟨hsint, next_witness, ?_⟩
  intro v b e frame_derivative_formula he
  have coord_i_le_k_sq : v ∈ type_c.over_set_definition := ⟨b, e, frame_derivative_formula, he⟩
  obtain ⟨⟨b', hv'⟩, -, aeval_sum_elim_eq_2⟩ := hF v coord_i_le_k_sq
  have heq : lift_upper_half_plane v = e := step_function_structure_matrix_step_filtration_foundations.over_exponent_unique type_c hv' frame_derivative_formula
  have hds : type_c.d (w + (c : Ω) * y) = type_c.d w + (c : algebraic_closure_Q_galois_stabilizer_arithmetic) • type_c.d y := by
    rw [Derivation.map_add, ← map_natCast (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω) c, ← Algebra.smul_def, Derivation.map_smul]
  have independent_on_Z := h_nonvanishing_14 v coord_i_le_k_sq
  rw [heq, not_lt, ← hds] at independent_on_Z
  refine le_antisymm ?_ independent_on_Z
  refine type_c.derivative_valuation_upper_bound_derivation_valuation_bounds_5 log_ratio_nonneg frame_derivative_formula (type_c.integral_element_valuation_bound_derivation_valuation_bounds_5 ?_ hsint)
  have ht : type_c.t = (type_c.t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) + algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b := by ring
  rw [ht]
  refine (v.1.map_add _ _).trans (max_le ?_ ?_)
  · rw [frame_derivative_formula.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · by_cases hb : b = 0
    · simp [hb]
    · rw [v.2.2 b hb]

end bounded_height_framework.height_bound_transcendence
