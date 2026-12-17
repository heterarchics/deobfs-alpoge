module
public import Proofs.lattice_search_constructions
public import Proofs.field_theta_lift

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace spectral_character_approximation.lattice_approximation_and_height_bounds.locality_coordinate_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem basis_repr_rounded_val {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : vec_mod_q D q) (i : D) : b.repr (lift_vec_to_O b x) i = ((x i).val : ℤ) := by
  rw [additive_combinatorics_sieve.Field.lift_vec_to_O, b.repr_sum_self]

theorem coordinate_bound_house_field_sieve_coordinate_exceptional_measure (w : main_construction_data_additive_combinatorics_sieve L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ}
    (hu : NumberField.house (u : L) ≤ H) (x : vec_mod_q w.D q) (i : w.D) :
    (|((w.basis_poly_term 1).repr (u * lift_vec_to_O (w.basis_poly_term 1) x) i : ℝ)|) ≤ w.supported_by_K_only ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.entropy_admissible.house
  have hc0 : 0 < w.supported_by_K_only := by
    have h1 := (hHL 1 1).2
    have house_one_le_one_house_function_and_theta_polynomials : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [house_one_le_one_house_function_and_theta_polynomials] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.basis_poly_term 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := lift_vec_to_O (w.basis_poly_term 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.supported_by_K_only * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.basis_poly_term 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, basis_repr_rounded_val]
      have boolean_component_weight : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast boolean_component_weight
    calc ∑ j, (|((w.basis_poly_term 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have h_alg_indep_apply : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.basis_poly_term 1).repr (u * y) i : ℝ)|) ≤ w.supported_by_K_only * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.supported_by_K_only * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.supported_by_K_only * (H * (w.supported_by_K_only * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 h_alg_indep_apply (hu0.trans hu)) hc0.le
    _ = w.supported_by_K_only ^ 2 * Fintype.card w.D * H * q := by ring

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p} (D : lattice_search_data w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)

theorem mod_p_real (v : C) :
    probability_x (fun o => w.twisted_module_map 1 (D.def_height_bounds_and_constructions_4 v) o ≠ w.twisted_module_map 1 D.theta_automorphic_forms.X o + D.ul v * w.twisted_module_map 1 D.Y o) ≤ (sc.T ^ 901)⁻¹ := by
  have hc := D.c_ge_1000
  have hR := D.beta_T_bounds
  have hu := D.house_bound_by_infinite_places_place_valuation_product_bounds v
  set u : 𝓞 L := D.ul v with hu_def
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ Unit)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := D.theta_automorphic_forms.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have weight_sq_le_t : w.supported_by_K_only ^ 2 ≤ sc.T := by
    rcases le_total |w.supported_by_K_only| 1 with h | h
    · have : w.supported_by_K_only ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.supported_by_K_only ^ 2 = |w.supported_by_K_only| ^ 2 := (sq_abs _).symm
        _ ≤ |w.supported_by_K_only| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.supported_by_K_only ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := supported_by_k_3
  set q : ℕ := reindexed_Q (.inr D.theta_automorphic_forms.j) with hq
  set r : ℝ := w.supported_by_K_only ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, basis_repr_max_nat_abs (w.basis_poly_term 1) (u * w.twisted_module_map 1 (D.theta_automorphic_forms.U (.inr D.theta_automorphic_forms.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold basis_repr_max_nat_abs
    refine Finset.sup_le fun i _ => ?_
    have h := coordinate_bound_house_field_sieve_coordinate_exceptional_measure w u hu (D.theta_automorphic_forms.U (.inr D.theta_automorphic_forms.j) o) i
    have h' : (((w.basis_poly_term 1).repr (u * w.twisted_module_map 1 (D.theta_automorphic_forms.U (.inr D.theta_automorphic_forms.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : uniform_random_variable (shifted_pair D.theta_automorphic_forms.X fun o => (D.theta_automorphic_forms.T₀ o, D.theta_automorphic_forms.T₁ o)) := D.theta_automorphic_forms.unit_interval_measure
  have hi : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep D.theta_automorphic_forms.X fun o => u * w.twisted_module_map 1 (D.theta_automorphic_forms.U (.inr D.theta_automorphic_forms.j)) o := by
    refine modular_update_probability.indep_of_measurable_left h.indep_2 fun o o' h_support_finite_8 => ?_
    have h1 : D.theta_automorphic_forms.T₁ o = D.theta_automorphic_forms.T₁ o' := congrArg Prod.snd h_support_finite_8
    have h2 := D.theta_automorphic_forms.measurable_on_inr D.theta_automorphic_forms.j o o' h1
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h2]
  have log_bound_8 := lift_carry_failure_bound (w.basis_poly_term 1) h.fst_2 hi hB
  refine le_trans (le_of_eq ?_) (log_bound_8.trans ?_)
  · rfl
  have hN := D.theta_automorphic_forms.h_galois_bound_4.1
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.supported_by_K_only ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) analytic_approx
      _ = sc.T ^ 65 * q := by ring
  have pow_succ_rewrite : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ analytic_approx) integral_valued_implies_bounded_denominator
  have h_cd_positive : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  rw [div_le_iff₀ h_pos_n, inv_mul_eq_div, le_div_iff₀ h_cd_positive]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end spectral_character_approximation.lattice_approximation_and_height_bounds.locality_coordinate_bounds
