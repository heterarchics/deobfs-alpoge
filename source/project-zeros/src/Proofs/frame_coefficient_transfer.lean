module

public import Proofs.modular_correction_bounds
import Proofs.equidistribution_independence
import Proofs.independence_factorization

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters.Frame

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

variable {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D] (L : local_data_modular_frame_parameters S D)

theorem injective_index_transfer {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : uniform_random_variable Z' := by
  choose g hg using one_point_weighted_sum_probabilistic_independence_bounds.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact modular_pair_constructions.bijective_map_preserves_independent one_point_weighted_sum_probabilistic_independence_bounds ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

theorem l_function_succ_eq_val {i : ℕ} (hi : i < S.r) (ω : product_finite_type) (c : D) : L.local_coefficient (i + 1) ω c = ((L.A ω ⟨i, hi⟩ c).val : ℤ) := by
  unfold local_data_modular_frame_parameters.local_coefficient
  rw [dif_neg (by omega), dif_pos (by omega)]
  rfl

theorem frame_eq_of_V_A_eq {ω ω' : product_finite_type} (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) : L.local_coefficient j ω = L.local_coefficient j ω' := by
  funext c
  simp only [local_data_modular_frame_parameters.local_coefficient, hV, hA]

theorem frame_T_eq_of_V_A_eq {ω ω' : product_finite_type} (h_subset_orbit : L.select_vector ω = L.select_vector ω') (hV : L.V ω = L.V ω') (hA : L.A ω = L.A ω') (j : ℕ) :
    L.T j ω = L.T j ω' := by
  induction j with
  | zero => funext c; simp only [local_data_modular_frame_parameters.T, h_subset_orbit]
  | succ j ih => funext c; simp only [local_data_modular_frame_parameters.T, ih, frame_eq_of_V_A_eq L hV hA j]

theorem frame_mod_eq_of_X_T_eq {i : ℕ} {ω ω' : product_finite_type} (hX : L.X i ω = L.X i ω') (hT : L.T i ω = L.T i ω') (c : D) :
    ((L.local_coefficient i ω c : ℤ) : ZMod (S.N i)) = ((L.local_coefficient i ω' c : ℤ) : ZMod (S.N i)) := by
  have h := congrFun hX c
  simp only [local_data_modular_frame_parameters.X, hT] at h
  push_cast at h
  exact add_right_cancel h

theorem frame_A_eq_of_mod_eq {i : ℕ} (hi : i < S.r) {ω ω' : product_finite_type}
    (h : ∀ c, ((L.local_coefficient (i + 1) ω c : ℤ) : ZMod (S.N (i + 1))) = ((L.local_coefficient (i + 1) ω' c : ℤ) : ZMod (S.N (i + 1)))) :
    L.A ω ⟨i, hi⟩ = L.A ω' ⟨i, hi⟩ := by
  funext c
  have e := h c
  rw [l_function_succ_eq_val L hi, l_function_succ_eq_val L hi] at e
  simpa using e

theorem frame_X_zero_formula (ω : product_finite_type) (c : D) :
    L.X 0 ω c = ((S.Ω * (L.V ω c).val + (L.select_vector ω c).val : ℕ) : ZMod (S.N 0)) := by
  simp [local_data_modular_frame_parameters.X, local_data_modular_frame_parameters.local_coefficient, local_data_modular_frame_parameters.T, prop_to_sign]

theorem frame_X_zero_bounded (ω : product_finite_type) (c : D) : S.Ω * (L.V ω c).val + (L.select_vector ω c).val < S.N 0 := by
  rw [submodule_matrix_relation.S_N_zero_eq_omega]
  have h1 : (L.V ω c).val + 1 ≤ S.max_power_def := ZMod.val_lt (L.V ω c)
  have h2 := ZMod.val_lt (L.select_vector ω c)
  have h3 := Nat.mul_le_mul_left S.Ω h1
  rw [mul_add, mul_one] at h3
  linarith

theorem frame_X_zero_injective {ω ω' : product_finite_type} (h0 : L.X 0 ω = L.X 0 ω') : L.select_vector ω = L.select_vector ω' ∧ L.V ω = L.V ω' := by
  have sym_implies : 0 < S.Ω := Nat.pos_of_ne_zero (NeZero.ne _)
  have key : ∀ c, S.Ω * (L.V ω c).val + (L.select_vector ω c).val = S.Ω * (L.V ω' c).val + (L.select_vector ω' c).val := by
    intro c
    have h := congrFun h0 c
    rw [frame_X_zero_formula, frame_X_zero_formula] at h
    have e := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (frame_X_zero_bounded L ω c),
      Nat.mod_eq_of_lt (frame_X_zero_bounded L ω' c)] at e
  have hVc : ∀ c, (L.V ω c).val = (L.V ω' c).val := fun c => by
    have e := congrArg (· / S.Ω) (key c)
    rwa [Nat.mul_add_div sym_implies, Nat.mul_add_div sym_implies, Nat.div_eq_of_lt (ZMod.val_lt _),
      Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at e
  refine ⟨funext fun c => ZMod.val_injective _ ?_, funext fun c => ZMod.val_injective _ (hVc c)⟩
  have e := key c
  rw [hVc c] at e
  exact Nat.add_left_cancel e

theorem frame_X_all_injective {ω ω' : product_finite_type} (hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω') :
    L.select_vector ω = L.select_vector ω' ∧ L.V ω = L.V ω' ∧ L.A ω = L.A ω' := by
  obtain ⟨h_subset_orbit, hV⟩ := frame_X_zero_injective L (hX 0 (Nat.zero_le _))
  have h_transpose_eq : ∀ i, i ≤ S.r → L.local_coefficient i ω = L.local_coefficient i ω' ∧ L.T i ω = L.T i ω' := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨funext fun c => by simp [local_data_modular_frame_parameters.local_coefficient, hV], funext fun c => by simp [local_data_modular_frame_parameters.T, h_subset_orbit]⟩
    | succ i ih =>
      intro hi
      obtain ⟨ha, ht⟩ := ih (by omega)
      have ht' : L.T (i + 1) ω = L.T (i + 1) ω' := funext fun c => by simp only [local_data_modular_frame_parameters.T, ha, ht]
      refine ⟨funext fun c => ?_, ht'⟩
      have coeff_is_algebraic := frame_A_eq_of_mod_eq L (by omega : i < S.r) (frame_mod_eq_of_X_T_eq L (hX (i + 1) hi) ht')
      rw [l_function_succ_eq_val L (by omega), l_function_succ_eq_val L (by omega), coeff_is_algebraic]
  refine ⟨h_subset_orbit, hV, funext fun k => ?_⟩
  obtain ⟨i, hi⟩ := k
  exact frame_A_eq_of_mod_eq L hi (frame_mod_eq_of_X_T_eq L (hX (i + 1) (by omega)) (h_transpose_eq (i + 1) (by omega)).2)

theorem measurable_split_coordinates (j : ℕ) (hj : j ≤ S.r) :
    uniform_random_variable fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) := by
  have hc : Fintype.card (vec_mod_q D S.Ω × vec_mod_q D S.max_power_def × ((k : Fin S.r) → vec_mod_q D (S.N (k + 1))) ×
      (Fin S.r → vec_mod_q D S.frame_determinant_bounded)) = Fintype.card (((i : Fin j) → vec_mod_q D (S.N i)) ×
      ((i : Fin (S.r + 1 - j)) → vec_mod_q D (S.N (j + i))) × (Fin S.r → vec_mod_q D S.frame_determinant_bounded)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, ZMod.card, Finset.prod_const,
      Finset.card_univ]
    have e1 : ∏ i : Fin j, S.N i ^ Fintype.card D = ∏ i ∈ Finset.range j, S.N i ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N i ^ Fintype.card D) j
    have e2 : ∏ i : Fin (S.r + 1 - j), S.N (j + i) ^ Fintype.card D =
        ∏ i ∈ Finset.range (S.r + 1 - j), S.N (j + i) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (j + i) ^ Fintype.card D) (S.r + 1 - j)
    have eval_rename_sum_inr_eq_aeval_map : ∏ i : Fin S.r, S.N (i + 1) ^ Fintype.card D =
        ∏ i ∈ Finset.range S.r, S.N (i + 1) ^ Fintype.card D :=
      Fin.prod_univ_eq_prod_range (fun i => S.N (i + 1) ^ Fintype.card D) S.r
    have bounded_rational_projection_from_linear_map := Finset.prod_range_add (fun i => S.N i ^ Fintype.card D) j (S.r + 1 - j)
    have bounded_height_and_index_main_implication := Finset.prod_range_succ' (fun i => S.N i ^ Fintype.card D) S.r
    rw [Nat.add_sub_cancel' (by omega : j ≤ S.r + 1)] at bounded_rational_projection_from_linear_map
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, ← mul_assoc (∏ i ∈ Finset.range j, S.N i ^ Fintype.card D), ← bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, submodule_matrix_relation.S_N_zero_eq_omega,
      mul_pow]
    ring
  refine injective_index_transfer L.unit_interval_measure (fun ω ω' => ?_) hc
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h_subset_orbit, hV, hA, hU⟩
    have hX : ∀ k, L.X k ω = L.X k ω' := fun k => funext fun c => by
      simp only [local_data_modular_frame_parameters.X, frame_eq_of_V_A_eq L hV hA, frame_T_eq_of_V_A_eq L h_subset_orbit hV hA]
    refine ⟨funext fun i => funext fun c => ?_, funext fun i => hX _, hU⟩
    simp only [local_data_modular_frame_parameters.X', hX]
  · rintro ⟨h1, h2, hU⟩
    have h_pow_bound_20 : ∀ i, j ≤ i → i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hji hir
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      exact congrFun h2 ⟨d, by omega⟩
    have ideal_restriction_norm_bound : ∀ k, k ≤ j → L.X (j - k) ω = L.X (j - k) ω' := by
      intro k
      induction k with
      | zero => intro _; simpa using h_pow_bound_20 j le_rfl hj
      | succ k ih =>
        intro hk
        have h' := ih (by omega)
        have hxp : L.X' (j - (k + 1)) ω = L.X' (j - (k + 1)) ω' := congrFun h1 ⟨j - (k + 1), by omega⟩
        rw [show j - k = j - (k + 1) + 1 by omega] at h'
        funext c
        have e := congrFun hxp c
        simp only [local_data_modular_frame_parameters.X', h'] at e
        exact add_right_cancel e
    have hX : ∀ i, i ≤ S.r → L.X i ω = L.X i ω' := by
      intro i hi
      by_cases hji : j ≤ i
      · exact h_pow_bound_20 i hji hi
      · have e := ideal_restriction_norm_bound (j - i) (by omega)
        rwa [show j - (j - i) = i by omega] at e
    obtain ⟨h_subset_orbit, hV, hA⟩ := frame_X_all_injective L hX
    exact ⟨h_subset_orbit, hV, hA, hU⟩

end spectral_character_approximation.modular_action_structure.modular_frame_parameters.Frame
