module
public import Proofs.modular_data_recursive_lift

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace modular_data_structure
variable (L : modular_data_structure)

private def lattice_crt_reconstruct (t : ℤ) (y : ∀ k : ℕ, ZMod (L.modulus_exponent_shifted k)) : ℕ → ℤ
  | 0 => t
  | j + 1 => (((((y (L.n - (j + 1))).val : ℕ) : ℤ) + (L.q₀ : ℤ) * lattice_crt_reconstruct t y j : ℤ) :
      ZMod (L.modulus_exponent_shifted (L.n - (j + 1)))).val

private theorem lattice_eval_equals_reconstruct (top : product_finite_type → ℤ) (ω : product_finite_type) (j : ℕ) :
    L.generic_lift_sequence top j ω = L.lattice_crt_reconstruct (top ω) (fun k => L.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [generic_lift_sequence, lattice_crt_reconstruct, ih, lift_vec_to_O]

private theorem reconstruct_agree_on_prefix (t : ℤ) {y y' : ∀ k : ℕ, ZMod (L.modulus_exponent_shifted k)} {j : ℕ} (hj : j ≤ L.n)
    (h : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m) : L.lattice_crt_reconstruct t y j = L.lattice_crt_reconstruct t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [lattice_crt_reconstruct, ih (by omega) h', h (L.n - (j + 1)) le_rfl (by omega)]

private theorem reconstruct_reverse_step (t : ℤ) (y : ∀ k : ℕ, ZMod (L.modulus_exponent_shifted k)) {k : ℕ} (hk : k < L.n) :
    L.lattice_crt_reconstruct t y (L.n - k) =
      (((((y k).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.lattice_crt_reconstruct t y (L.n - (k + 1)) : ℤ) : ZMod (L.modulus_exponent_shifted k)).val := by
  obtain ⟨j, hj⟩ : ∃ j, L.n - k = j + 1 := ⟨L.n - k - 1, by omega⟩
  have hk' : k = L.n - (j + 1) := by omega
  have hj' : L.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem reconstruct_in_range (t : ℤ) (y : ∀ k : ℕ, ZMod (L.modulus_exponent_shifted k)) {k : ℕ} (hk : k < L.n) :
    0 ≤ L.lattice_crt_reconstruct t y (L.n - k) ∧ L.lattice_crt_reconstruct t y (L.n - k) < L.modulus_exponent_shifted k := by
  rw [L.reconstruct_reverse_step t y hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

private theorem reconstruct_modular_congruence (t : ℤ) (y : ∀ k : ℕ, ZMod (L.modulus_exponent_shifted k)) {k : ℕ} (hk : k < L.n) :
    ((L.lattice_crt_reconstruct t y (L.n - k) : ℤ) : ZMod (L.modulus_exponent_shifted k)) =
      y k + (L.q₀ : ZMod (L.modulus_exponent_shifted k)) * ((L.lattice_crt_reconstruct t y (L.n - (k + 1)) : ℤ) : ZMod (L.modulus_exponent_shifted k)) := by
  rw [L.reconstruct_reverse_step t y hk]
  push_cast
  simp [ZMod.natCast_zmod_val]

private abbrev linear_indep_span : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

private def encode_state_modular_lift_approximations (ω : product_finite_type) : L.linear_indep_span := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.sign_order_encard_bounds j ω, L.polynomial_closure j ω))

private def extend_to_nat (x : (k : Fin L.n) → ZMod (L.modulus_exponent_shifted k)) : ∀ k : ℕ, ZMod (L.modulus_exponent_shifted k) :=
  fun k => if h : k < L.n then x ⟨k, h⟩ else 0

private def transform_state (t : L.linear_indep_span) : L.linear_indep_span :=
  ((fun k : Fin L.n => ((L.lattice_crt_reconstruct 0 (L.extend_to_nat t.1) (L.n - k) : ℤ) : ZMod (L.modulus_exponent_shifted k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem transform_state_injective : Function.Injective L.transform_state := by
  rintro ⟨x, z, r, c⟩ ⟨x', z', r', c'⟩ h
  simp only [transform_state, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin L.n, L.lattice_crt_reconstruct 0 (L.extend_to_nat x) (L.n - k) = L.lattice_crt_reconstruct 0 (L.extend_to_nat x') (L.n - k) := by
    intro k
    have e := congrFun hx k
    obtain ⟨h0, h1⟩ := L.reconstruct_in_range 0 (L.extend_to_nat x) k.2
    obtain ⟨k_nonneg, h_coeff_eq_5⟩ := L.reconstruct_in_range 0 (L.extend_to_nat x') k.2
    rw [ZMod.intCast_eq_intCast_iff'] at e
    rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt k_nonneg h_coeff_eq_5] at e
  have F_a_relation : ∀ k : Fin L.n,
      L.lattice_crt_reconstruct 0 (L.extend_to_nat x) (L.n - (k + 1)) = L.lattice_crt_reconstruct 0 (L.extend_to_nat x') (L.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < L.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : L.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [L.reconstruct_modular_congruence 0 (L.extend_to_nat x) k.2, L.reconstruct_modular_congruence 0 (L.extend_to_nat x') k.2, F_a_relation k] at e
  have e' := add_right_cancel e
  simpa [extend_to_nat, k.2] using e'

private theorem small_recursive_formula_digit_representation (top : product_finite_type → ℤ) {i : ℕ} (hi : i < L.n) (ω : product_finite_type) :
    L.small top i ω =
      (((((L.X i ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small top (i + 1) ω : ℤ) : ZMod (L.modulus_exponent_shifted i)).val := by
  simp only [small, L.lattice_eval_equals_reconstruct]
  exact L.reconstruct_reverse_step (top ω) (fun k => L.X k ω) hi

private theorem small_bounded (top : product_finite_type → ℤ) {i : ℕ} (hi : i < L.n) (ω : product_finite_type) :
    0 ≤ L.small top i ω ∧ L.small top i ω < L.modulus_exponent_shifted i := by
  simp only [small, L.lattice_eval_equals_reconstruct]
  exact L.reconstruct_in_range _ _ hi

private theorem small_at_n_equals_top (top : product_finite_type → ℤ) (ω : product_finite_type) : L.small top L.n ω = top ω := by
  simp [small, generic_lift_sequence]

private theorem small_decomposition (ω : product_finite_type) : ∀ d k, L.n - k = d → k ≤ L.n →
    (∀ i, k ≤ i → i < L.n →
      L.small (lift_vec_to_O L.R) i ω = lift_vec_to_O (L.X i) ω + (L.q₀ : ℤ) * L.small (lift_vec_to_O L.R) (i + 1) ω) →
    L.small (fun _ => 0) k ω + (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O L.R ω = L.small (lift_vec_to_O L.R) k ω ∧
      0 ≤ L.small (fun _ => 0) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have main_result_q_submodule_and_formal_series : k = L.n := by omega
    subst main_result_q_submodule_and_formal_series
    simp [small_at_n_equals_top]
  | succ d ih =>
    intro k hd hk hno
    have main_result_q_submodule_and_formal_series : k < L.n := by omega
    obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) (by omega) (fun i hi1 norm_inv_two_i_complex_le_one => hno i (by omega) norm_inv_two_i_complex_le_one)
    have hw := hno k le_rfl main_result_q_submodule_and_formal_series
    obtain ⟨-, v_polynomial_identity⟩ := L.small_bounded (lift_vec_to_O L.R) main_result_q_submodule_and_formal_series ω
    have hR : 0 ≤ lift_vec_to_O L.R ω := by unfold lift_vec_to_O; positivity
    have house_pow_le_pow_house : (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) * (L.q₀ : ℤ) ^ (L.n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have ha0 : 0 ≤ (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) h2)
    have h_ceil_bound_11 : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω +
        (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O L.R ω = L.small (lift_vec_to_O L.R) k ω := by
      rw [hw, house_pow_le_pow_house, ← h1]
      simp only [lift_vec_to_O]
      ring
    have hq : 0 ≤ (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O L.R ω := mul_nonneg (by positivity) hR
    have halt : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω < L.modulus_exponent_shifted k := by
      linarith
    have hs0 : L.small (fun _ => 0) k ω =
        (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω := by
      rw [L.small_recursive_formula_digit_representation _ main_result_q_submodule_and_formal_series, ZMod.val_intCast, Int.emod_eq_of_lt ha0 halt]
    rw [hs0]
    exact ⟨h_ceil_bound_11, ha0⟩

private theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem outer_measure_subadditivity_finite_independence_outer_measure (s : Finset ℕ) (A : ℕ → product_finite_type → Prop) :
    probability_x (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, probability_x (A i) := by
  unfold probability_x
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem modulus_growth_interior {i : ℕ} (hi : i + 1 < L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.modulus_exponent_shifted (i + 1) : ℕ) : ℝ) * ((L.u : ℕ) : ℝ) ≤ ((L.modulus_exponent_shifted i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [modulus_exponent_shifted, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  obtain ⟨t, ht⟩ : ∃ t, L.n - i - 1 = t + 1 := ⟨L.n - i - 2, by omega⟩
  have ht' : L.n - (i + 1) - 1 = t := by omega
  rw [ht, ht']
  nlinarith [L.b_at_least_one]

private theorem modulus_growth_boundary {i : ℕ} (hi : i + 1 = L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ * ((L.u : ℕ) : ℝ) ≤ ((L.modulus_exponent_shifted i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [modulus_exponent_shifted, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  have h0 : L.n - i - 1 = 0 := by omega
  rw [h0]
  nlinarith [L.sieve_width_bound, L.b_at_least_one]

private theorem small_R_recursive_identity {i : ℕ} (hi : i < L.n) (ω : product_finite_type) :
    L.small (lift_vec_to_O L.R) i ω = lift_vec_to_O (shift_label (L.X i) (fun ω => (L.q₀ : ℤ) * L.small (lift_vec_to_O L.R) (i + 1) ω)) ω := by
  rw [L.small_recursive_formula_digit_representation _ hi]
  simp only [lift_vec_to_O, shift_label]
  congr 2
  push_cast
  simp [ZMod.natCast_zmod_val]

private theorem small_R_mismatch_bound {i : ℕ} (hi : i < L.n) :
    probability_x (fun ω => L.small (lift_vec_to_O L.R) i ω ≠ lift_vec_to_O (L.X i) ω + (L.q₀ : ℤ) * L.small (lift_vec_to_O L.R) (i + 1) ω) ≤
      1 / ((L.u : ℕ) : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin L.n)
      (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))).prodCongr
      (Equiv.refl (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))).trans (Equiv.prodAssoc _ _ _)
  have h_analytic_at_5 : uniform_random_variable fun ω => e (L.encode_state_modular_lift_approximations ω) := independent_family_measure.indep_equiv_map L.unit_interval_measure e
  obtain ⟨h_not_in_ideal_3, -, hind⟩ :=
    (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω => (e (L.encode_state_modular_lift_approximations ω)).1) (E' := fun ω => (e (L.encode_state_modular_lift_approximations ω)).2)).mp h_analytic_at_5
  set V : product_finite_type → ℤ := fun ω => (L.q₀ : ℤ) * L.small (lift_vec_to_O L.R) (i + 1) ω with hV
  have hF : measurable_wrt V (fun ω => (e (L.encode_state_modular_lift_approximations ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : L.R ω = L.R ω' := h2
    simp only [hV]
    congr 1
    simp only [small, L.lattice_eval_equals_reconstruct]
    rw [show lift_vec_to_O L.R ω = lift_vec_to_O L.R ω' by simp only [lift_vec_to_O, hR]]
    apply L.reconstruct_agree_on_prefix _ (by omega)
    intro m hm1 exponential_inverse_for_level_two
    exact congrFun h1 ⟨⟨m, exponential_inverse_for_level_two⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have proper_analytic_4 : uniform_random_variable (L.X i) := h_not_in_ideal_3
  have h_ae_linear : Indep (L.X i) V := hind.mono (fun _ _ h => h) hF
  have hpos : (0 : ℝ) < ((L.modulus_exponent_shifted i : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hu : (0 : ℝ) < ((L.u : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun ω => L.small (lift_vec_to_O L.R) i ω ≠ lift_vec_to_O (L.X i) ω + (L.q₀ : ℤ) * L.small (lift_vec_to_O L.R) (i + 1) ω) =
      fun ω => lift_vec_to_O (shift_label (L.X i) V) ω ≠ lift_vec_to_O (L.X i) ω + V ω := by
    funext ω
    rw [L.small_R_recursive_identity hi ω]
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  rcases Nat.lt_or_ge (i + 1) L.n with hlt | independent_on_Z
  · have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.modulus_exponent_shifted (i + 1) : ℕ) : ℝ) := by
      intro ω
      obtain ⟨h0, h1⟩ := L.small_bounded (lift_vec_to_O L.R) hlt ω
      have k_nonneg : (0 : ℝ) ≤ (L.small (lift_vec_to_O L.R) (i + 1) ω : ℝ) := by exact_mod_cast h0
      have h_coeff_eq_5 : (L.small (lift_vec_to_O L.R) (i + 1) ω : ℝ) ≤ ((L.modulus_exponent_shifted (i + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      simp only [hV]
      push_cast at h_coeff_eq_5 ⊢
      rw [abs_of_nonneg (mul_nonneg (by positivity) k_nonneg)]
      exact mul_le_mul_of_nonneg_left h_coeff_eq_5 (by positivity)
    refine (exceptional_set_degree_bound proper_analytic_4 h_ae_linear hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.modulus_growth_interior hlt
  · have opaque_X_property_from_group_data : i + 1 = L.n := by omega
    have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      intro ω
      simp only [hV]
      rw [opaque_X_property_from_group_data, L.small_at_n_equals_top]
      have h0 : (0 : ℝ) ≤ (lift_vec_to_O L.R ω : ℝ) := by unfold lift_vec_to_O; positivity
      have h1 : (lift_vec_to_O L.R ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
        unfold lift_vec_to_O
        have := ZMod.val_lt (L.R ω)
        exact_mod_cast this.le
      push_cast
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (exceptional_set_degree_bound proper_analytic_4 h_ae_linear hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.modulus_growth_boundary opaque_X_property_from_group_data

theorem exists_good_gamma : ∃ γ : equiv_relabeling_as_monodromy_matrix,
    (∀ k < L.n, loc_action γ (L.X k) = slice_by_fixed_q (L.modulus_exponent_shifted k) (L.small (fun _ => 0) k)) ∧ loc_action γ L.R = L.R ∧
      loc_action γ L.Z = L.Z ∧ (∀ j < L.N, loc_action γ (L.sign_order_encard_bounds j) = L.sign_order_encard_bounds j ∧ loc_action γ (L.polynomial_closure j) = L.polynomial_closure j) ∧
      ∀ k < L.n, probability_x (fun ω => lift_vec_to_O (loc_action γ (shift_label (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O L.R ω)) ω ≠
        L.small (lift_vec_to_O L.R) k ω) ≤ L.n / (L.u : ℝ) := by
  classical
  let e : L.linear_indep_span ≃ L.linear_indep_span := Equiv.ofBijective L.transform_state L.transform_state_injective.bijective_of_finite
  have hU : uniform_random_variable fun ω => e (L.encode_state_modular_lift_approximations ω) := independent_family_measure.indep_equiv_map L.unit_interval_measure e
  obtain ⟨γ, hγ⟩ := conj' L.unit_interval_measure.1 hU.1 (independent_family_measure.independent_implies_2 L.unit_interval_measure hU)
  have hc : ∀ ω, L.encode_state_modular_lift_approximations (γ.1.symm ω) = L.transform_state (L.encode_state_modular_lift_approximations ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < L.n, loc_action γ (L.X k) = slice_by_fixed_q (L.modulus_exponent_shifted k) (L.small (fun _ => 0) k) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : L.linear_indep_span => t.1 ⟨k, hk⟩) (hc ω)
    change L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.modulus_exponent_shifted k))
    refine h1.trans ?_
    change ((L.lattice_crt_reconstruct 0 (L.extend_to_nat (fun k : Fin L.n => L.X k ω)) (L.n - k) : ℤ) : ZMod (L.modulus_exponent_shifted k)) = _
    congr 1
    simp only [small, L.lattice_eval_equals_reconstruct]
    exact L.reconstruct_agree_on_prefix 0 (by omega) (fun m _ exponential_inverse_for_level_two => by simp [extend_to_nat, exponential_inverse_for_level_two])
  have hR : loc_action γ L.R = L.R := funext fun ω => congrArg (fun t : L.linear_indep_span => t.2.2.1) (hc ω)
  have one_point_weighted_sum_probabilistic_independence_bounds : loc_action γ L.Z = L.Z := funext fun ω => congrArg (fun t : L.linear_indep_span => t.2.1) (hc ω)
  have hcop : ∀ j < L.N, loc_action γ (L.sign_order_encard_bounds j) = L.sign_order_encard_bounds j ∧ loc_action γ (L.polynomial_closure j) = L.polynomial_closure j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : L.linear_indep_span => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : L.linear_indep_span => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, one_point_weighted_sum_probabilistic_independence_bounds, hcop, ?_⟩
  intro k hk
  have cone_satisfaction : ∀ ω, (∀ i, k ≤ i → i < L.n →
      L.small (lift_vec_to_O L.R) i ω = lift_vec_to_O (L.X i) ω + (L.q₀ : ℤ) * L.small (lift_vec_to_O L.R) (i + 1) ω) →
      lift_vec_to_O (loc_action γ (shift_label (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O L.R ω)) ω = L.small (lift_vec_to_O L.R) k ω := by
    intro ω hno
    obtain ⟨h1, -⟩ := L.small_decomposition ω (L.n - k) k rfl hk.le hno
    have four_k_eq : L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.modulus_exponent_shifted k)) :=
      congrFun (hX k hk) ω
    have h_integral_adjoin : L.R (γ.1.symm ω) = L.R ω := congrFun hR ω
    obtain ⟨h_eq2, b_ge_one_2⟩ := L.small_bounded (lift_vec_to_O L.R) hk ω
    change ((((L.X k (γ.1.symm ω) +
      (((L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O L.R (γ.1.symm ω) : ℤ) : ZMod (L.modulus_exponent_shifted k))).val : ℕ) : ℤ)) = _
    rw [four_k_eq, show lift_vec_to_O L.R (γ.1.symm ω) = lift_vec_to_O L.R ω by simp only [lift_vec_to_O, h_integral_adjoin], ← Int.cast_add, h1,
      ZMod.val_intCast, Int.emod_eq_of_lt h_eq2 b_ge_one_2]
  calc probability_x (fun ω => lift_vec_to_O (loc_action γ (shift_label (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift_vec_to_O L.R ω)) ω ≠
        L.small (lift_vec_to_O L.R) k ω)
      ≤ probability_x (fun ω => ∃ i ∈ Finset.Ico k L.n,
          L.small (lift_vec_to_O L.R) i ω ≠ lift_vec_to_O (L.X i) ω + (L.q₀ : ℤ) * L.small (lift_vec_to_O L.R) (i + 1) ω) := by
        apply outer_measure_monotone_crt_zmod_function_equivalences
        intro ω hω
        by_contra hno
        push_neg at hno
        exact hω (cone_satisfaction ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k L.n, probability_x (fun ω =>
          L.small (lift_vec_to_O L.R) i ω ≠ lift_vec_to_O (L.X i) ω + (L.q₀ : ℤ) * L.small (lift_vec_to_O L.R) (i + 1) ω) :=
        outer_measure_subadditivity_finite_independence_outer_measure _ _
    _ ≤ ∑ i ∈ Finset.Ico k L.n, 1 / ((L.u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => L.small_R_mismatch_bound (Finset.mem_Ico.mp hi).2
    _ ≤ L.n / (L.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

end modular_data_structure
end additive_combinatorics_sieve
