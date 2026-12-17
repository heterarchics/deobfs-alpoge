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

private theorem lattice_eval_equals_reconstruct (top : saturation_set → ℤ) (ω : saturation_set) (j : ℕ) :
    L.generic_lift_sequence top j ω = L.lattice_crt_reconstruct (top ω) (fun k => L.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [generic_lift_sequence, lattice_crt_reconstruct, ih, inv_apply_2]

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

private def schwarz_lemma_for_polynomials (ω : saturation_set) : L.linear_indep_span := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.right_divisibility j ω, L.polynomial_closure j ω))

private def extend_to_nat (x : (k : Fin L.n) → ZMod (L.modulus_exponent_shifted k)) : ∀ k : ℕ, ZMod (L.modulus_exponent_shifted k) :=
  fun k => if h : k < L.n then x ⟨k, h⟩ else 0

private def jac_times_prod (t : L.linear_indep_span) : L.linear_indep_span :=
  ((fun k : Fin L.n => ((L.lattice_crt_reconstruct 0 (L.extend_to_nat t.1) (L.n - k) : ℤ) : ZMod (L.modulus_exponent_shifted k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem transform_state_injective : Function.Injective L.jac_times_prod := by
  rintro ⟨x, z, r, c⟩ ⟨x', z', r', c'⟩ h
  simp only [jac_times_prod, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin L.n, L.lattice_crt_reconstruct 0 (L.extend_to_nat x) (L.n - k) = L.lattice_crt_reconstruct 0 (L.extend_to_nat x') (L.n - k) := by
    intro k
    have e := congrFun hx k
    obtain ⟨h0, h1⟩ := L.reconstruct_in_range 0 (L.extend_to_nat x) k.2
    obtain ⟨k_nonneg, h_coeff_eq_15⟩ := L.reconstruct_in_range 0 (L.extend_to_nat x') k.2
    rw [ZMod.intCast_eq_intCast_iff'] at e
    rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt k_nonneg h_coeff_eq_15] at e
  have strict_fderiv_matrix_exp : ∀ k : Fin L.n,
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
  rw [L.reconstruct_modular_congruence 0 (L.extend_to_nat x) k.2, L.reconstruct_modular_congruence 0 (L.extend_to_nat x') k.2, strict_fderiv_matrix_exp k] at e
  have e' := add_right_cancel e
  simpa [extend_to_nat, k.2] using e'

private theorem small_recursive_formula_digit_representation (top : saturation_set → ℤ) {i : ℕ} (hi : i < L.n) (ω : saturation_set) :
    L.small top i ω =
      (((((L.X i ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small top (i + 1) ω : ℤ) : ZMod (L.modulus_exponent_shifted i)).val := by
  simp only [small, L.lattice_eval_equals_reconstruct]
  exact L.reconstruct_reverse_step (top ω) (fun k => L.X k ω) hi

private theorem small_bounded (top : saturation_set → ℤ) {i : ℕ} (hi : i < L.n) (ω : saturation_set) :
    0 ≤ L.small top i ω ∧ L.small top i ω < L.modulus_exponent_shifted i := by
  simp only [small, L.lattice_eval_equals_reconstruct]
  exact L.reconstruct_in_range _ _ hi

private theorem small_at_n_equals_top (top : saturation_set → ℤ) (ω : saturation_set) : L.small top L.n ω = top ω := by
  simp [small, generic_lift_sequence]

private theorem small_decomposition (ω : saturation_set) : ∀ d k, L.n - k = d → k ≤ L.n →
    (∀ i, k ≤ i → i < L.n →
      L.small (inv_apply_2 L.R) i ω = inv_apply_2 (L.X i) ω + (L.q₀ : ℤ) * L.small (inv_apply_2 L.R) (i + 1) ω) →
    L.small (fun _ => 0) k ω + (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω = L.small (inv_apply_2 L.R) k ω ∧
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
    obtain ⟨-, v_polynomial_identity⟩ := L.small_bounded (inv_apply_2 L.R) main_result_q_submodule_and_formal_series ω
    have hR : 0 ≤ inv_apply_2 L.R ω := by unfold inv_apply_2; positivity
    have house_pow_le_pow_house : (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) * (L.q₀ : ℤ) ^ (L.n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have ha0 : 0 ≤ (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) h2)
    have h_ceil_bound_3 : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω +
        (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω = L.small (inv_apply_2 L.R) k ω := by
      rw [hw, house_pow_le_pow_house, ← h1]
      simp only [inv_apply_2]
      ring
    have hq : 0 ≤ (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω := mul_nonneg (by positivity) hR
    have halt : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω < L.modulus_exponent_shifted k := by
      linarith
    have hs0 : L.small (fun _ => 0) k ω =
        (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω := by
      rw [L.small_recursive_formula_digit_representation _ main_result_q_submodule_and_formal_series, ZMod.val_intCast, Int.emod_eq_of_lt ha0 halt]
    rw [hs0]
    exact ⟨h_ceil_bound_3, ha0⟩

private theorem measure_monotone_measure_valuation_modular {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem union_bound_probability (s : Finset ℕ) (A : ℕ → saturation_set → Prop) :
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

private theorem has_leading_coeff_mul {i : ℕ} (hi : i + 1 = L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ * ((L.u : ℕ) : ℝ) ≤ ((L.modulus_exponent_shifted i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [modulus_exponent_shifted, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  have h0 : L.n - i - 1 = 0 := by omega
  rw [h0]
  nlinarith [L.sieve_width_bound, L.b_at_least_one]

private theorem small_R_recursive_identity {i : ℕ} (hi : i < L.n) (ω : saturation_set) :
    L.small (inv_apply_2 L.R) i ω = inv_apply_2 (coprimality_of_Z_up (L.X i) (fun ω => (L.q₀ : ℤ) * L.small (inv_apply_2 L.R) (i + 1) ω)) ω := by
  rw [L.small_recursive_formula_digit_representation _ hi]
  simp only [inv_apply_2, coprimality_of_Z_up]
  congr 2
  push_cast
  simp [ZMod.natCast_zmod_val]

private theorem small_R_mismatch_bound {i : ℕ} (hi : i < L.n) :
    probability_x (fun ω => L.small (inv_apply_2 L.R) i ω ≠ inv_apply_2 (L.X i) ω + (L.q₀ : ℤ) * L.small (inv_apply_2 L.R) (i + 1) ω) ≤
      1 / ((L.u : ℕ) : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin L.n)
      (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))).prodCongr
      (Equiv.refl (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))).trans (Equiv.prodAssoc _ _ _)
  have h_analytic_at_8 : proper_analytic_action_data fun ω => e (L.schwarz_lemma_for_polynomials ω) := independent_family_measure.equiv_preserves_valid_config L.equiv_extension_preserves_injectivity e
  obtain ⟨h_not_in_ideal_4, -, hind⟩ :=
    (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω => (e (L.schwarz_lemma_for_polynomials ω)).1) (E' := fun ω => (e (L.schwarz_lemma_for_polynomials ω)).2)).mp h_analytic_at_8
  set V : saturation_set → ℤ := fun ω => (L.q₀ : ℤ) * L.small (inv_apply_2 L.R) (i + 1) ω with hV
  have hF : measurable_wrt V (fun ω => (e (L.schwarz_lemma_for_polynomials ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : L.R ω = L.R ω' := h2
    simp only [hV]
    congr 1
    simp only [small, L.lattice_eval_equals_reconstruct]
    rw [show inv_apply_2 L.R ω = inv_apply_2 L.R ω' by simp only [inv_apply_2, hR]]
    apply L.reconstruct_agree_on_prefix _ (by omega)
    intro m hm1 exponential_inverse_for_level_two
    exact congrFun h1 ⟨⟨m, exponential_inverse_for_level_two⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have proper_analytic_3 : proper_analytic_action_data (L.X i) := h_not_in_ideal_4
  have h_ae_linear : Indep (L.X i) V := hind.mono (fun _ _ h => h) hF
  have hpos : (0 : ℝ) < ((L.modulus_exponent_shifted i : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hu : (0 : ℝ) < ((L.u : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun ω => L.small (inv_apply_2 L.R) i ω ≠ inv_apply_2 (L.X i) ω + (L.q₀ : ℤ) * L.small (inv_apply_2 L.R) (i + 1) ω) =
      fun ω => inv_apply_2 (coprimality_of_Z_up (L.X i) V) ω ≠ inv_apply_2 (L.X i) ω + V ω := by
    funext ω
    rw [L.small_R_recursive_identity hi ω]
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  rcases Nat.lt_or_ge (i + 1) L.n with hlt | independent_on_Z
  · have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.modulus_exponent_shifted (i + 1) : ℕ) : ℝ) := by
      intro ω
      obtain ⟨h0, h1⟩ := L.small_bounded (inv_apply_2 L.R) hlt ω
      have k_nonneg : (0 : ℝ) ≤ (L.small (inv_apply_2 L.R) (i + 1) ω : ℝ) := by exact_mod_cast h0
      have h_coeff_eq_15 : (L.small (inv_apply_2 L.R) (i + 1) ω : ℝ) ≤ ((L.modulus_exponent_shifted (i + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      simp only [hV]
      push_cast at h_coeff_eq_15 ⊢
      rw [abs_of_nonneg (mul_nonneg (by positivity) k_nonneg)]
      exact mul_le_mul_of_nonneg_left h_coeff_eq_15 (by positivity)
    refine (exceptional_set_degree_bound proper_analytic_3 h_ae_linear hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.modulus_growth_interior hlt
  · have opaque_X_property_from_group_data : i + 1 = L.n := by omega
    have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      intro ω
      simp only [hV]
      rw [opaque_X_property_from_group_data, L.small_at_n_equals_top]
      have h0 : (0 : ℝ) ≤ (inv_apply_2 L.R ω : ℝ) := by unfold inv_apply_2; positivity
      have h1 : (inv_apply_2 L.R ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
        unfold inv_apply_2
        have := ZMod.val_lt (L.R ω)
        exact_mod_cast this.le
      push_cast
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (exceptional_set_degree_bound proper_analytic_3 h_ae_linear hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.has_leading_coeff_mul opaque_X_property_from_group_data

theorem exists_good_gamma : ∃ γ : equiv_relabeling_as_monodromy_matrix,
    (∀ k < L.n, loc_action γ (L.X k) = real_span_lie (L.modulus_exponent_shifted k) (L.small (fun _ => 0) k)) ∧ loc_action γ L.R = L.R ∧
      loc_action γ L.Z = L.Z ∧ (∀ j < L.N, loc_action γ (L.right_divisibility j) = L.right_divisibility j ∧ loc_action γ (L.polynomial_closure j) = L.polynomial_closure j) ∧
      ∀ k < L.n, probability_x (fun ω => inv_apply_2 (loc_action γ (coprimality_of_Z_up (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω)) ω ≠
        L.small (inv_apply_2 L.R) k ω) ≤ L.n / (L.u : ℝ) := by
  classical
  let e : L.linear_indep_span ≃ L.linear_indep_span := Equiv.ofBijective L.jac_times_prod L.transform_state_injective.bijective_of_finite
  have hU : proper_analytic_action_data fun ω => e (L.schwarz_lemma_for_polynomials ω) := independent_family_measure.equiv_preserves_valid_config L.equiv_extension_preserves_injectivity e
  obtain ⟨γ, hγ⟩ := conj' L.equiv_extension_preserves_injectivity.1 hU.1 (independent_family_measure.independent_implies L.equiv_extension_preserves_injectivity hU)
  have hc : ∀ ω, L.schwarz_lemma_for_polynomials (γ.1.symm ω) = L.jac_times_prod (L.schwarz_lemma_for_polynomials ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < L.n, loc_action γ (L.X k) = real_span_lie (L.modulus_exponent_shifted k) (L.small (fun _ => 0) k) := by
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
  have hcop : ∀ j < L.N, loc_action γ (L.right_divisibility j) = L.right_divisibility j ∧ loc_action γ (L.polynomial_closure j) = L.polynomial_closure j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : L.linear_indep_span => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : L.linear_indep_span => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, one_point_weighted_sum_probabilistic_independence_bounds, hcop, ?_⟩
  intro k hk
  have cone_satisfaction : ∀ ω, (∀ i, k ≤ i → i < L.n →
      L.small (inv_apply_2 L.R) i ω = inv_apply_2 (L.X i) ω + (L.q₀ : ℤ) * L.small (inv_apply_2 L.R) (i + 1) ω) →
      inv_apply_2 (loc_action γ (coprimality_of_Z_up (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω)) ω = L.small (inv_apply_2 L.R) k ω := by
    intro ω hno
    obtain ⟨h1, -⟩ := L.small_decomposition ω (L.n - k) k rfl hk.le hno
    have four_k_eq : L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.modulus_exponent_shifted k)) :=
      congrFun (hX k hk) ω
    have h_integral_adjoin : L.R (γ.1.symm ω) = L.R ω := congrFun hR ω
    obtain ⟨h_eq2, b_ge_one⟩ := L.small_bounded (inv_apply_2 L.R) hk ω
    change ((((L.X k (γ.1.symm ω) +
      (((L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R (γ.1.symm ω) : ℤ) : ZMod (L.modulus_exponent_shifted k))).val : ℕ) : ℤ)) = _
    rw [four_k_eq, show inv_apply_2 L.R (γ.1.symm ω) = inv_apply_2 L.R ω by simp only [inv_apply_2, h_integral_adjoin], ← Int.cast_add, h1,
      ZMod.val_intCast, Int.emod_eq_of_lt h_eq2 b_ge_one]
  calc probability_x (fun ω => inv_apply_2 (loc_action γ (coprimality_of_Z_up (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω)) ω ≠
        L.small (inv_apply_2 L.R) k ω)
      ≤ probability_x (fun ω => ∃ i ∈ Finset.Ico k L.n,
          L.small (inv_apply_2 L.R) i ω ≠ inv_apply_2 (L.X i) ω + (L.q₀ : ℤ) * L.small (inv_apply_2 L.R) (i + 1) ω) := by
        apply measure_monotone_measure_valuation_modular
        intro ω hω
        by_contra hno
        push_neg at hno
        exact hω (cone_satisfaction ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k L.n, probability_x (fun ω =>
          L.small (inv_apply_2 L.R) i ω ≠ inv_apply_2 (L.X i) ω + (L.q₀ : ℤ) * L.small (inv_apply_2 L.R) (i + 1) ω) :=
        union_bound_probability _ _
    _ ≤ ∑ i ∈ Finset.Ico k L.n, 1 / ((L.u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => L.small_R_mismatch_bound (Finset.mem_Ico.mp hi).2
    _ ≤ L.n / (L.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

end modular_data_structure
end additive_combinatorics_sieve
