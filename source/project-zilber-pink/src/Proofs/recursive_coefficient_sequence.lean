module
public import Proofs.field_valuation_data
public import Proofs.measure_lift_carry_bounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace field_data_structure_field_valuation_galois
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

private def recursive_coefficient_sequence (t : 𝓞 L) (y : ∀ k : ℕ, uniform_ball D (G.modulus_exponent_shifted k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => inv_apply_2 b (basis_repr_to_zmod b (G.modulus_exponent_shifted (G.n - (j + 1)))
      (inv_apply_2 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * recursive_coefficient_sequence t y j))

private theorem coefficient_sequence_equals_recursive (top : saturation_set → 𝓞 L) (ω : saturation_set) (j : ℕ) :
    G.generic_lift_sequence top j ω = G.recursive_coefficient_sequence (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [generic_lift_sequence, recursive_coefficient_sequence, ih]

private theorem recursive_tail_agreement (t : 𝓞 L) {y y' : ∀ k : ℕ, uniform_ball D (G.modulus_exponent_shifted k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : G.recursive_coefficient_sequence t y j = G.recursive_coefficient_sequence t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [recursive_coefficient_sequence, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

private theorem recursive_step_unfold_recursive_approximation (t : 𝓞 L) (y : ∀ k : ℕ, uniform_ball D (G.modulus_exponent_shifted k)) {k : ℕ} (hk : k < G.n) :
    G.recursive_coefficient_sequence t y (G.n - k) =
      inv_apply_2 b (basis_repr_to_zmod b (G.modulus_exponent_shifted k) (inv_apply_2 b (y k) + G.π k * G.recursive_coefficient_sequence t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem recursive_mod_p_linearization (t : 𝓞 L) (y : ∀ k : ℕ, uniform_ball D (G.modulus_exponent_shifted k)) {k : ℕ} (hk : k < G.n) :
    basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.recursive_coefficient_sequence t y (G.n - k)) =
      y k + basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.π k * G.recursive_coefficient_sequence t y (G.n - (k + 1))) := by
  rw [G.recursive_step_unfold_recursive_approximation t y hk, coeff_reduction_divisor, encode_additive, coeff_reduction_divisor]

private abbrev state_space_type : Type :=
  ((k : Fin G.n) → uniform_ball D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) × uniform_ball D G.B₀ ×
    uniform_ball D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
      (Fin G.N → uniform_ball D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × uniform_ball D G.B₀)

private def extract_state_from_point (ω : saturation_set) : G.state_space_type :=
  ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.right_divisibility j ω, G.polynomial_closure j ω))

private def extend_finite_to_nat_sequence (x : (k : Fin G.n) → uniform_ball D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ∀ k : ℕ, uniform_ball D (G.modulus_exponent_shifted k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

private def state_transform_map (t : G.state_space_type) : G.state_space_type :=
  ((fun k : Fin G.n => basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.recursive_coefficient_sequence 0 (G.extend_finite_to_nat_sequence t.1) (G.n - k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem state_transform_injective : Function.Injective G.state_transform_map := by
  rintro ⟨x, z, r, w⟩ ⟨x', z', r', w'⟩ h
  simp only [state_transform_map, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin G.n,
      G.recursive_coefficient_sequence 0 (G.extend_finite_to_nat_sequence x) (G.n - k) = G.recursive_coefficient_sequence 0 (G.extend_finite_to_nat_sequence x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [G.recursive_step_unfold_recursive_approximation 0 _ k.2, coeff_reduction_divisor] at e ⊢
    rw [e]
  have strict_fderiv_matrix_exp : ∀ k : Fin G.n,
      G.recursive_coefficient_sequence 0 (G.extend_finite_to_nat_sequence x) (G.n - (k + 1)) = G.recursive_coefficient_sequence 0 (G.extend_finite_to_nat_sequence x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [G.recursive_mod_p_linearization 0 (G.extend_finite_to_nat_sequence x) k.2, G.recursive_mod_p_linearization 0 (G.extend_finite_to_nat_sequence x') k.2, strict_fderiv_matrix_exp k] at e
  have e' := add_right_cancel e
  simpa [extend_finite_to_nat_sequence, k.2] using e'

private theorem small_recursive_step (T : saturation_set → 𝓞 L) {i : ℕ} (hi : i < G.n) (ω : saturation_set) :
    G.small T i ω = inv_apply_2 b (basis_repr_to_zmod b (G.modulus_exponent_shifted i) (inv_apply_2 b (G.X i ω) + G.π i * G.small T (i + 1) ω)) := by
  simp only [small, G.coefficient_sequence_equals_recursive]
  exact G.recursive_step_unfold_recursive_approximation (T ω) (fun k => G.X k ω) hi

private theorem small_at_n_equals_target (T : saturation_set → 𝓞 L) (ω : saturation_set) : G.small T G.n ω = T ω := by
  show G.generic_lift_sequence T (G.n - G.n) ω = T ω
  rw [Nat.sub_self]
  rfl

private theorem small_zero_plus_r_identity (ω : saturation_set) : ∀ d k, G.n - k = d → k ≤ G.n →
    (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = inv_apply_2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => inv_apply_2 b (G.R ω)) i ω =
        inv_apply_2 b (G.X i ω) + G.π i * G.small (fun ω => inv_apply_2 b (G.R ω)) (i + 1) ω) →
    G.small (fun _ => 0) k ω + G.partial_product_primes k * inv_apply_2 b (G.R ω) = G.small (fun ω => inv_apply_2 b (G.R ω)) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have main_result_q_submodule_and_formal_series : k = G.n := by omega
    subst main_result_q_submodule_and_formal_series
    rw [G.small_at_n_equals_target, G.small_at_n_equals_target]
    simp [partial_product_primes]
  | succ d ih =>
    intro k hd hk hno
    have main_result_q_submodule_and_formal_series : k < G.n := by omega
    have h1 := ih (k + 1) (by omega) (by omega) (fun i hi1 norm_inv_two_i_complex_le_one => hno i (by omega) norm_inv_two_i_complex_le_one)
    obtain ⟨hw0, h_partial_choice⟩ := hno k le_rfl main_result_q_submodule_and_formal_series
    have hPi : G.partial_product_primes k = G.π k * G.partial_product_primes (k + 1) := Finset.prod_eq_prod_Ico_succ_bot main_result_q_submodule_and_formal_series _
    rw [hw0, h_partial_choice, ← h1, hPi]
    ring

private theorem measure_monotone_in_set_recursive_approximation {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem measure_union_bound_recursive_approximation (s : Finset ℕ) (A : ℕ → saturation_set → Prop) :
    probability_x (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, probability_x (A i) := by
  unfold probability_x
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem outer_measure_union_subadditivity (A B : saturation_set → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B := by
  unfold probability_x
  have e : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_union_le _ _

private theorem small_value_approximation_bound (T : saturation_set → 𝓞 L) (hT : ∀ ω ω', G.R ω = G.R ω' → T ω = T ω')
    (h_t_upper : ∀ ω, basis_repr_max_nat_abs b (T ω) < G.has_sesquilinear_decomposition) {i : ℕ} (hi : i < G.n) :
    probability_x (fun ω => G.small T i ω ≠ inv_apply_2 b (G.X i ω) + G.π i * G.small T (i + 1) ω) ≤ 1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin G.n)
      (fun k : Fin G.n => uniform_ball D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀))).prodCongr
      (Equiv.refl (uniform_ball D G.B₀ × uniform_ball D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → uniform_ball D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × uniform_ball D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have h_analytic_at_8 : proper_analytic_action_data fun ω => e (G.extract_state_from_point ω) := independent_family_measure.equiv_preserves_valid_config G.equiv_extension_preserves_injectivity e
  obtain ⟨h_not_in_ideal_4, -, hind⟩ :=
    (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω => (e (G.extract_state_from_point ω)).1) (E' := fun ω => (e (G.extract_state_from_point ω)).2)).mp h_analytic_at_8
  have hF : measurable_wrt (fun ω => G.π i * G.small T (i + 1) ω) (fun ω => (e (G.extract_state_from_point ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : G.R ω = G.R ω' := h2
    show G.π i * G.small T (i + 1) ω = G.π i * G.small T (i + 1) ω'
    congr 1
    simp only [small, G.coefficient_sequence_equals_recursive]
    rw [hT ω ω' hR]
    apply G.recursive_tail_agreement _ (by omega)
    intro m hm1 exponential_inverse_for_level_two
    exact congrFun h1 ⟨⟨m, exponential_inverse_for_level_two⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have proper_analytic_3 : proper_analytic_action_data (G.X i) := h_not_in_ideal_4
  have h_ae_linear : Indep (G.X i) (fun ω => G.π i * G.small T (i + 1) ω) := hind.mono (fun _ _ h => h) hF
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun ω => G.small T i ω ≠ inv_apply_2 b (G.X i ω) + G.π i * G.small T (i + 1) ω) =
      fun ω => inv_apply_2 b (add_basis_repr_to_zmod b (G.X i ω) (G.π i * G.small T (i + 1) ω)) ≠
        inv_apply_2 b (G.X i ω) + G.π i * G.small T (i + 1) ω := by
    funext ω
    rw [G.small_recursive_step T hi ω, encode_additive, coeff_reduction_divisor]
    try rfl
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.modulus_exponent_shifted i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have h_entropy_bound_7 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have h_w_bound_3 : 0 ≤ G.field_val := by linarith [G.h_valuation_bound_20]
  obtain ⟨K, hK0, hK, hKu⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ ω, (basis_repr_max_nat_abs b (G.small T (i + 1) ω) : ℝ) ≤ K) ∧
      c ^ 4 * G.field_val * K * (G.u : ℝ) ≤ (G.modulus_exponent_shifted i : ℝ) := by
    rcases Nat.lt_or_ge (i + 1) G.n with hlt | independent_on_Z
    · refine ⟨(G.modulus_exponent_shifted (i + 1) : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [G.small_recursive_step T hlt ω]
        exact_mod_cast (field_repr_coeff_lt_q b _).le
      · have h_cast_left : (G.u : ℝ) * (G.u : ℝ) * (G.modulus_exponent_shifted (i + 1) : ℝ) = (G.modulus_exponent_shifted i : ℝ) := by
          obtain ⟨t, ht⟩ : ∃ t, G.n - i - 1 = t + 1 := ⟨G.n - i - 2, by omega⟩
          have ht' : G.n - (i + 1) - 1 = t := by omega
          simp only [modulus_exponent_shifted, u]
          rw [ht, ht']
          push_cast
          ring
        have hle : c ^ 4 * G.field_val ≤ (G.u : ℝ) := G.le_u
        calc c ^ 4 * G.field_val * (G.modulus_exponent_shifted (i + 1) : ℝ) * (G.u : ℝ)
            = (c ^ 4 * G.field_val) * ((G.u : ℝ) * (G.modulus_exponent_shifted (i + 1) : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.u : ℝ) * (G.modulus_exponent_shifted (i + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (G.modulus_exponent_shifted i : ℝ) := by rw [← h_cast_left]; ring
    · have opaque_X_property_from_group_data : i + 1 = G.n := by omega
      refine ⟨(G.has_sesquilinear_decomposition : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [opaque_X_property_from_group_data, G.small_at_n_equals_target]
        exact_mod_cast (h_t_upper ω).le
      · have h_cast_left : (G.modulus_exponent_shifted i : ℝ) = (G.u : ℝ) * (G.B₀ : ℝ) := by
          have h0 : G.n - i - 1 = 0     := by omega
          simp only [modulus_exponent_shifted, u]
          rw [h0]
          push_cast
          ring
        have hle : c ^ 4 * G.field_val * (G.has_sesquilinear_decomposition : ℝ) ≤ (G.B₀ : ℝ) := G.h_bound_ineq_2
        rw [h_cast_left]
        calc c ^ 4 * G.field_val * (G.has_sesquilinear_decomposition : ℝ) * (G.u : ℝ) = (G.u : ℝ) * (c ^ 4 * G.field_val * (G.has_sesquilinear_decomposition : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * (G.B₀ : ℝ)    := mul_le_mul_of_nonneg_left hle hu.le
  have hB : ∀ ω, basis_repr_max_nat_abs b (G.π i * G.small T (i + 1) ω) ≤ ⌊c ^ 3 * G.field_val * K⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (basis_repr_max_nat_abs b (G.π i * G.small T (i + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.π i : 𝓞 L) : L) * basis_repr_max_nat_abs b (G.small T (i + 1) ω) :=
          G.law.field_height_mul_le_c3_house_height _ _
      _ ≤ c ^ 3 * G.field_val * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (G.abs_le_mul_height_one i) hc3) (hK ω) (Nat.cast_nonneg _)
            (mul_nonneg hc3 h_w_bound_3)
  refine (lift_carry_failure_bound b proper_analytic_3 h_ae_linear hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.field_val * K⌋₊ : ℝ) ≤ c ^ 3 * G.field_val * K := Nat.floor_le (mul_nonneg (mul_nonneg hc3 h_w_bound_3) hK0)
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.field_val * K⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.field_val * K) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_entropy_bound_7 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.field_val * K * (G.u : ℝ) := by ring
    _ ≤ (G.modulus_exponent_shifted i : ℝ) := hKu
    _ = 1 * (G.modulus_exponent_shifted i : ℝ) := by ring

theorem exists_good_gamma : ∃ γ : equiv_relabeling_as_monodromy_matrix,
    (∀ k < G.n, loc_action γ (G.X k) = fun ω => basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.small (fun _ => 0) k ω)) ∧ loc_action γ G.R = G.R ∧
      loc_action γ G.Z = G.Z ∧ (∀ j < G.N, loc_action γ (G.right_divisibility j) = G.right_divisibility j ∧ loc_action γ (G.polynomial_closure j) = G.polynomial_closure j) ∧
      ∀ k < G.n, probability_x (fun ω => inv_apply_2 b (loc_action γ (fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.partial_product_primes k * inv_apply_2 b (G.R ω))) ω) ≠
        G.small (fun ω => inv_apply_2 b (G.R ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let e : G.state_space_type ≃ G.state_space_type := Equiv.ofBijective G.state_transform_map G.state_transform_injective.bijective_of_finite
  have hU : proper_analytic_action_data fun ω => e (G.extract_state_from_point ω) := independent_family_measure.equiv_preserves_valid_config G.equiv_extension_preserves_injectivity e
  obtain ⟨γ, hγ⟩ := conj' G.equiv_extension_preserves_injectivity.1 hU.1 (independent_family_measure.independent_implies G.equiv_extension_preserves_injectivity hU)
  have hc : ∀ ω, G.extract_state_from_point (γ.1.symm ω) = G.state_transform_map (G.extract_state_from_point ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < G.n, loc_action γ (G.X k) = fun ω => basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.small (fun _ => 0) k ω) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : G.state_space_type => t.1 ⟨k, hk⟩) (hc ω)
    change G.X k (γ.1.symm ω) = basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.small (fun _ => 0) k ω)
    refine h1.trans ?_
    change basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.recursive_coefficient_sequence 0 (G.extend_finite_to_nat_sequence (fun k : Fin G.n => G.X k ω)) (G.n - k)) = _
    congr 1
    simp only [small, G.coefficient_sequence_equals_recursive]
    exact G.recursive_tail_agreement 0 (by omega) (fun m _ exponential_inverse_for_level_two => by simp [extend_finite_to_nat_sequence, exponential_inverse_for_level_two])
  have hR : loc_action γ G.R = G.R := funext fun ω => congrArg (fun t : G.state_space_type => t.2.2.1) (hc ω)
  have one_point_weighted_sum_probabilistic_independence_bounds : loc_action γ G.Z = G.Z := funext fun ω => congrArg (fun t : G.state_space_type => t.2.1) (hc ω)
  have hcop : ∀ j < G.N, loc_action γ (G.right_divisibility j) = G.right_divisibility j ∧ loc_action γ (G.polynomial_closure j) = G.polynomial_closure j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : G.state_space_type => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : G.state_space_type => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, one_point_weighted_sum_probabilistic_independence_bounds, hcop, ?_⟩
  intro k hk
  have cone_satisfaction : ∀ ω, (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = inv_apply_2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => inv_apply_2 b (G.R ω)) i ω =
        inv_apply_2 b (G.X i ω) + G.π i * G.small (fun ω => inv_apply_2 b (G.R ω)) (i + 1) ω) →
      inv_apply_2 b (loc_action γ (fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.partial_product_primes k * inv_apply_2 b (G.R ω))) ω) =
        G.small (fun ω => inv_apply_2 b (G.R ω)) k ω := by
    intro ω hno
    have h1 := G.small_zero_plus_r_identity ω (G.n - k) k rfl hk.le hno
    have four_k_eq : G.X k (γ.1.symm ω) = basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.small (fun _ => 0) k ω) := congrFun (hX k hk) ω
    have h_integral_adjoin : G.R (γ.1.symm ω) = G.R ω := congrFun hR ω
    change inv_apply_2 b (add_basis_repr_to_zmod b (G.X k (γ.1.symm ω)) (G.partial_product_primes k * inv_apply_2 b (G.R (γ.1.symm ω)))) = _
    rw [four_k_eq, h_integral_adjoin, add_basis_repr_to_zmod, ← encode_additive, h1, G.small_recursive_step _ hk ω, coeff_reduction_divisor]
  have hw0 : ∀ i < G.n, probability_x (fun ω => G.small (fun _ => 0) i ω ≠
      inv_apply_2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω) ≤ 1 / (G.u : ℝ) := fun i hi =>
    G.small_value_approximation_bound (fun _ => 0) (fun _ _ _ => rfl)
      (fun ω => by
        show basis_repr_max_nat_abs b 0 < G.has_sesquilinear_decomposition
        rw [show basis_repr_max_nat_abs b (0 : 𝓞 L) = 0 by simp [basis_repr_max_nat_abs]]
        exact Nat.pos_of_ne_zero (NeZero.ne _)) hi
  have h_partial_choice : ∀ i < G.n, probability_x (fun ω => G.small (fun ω => inv_apply_2 b (G.R ω)) i ω ≠
      inv_apply_2 b (G.X i ω) + G.π i * G.small (fun ω => inv_apply_2 b (G.R ω)) (i + 1) ω) ≤ 1 / (G.u : ℝ) :=
    fun i hi => G.small_value_approximation_bound (fun ω => inv_apply_2 b (G.R ω))
      (fun ω ω' h => by show inv_apply_2 b (G.R ω) = inv_apply_2 b (G.R ω'); rw [h])
      (fun ω => field_repr_coeff_lt_q b (G.R ω)) hi
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  calc probability_x (fun ω => inv_apply_2 b (loc_action γ (fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.partial_product_primes k * inv_apply_2 b (G.R ω))) ω) ≠
        G.small (fun ω => inv_apply_2 b (G.R ω)) k ω)
      ≤ probability_x (fun ω => ∃ i ∈ Finset.Ico k G.n,
          (G.small (fun _ => 0) i ω ≠ inv_apply_2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => inv_apply_2 b (G.R ω)) i ω ≠
            inv_apply_2 b (G.X i ω) + G.π i * G.small (fun ω => inv_apply_2 b (G.R ω)) (i + 1) ω)) := by
        apply measure_monotone_in_set_recursive_approximation
        intro ω hω
        by_contra hno
        push Not at hno
        exact hω (cone_satisfaction ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k G.n, probability_x (fun ω =>
          G.small (fun _ => 0) i ω ≠ inv_apply_2 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => inv_apply_2 b (G.R ω)) i ω ≠
            inv_apply_2 b (G.X i ω) + G.π i * G.small (fun ω => inv_apply_2 b (G.R ω)) (i + 1) ω) :=
        measure_union_bound_recursive_approximation _ _
    _ ≤ ∑ i ∈ Finset.Ico k G.n, 2 / (G.u : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_Ico.mp hi).2
        have h2 : 2 / (G.u : ℝ) = 1 / (G.u : ℝ) + 1 / (G.u : ℝ) := by ring
        rw [h2]
        exact (outer_measure_union_subadditivity _ _).trans (add_le_add (hw0 i hi') (h_partial_choice i hi'))
    _ ≤ 2 * G.n / (G.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ hu.le
        have : ((G.n - k : ℕ) : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith

end field_data_structure_field_valuation_galois
end additive_combinatorics_sieve.Field
