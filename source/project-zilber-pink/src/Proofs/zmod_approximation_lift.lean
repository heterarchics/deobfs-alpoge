module
public import Proofs.field_valuation_data
public import Proofs.measure_lift_carry_bounds
public import Proofs.crt_zmod_gauss_sum
public import Proofs.digit_representation

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace crt_zmod_equivalence

theorem zmod_lift_congruence (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (x : ℕ) (y : ZMod m) :
    ((((x : ℤ) + (s : ℤ) * (y.val : ℤ)) : ℤ) : ZMod m') =
      ((((x : ZMod s)).val + s * (y + ((x / s : ℕ) : ZMod m)).val : ℕ) : ZMod m') := by
  have e : y + ((x / s : ℕ) : ZMod m) = ((y.val + x / s : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ZMod.val_natCast, e, ZMod.val_natCast, ← zmod_crt_reduction s m m' x y.val hm]
  push_cast
  ring

end crt_zmod_equivalence

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace field_data_structure_field_valuation_galois
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem m_k_is_valid_approx : ∀ d k, G.n - k = d → k ≤ G.n → proper_analytic_action_data (fun ω => basis_repr_to_zmod b (G.M k) (G.tower_one_lower_bound k ω)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = G.n := by omega
    subst hk'
    have hM : G.B₀ = G.M G.n := (digit_representation.M_at_n_equals_B0 G).symm
    have h := independent_family_measure.equiv_preserves_valid_config (digit_representation.z_is_measurable G)
      (Equiv.piCongrRight fun _ : D => (ZMod.ringEquivCongr hM).toEquiv)
    convert h using 1
    funext ω
    funext j
    apply ZMod.val_injective
    rw [digit_representation.digit_at_top_equals_last G ω, digit_representation.repr_mod_reduce, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [← hM]; exact ZMod.val_lt _)]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply]
    exact (ZMod.ringEquivCongr_val hM (G.Z ω j)).symm
  | succ d ih =>
    intro k hd hk
    have main_result_q_submodule_and_formal_series : k < G.n := by omega
    have : NeZero G.s := ⟨(digit_representation.s_is_positive G).ne'⟩
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk : G.s * G.M (k + 1) = G.M k := (digit_representation.M_recursive_step G main_result_q_submodule_and_formal_series).symm
    have h_approx_cond_3 := Indep.apply_equiv_x hY (digit_representation.X_k_indep_of_M_trunc G main_result_q_submodule_and_formal_series).symm
      (fun x : uniform_ball D (G.modulus_exponent_shifted k) => Equiv.addRight (fun j => (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1)))))
    have hs := digit_representation.s_divides_digit_representation G k
    have hA : proper_analytic_action_data (fun ω => fun j => (((G.X k ω j).val : ℕ) : ZMod G.s)) := by
      have hf : Function.Surjective ((ZMod.castHom hs (ZMod G.s)).toAddMonoidHom.compLeft D) := by
        intro y
        choose f hf using fun j => ZMod.ringHom_surjective (ZMod.castHom hs (ZMod G.s)) (y j)
        exact ⟨f, funext hf⟩
      have h := proper_analytic_action_data.comp (digit_representation.X_k_measurable G main_result_q_submodule_and_formal_series) (surjective_add_hom_is_measurable _ hf)
      convert h using 1
      funext ω
      funext j
      exact (ZMod.cast_eq_val (G.X k ω j)).symm
    have h_at_a_eq_y := h_approx_cond_3.2.symm.mono
      (independent_family_measure.measurable_function_is_renaming (G.X k) fun x : uniform_ball D (G.modulus_exponent_shifted k) => fun j => (((x j).val : ℕ) : ZMod G.s))
      (independent_family_measure.Z_independent_of_itself _)
    have hP := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, h_approx_cond_3.1, h_at_a_eq_y⟩
    have hR := independent_family_measure.equiv_preserves_valid_config hP (crt_zmod_equivalence.finprod_crt_equiv (D := D) G.s (G.M (k + 1)) (G.M k) hMk)
    convert hR using 1
    funext ω
    funext j
    rw [crt_zmod_equivalence.finprod_crt_equiv_apply, digit_representation.digit_recursive_formula_digit_representation G main_result_q_submodule_and_formal_series ω, coeff_reduction_divisor b,
      show ∀ t, basis_repr_to_zmod b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl,
      map_add, Finsupp.add_apply, repr_component_eq_val b, digit_representation.repr_nat_mul,
      digit_representation.repr_of_trunc_eq_val G (by omega : k + 1 ≤ G.n)]
    exact crt_zmod_equivalence.zmod_lift_congruence G.s (G.M (k + 1)) (G.M k) hMk _ _

theorem m_k_valid_for_k_le_n {k : ℕ} (hk : k ≤ G.n) : proper_analytic_action_data (fun ω => basis_repr_to_zmod b (G.M k) (G.tower_one_lower_bound k ω)) :=
  G.m_k_is_valid_approx _ k rfl hk

theorem proj_k {k : ℕ} (hk : k ≤ G.n) : (fun ω => inv_apply_2 b (basis_repr_to_zmod b (G.M k) (G.tower_one_lower_bound k ω))) = G.tower_one_lower_bound k := by
  funext ω
  exact digit_representation.mod_M_idempotent G hk ω

theorem k_is_admissible {k : ℕ} (hk : k ≤ G.n) :
    measurable_wrt (G.tower_one_lower_bound k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) :=
  digit_representation.k_is_admissible G hk

theorem recurrence_measure_small {k : ℕ} (hk : k < G.n) :
    probability_x (fun ω => G.tower_one_lower_bound k ω ≠ inv_apply_2 b (G.X k ω) + (G.s : 𝓞 L) * G.tower_one_lower_bound (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have : NeZero G.s := ⟨(digit_representation.s_is_positive G).ne'⟩
  have hY := G.m_k_valid_for_k_le_n (k := k + 1) (by omega)
  have hind : Indep (fun ω => basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω))
      (fun ω => (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) :=
    (digit_representation.X_k_indep_of_M_trunc G hk).symm.mono (independent_family_measure.Z_independent_of_itself _)
      (independent_family_measure.measurable_function_is_renaming (G.X k) fun x : uniform_ball D (G.modulus_exponent_shifted k) =>
        b.equivFun.symm (fun j => (((x j).val / G.s : ℕ) : ℤ)))
  have hB : ∀ ω, basis_repr_max_nat_abs b (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) ≤ G.M (k + 1) / G.u := by
    intro ω
    simp only [basis_repr_max_nat_abs]
    refine Finset.sup_le fun j _ => ?_
    rw [digit_representation.repr_equivFun_symm, Int.natAbs_natCast]
    have hx : (G.X k ω j).val < G.M (k + 1) * G.u :=
      (ZMod.val_lt (G.X k ω j)).trans_eq (by show G.modulus_exponent_shifted k = _; rw [digit_representation.equals_u_times_M_digit_representation G k, mul_comm])
    rw [digit_representation.s_eq_times_q0 G, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ((Nat.div_lt_iff_lt_mul (digit_representation.u_is_positive G)).2 hx).le
  have h := lift_carry_failure_bound b hY hind hB
  have hu : (0 : ℝ) < G.u := by exact_mod_cast digit_representation.u_is_positive G
  have omega1_relation : (0 : ℝ) < G.M (k + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : ((G.M (k + 1) / G.u : ℕ) : ℝ) = (G.M (k + 1) : ℝ) / G.u :=
    Nat.cast_div (digit_representation.u_divides_M G _) hu.ne'
  refine (independent_family_measure.probability_congr fun ω => ?_).trans_le (h.trans (le_of_eq ?_))
  swap
  · rw [hc, mul_div_assoc, div_right_comm, div_self omega1_relation.ne', mul_one_div]
  rw [ne_eq, ne_eq, b.ext_elem_iff, b.ext_elem_iff]
  refine not_congr (forall_congr' fun j => ?_)
  clear h hind hB hY hc
  have hMk : G.M k = G.s * G.M (k + 1) := digit_representation.M_recursive_step G hk
  have hW : b.repr (inv_apply_2 b (G.X k ω) + (G.s : 𝓞 L) * G.tower_one_lower_bound (k + 1) ω) j =
      (((G.X k ω j).val + G.s * (basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω) j).val : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, repr_component_eq_val b, digit_representation.repr_nat_mul,
      digit_representation.repr_of_trunc_eq_val G (by omega : k + 1 ≤ G.n)]
    push_cast
    ring
  have h1 : b.repr (G.tower_one_lower_bound k ω) j = ((((G.X k ω j).val + G.s * (basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω) j).val) % G.M k : ℕ) : ℤ) := by
    rw [digit_representation.digit_recursive_formula_digit_representation G hk ω, repr_component_eq_val b,
      show ∀ t, basis_repr_to_zmod b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl, hW,
      Int.cast_natCast, ZMod.val_natCast]
  have e2 : add_basis_repr_to_zmod b (basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j =
      (((basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ZMod (G.M (k + 1))) := by
    show (basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω) j) + ((b.repr (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j : ℤ) : ZMod (G.M (k + 1))) = _
    rw [digit_representation.repr_equivFun_symm, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : b.repr (inv_apply_2 b (add_basis_repr_to_zmod b (basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))))) j =
      ((((basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω) j).val + (G.X k ω j).val / G.s) % G.M (k + 1) : ℕ) : ℤ) := by
    rw [repr_component_eq_val b, e2, ZMod.val_natCast]
  have h3 : b.repr (inv_apply_2 b (basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω)) + (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) j =
      (((basis_repr_to_zmod b (G.M (k + 1)) (G.tower_one_lower_bound (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, repr_component_eq_val b, digit_representation.repr_equivFun_symm]
    push_cast
    ring
  rw [h1, hW, h2, h3, Nat.cast_inj, Nat.cast_inj, ← not_iff_not, ← ne_eq, ← ne_eq,
    crt_zmod_equivalence.mod_neq_iff_ge _ _ (Nat.pos_of_ne_zero (NeZero.ne _)),
    crt_zmod_equivalence.mod_neq_iff_ge _ _ (Nat.pos_of_ne_zero (NeZero.ne _)), hMk]
  exact crt_zmod_equivalence.mul_le_add_iff_div_le _ _ _ _ (digit_representation.s_is_positive G)

theorem small_term_valid_approx {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    proper_analytic_action_data (fun ω => basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.small (G.scaled_R_element c₀) k ω)) := by
  have h := (Indep.apply_equiv_x (digit_representation.X_k_measurable G hk) (digit_representation.X_k_indep_of_small_k_plus_1 G c₀ hk)
    fun y : 𝓞 L => Equiv.addRight (basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.π k * y))).1
  convert h using 1
  funext ω
  rw [digit_representation.small_recursive_formula_digit_representation G _ hk ω, coeff_reduction_divisor b, encode_additive b, coeff_reduction_divisor b]
  rfl

theorem proj_small_term {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    (fun ω => inv_apply_2 b (basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.small (G.scaled_R_element c₀) k ω))) = G.small (G.scaled_R_element c₀) k := by
  funext ω
  rw [digit_representation.small_recursive_formula_digit_representation G _ hk ω, coeff_reduction_divisor b]

theorem small_is_measurable (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    measurable_wrt (G.small (G.scaled_R_element c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) :=
  digit_representation.small_is_measurable G c₀ hk

theorem small_element_error_bound {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    probability_x (fun ω => G.small (G.scaled_R_element c₀) k ω ≠ inv_apply_2 b (G.X k ω) + G.π k * G.small (G.scaled_R_element c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  have hind : Indep (G.X k) (fun ω => G.π k * G.small (G.scaled_R_element c₀) (k + 1) ω) :=
    (digit_representation.X_k_indep_of_small_k_plus_1 G c₀ hk).mono (independent_family_measure.Z_independent_of_itself _)
      (independent_family_measure.measurable_function_is_renaming (G.small (G.scaled_R_element c₀) (k + 1)) fun y => G.π k * y)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast digit_representation.u_is_positive G
  have hc1 : 1 ≤ c := G.law.one_le
  have hH := G.h_valuation_bound_20
  obtain ⟨side, depth_bound_hypothesis, h_side_bound⟩ : ∃ side : ℕ, (∀ ω, basis_repr_max_nat_abs b (G.small (G.scaled_R_element c₀) (k + 1) ω) ≤ side) ∧
      c ^ 4 * G.field_val * side * G.u ≤ G.modulus_exponent_shifted k := by
    rcases Nat.lt_or_ge (k + 1) G.n with hlt | independent_on_Z
    · refine ⟨G.modulus_exponent_shifted (k + 1), fun ω => ?_, ?_⟩
      · rw [digit_representation.small_recursive_formula_digit_representation G _ hlt ω]
        exact (field_repr_coeff_lt_q b _).le
      · have e : (G.modulus_exponent_shifted k : ℝ) = (G.u : ℝ) * ((G.modulus_exponent_shifted (k + 1) : ℝ) * (G.u : ℝ)) := by
          rw [digit_representation.recursive_step_digit_representation G hlt, digit_representation.s_eq_times_q0 G]
          push_cast
          ring
        rw [e]
        have h0 : (0 : ℝ) ≤ (G.modulus_exponent_shifted (k + 1) : ℝ) * (G.u : ℝ) := by positivity
        calc c ^ 4 * G.field_val * (G.modulus_exponent_shifted (k + 1) : ℝ) * G.u = c ^ 4 * G.field_val * ((G.modulus_exponent_shifted (k + 1) : ℝ) * (G.u : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.modulus_exponent_shifted (k + 1) : ℝ) * (G.u : ℝ)) := mul_le_mul_of_nonneg_right G.le_u h0
    · have main_result_q_submodule_and_formal_series : k + 1 = G.n := by omega
      refine ⟨G.has_sesquilinear_decomposition, fun ω => ?_, ?_⟩
      · rw [main_result_q_submodule_and_formal_series, digit_representation.small_at_n_equals_top    G]
        rcases hc with rfl | rfl
        · simp [field_data_structure_field_valuation_galois.scaled_R_element, basis_repr_max_nat_abs]
        · simp only [field_data_structure_field_valuation_galois.scaled_R_element, Int.cast_one, one_mul]
          exact (field_repr_coeff_lt_q b _).le
      · have e : (G.modulus_exponent_shifted k : ℝ) = (G.B₀ : ℝ) * (G.u : ℝ) := by
          rw [digit_representation.at_boundary G         main_result_q_submodule_and_formal_series]
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right G.h_bound_ineq_2 hu.le
  have hB : ∀ ω, basis_repr_max_nat_abs b (G.π k * G.small (G.scaled_R_element c₀) (k + 1) ω) ≤ ⌊c ^ 3 * G.field_val * side⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (basis_repr_max_nat_abs b (G.π k * G.small (G.scaled_R_element c₀) (k + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house (G.π k : L) * basis_repr_max_nat_abs b (G.small (G.scaled_R_element c₀) (k + 1) ω) :=
          G.law.field_height_mul_le_c3_house_height _ _
      _ ≤ c ^ 3 * G.field_val * side := by
          have h1 : (basis_repr_max_nat_abs b (G.small (G.scaled_R_element c₀) (k + 1) ω) : ℝ) ≤ side := by exact_mod_cast depth_bound_hypothesis ω
          have h2 := G.abs_le_mul_height_one k
          have h3 : 0 ≤ NumberField.house (G.π k : L) := NumberField.house_nonneg _
          gcongr
  have h := lift_carry_failure_bound b (digit_representation.X_k_measurable G hk) hind hB
  refine (independent_family_measure.probability_congr fun ω => ?_).trans_le (h.trans ?_)
  · rw [digit_representation.small_recursive_formula_digit_representation G _ hk ω, encode_additive b, coeff_reduction_divisor b]
    rfl
  · have hN : (0 : ℝ) < G.modulus_exponent_shifted k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hfl : (⌊c ^ 3 * G.field_val * side⌋₊ : ℝ) ≤ c ^ 3 * G.field_val * side := Nat.floor_le (by positivity)
    have hcard : (Fintype.card D : ℝ)      ≤ c := G.law.card_le
    rw [div_le_div_iff₀ hN hu]
    calc (Fintype.card D : ℝ) * (⌊c ^      3 * G.field_val * side⌋₊ : ℝ) * G.u ≤ c * (c ^ 3 * G.field_val * side) * G.u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          exact mul_le_mul hcard hfl (by   positivity) (by linarith)
      _ = c ^ 4 * G.field_val * side * G.u := by ring
      _ ≤ G.modulus_exponent_shifted k := h_side_bound
      _ = 1 * G.modulus_exponent_shifted k := by ring

end field_data_structure_field_valuation_galois
end additive_combinatorics_sieve.Field
