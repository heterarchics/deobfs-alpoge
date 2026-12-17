module

public import Proofs.padic_norm_entropy_filtration
import Proofs.good_element_closure
import Proofs.valuation_integral_approx
import Proofs.poly_product_height
import Proofs.polynomial_domination

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem finite_cover_data.exists_witness_with_property {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → finite_cover_data V) :
    ∃ w : finite_cover_data V, equiv_relation_entropy_decomposition_determinant w.to_function (indexed_mul fun i => (z i).to_function) :=
  good_element_closure.indexed_mul fun i => good_element_closure.to_function (z i)

section cl
variable {F : valuation_class_entropy_decomposition_determinant_3 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G)
  (h_min_spec : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG h_min_spec

set_option linter.unusedSectionVars false

theorem limit_height_le_a (hT : Integral T) (h0 : T ≠ 0) : epsilon_closure F ℓ G T y ≤ F.val (mk_problem_instance T y) := by
  haveI := Fact.mk hℓ
  exact bounded_padic_decomposition.limit_height_le_a h_min_spec (n := 1) (bounded_padic_decomposition.mono h_min_spec (bounded_padic_decomposition.has_integral_bound_dom h_min_spec (base_case_shift_eq T).1
    (bounded_padic_decomposition.make_val_from_sign_int (padic_valuation_bound_indexed_norm_entropy_fiber_3.integral_implies_divisibility_zero hT))) (by simp)) h0 one_pos

theorem monotone_in_subring (h : integer_factorizable S T) (h0 : S ≠ 0) : epsilon_closure F ℓ G S y ≤ epsilon_closure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := sublinear_exists_below_threshold h_min_spec (h.lift_to_power.equiv_nonzero_T h0) ha
  exact (hd.has_integral_bound_dom h_min_spec (h.power_2 n)).limit_height_le_a h_min_spec h0 hn

theorem subadditivity_indexed_norm_entropy_fiber_3 (hS : S ≠ 0) (hT : T ≠ 0) :
    epsilon_closure F ℓ G (of_product S T) y ≤ epsilon_closure F ℓ G S y + epsilon_closure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := half_pos hε
  obtain ⟨n, hn, hS', hT'⟩ := ((eventually_gt_atTop 0).and
    ((sublinear_eventually_below_threshold h_min_spec hS (lt_add_of_pos_right (epsilon_closure F ℓ G S y) h2)).and
    (sublinear_eventually_below_threshold h_min_spec hT (lt_add_of_pos_right (epsilon_closure F ℓ G T y) h2)))).exists
  have := (bounded_padic_decomposition.has_integral_bound_dom h_min_spec (shift_mul_compat S T n).1 (hS'.of_product h_min_spec hT')).mono h_min_spec (mul_add _ _ _).symm.le
  linarith [this.limit_height_le_a h_min_spec (mul_ne_zero_2 hS hT) hn]

theorem homogeneity_natural (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) :
    epsilon_closure F ℓ G (power_2 n T) y = n * epsilon_closure F ℓ G T y := by
  haveI := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · obtain ⟨m, hm, hd⟩ :=
      sublinear_exists_below_threshold h_min_spec h0 (lt_add_of_pos_right (epsilon_closure F ℓ G T y) (div_pos hε hn'))
    have := bounded_padic_decomposition.has_integral_bound_dom h_min_spec (S := power_2 m (power_2 n T)) (T := power_2 n (power_2 m T))
      (integer_factorizable.sub' (fun _ x i j => x j i) fun _ => Finset.prod_comm) (hd.power_2 h_min_spec n)
    have := (this.mono h_min_spec (mul_left_comm _ _ _).le).limit_height_le_a h_min_spec (tensor_power_nonzero h0 n) hm
    rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at this
  · obtain ⟨m, hm, hd⟩ := sublinear_exists_below_threshold h_min_spec (tensor_power_nonzero h0 n) ha
    have := (bounded_padic_decomposition.has_integral_bound_dom h_min_spec (power_multiplicative_equiv T m n).1 hd).sublinear_lower_bound h_min_spec h0
    exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact_mod_cast this) (Nat.cast_pos.2 hm)

private theorem scalar_mul_inequality (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    epsilon_closure F ℓ G (c • T) y ≤ epsilon_closure F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hd⟩ := sublinear_exists_below_threshold h_min_spec h0 (lt_add_of_pos_right (epsilon_closure F ℓ G T y) hε)
  have := (hd.smul h_min_spec (c ^ n)).mono h_min_spec
    (s := n * (epsilon_closure F ℓ G T y + ε - padicValRat ℓ c))
    (le_of_eq (by rw [padicValRat.pow]; push_cast; ring))
  rw [show c ^ n • power_2 n T = power_2 n (c • T) from funext fun _ => by
    simp [power_2, Finset.prod_mul_distrib]] at this
  linarith [this.limit_height_le_a h_min_spec (smul_ne_zero hc h0) hn]

theorem scalar_mul_equality (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    epsilon_closure F ℓ G (c • T) y = epsilon_closure F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_antisymm (scalar_mul_inequality hℓ hG h_min_spec h0 hc) ?_
  have := scalar_mul_inequality hℓ hG h_min_spec (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv] at this
  push_cast at this
  linarith

private theorem monotone_via_polynomial {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T)
    (h0 : S ≠ 0) :
    epsilon_closure F ℓ G S y ≤ epsilon_closure F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := sublinear_exists_below_threshold h_min_spec (h.equiv_nonzero_T h0) ha
  have := bounded_padic_decomposition.height_lower_bound_nonzero hG h_min_spec (h.power_2 n) (tensor_power_nonzero h0 n) hd
  rw [homogeneity_natural hℓ hG h_min_spec h0 hn] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 hn)

theorem integral_approximation_existence (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧
      (∀ x, ∃ k : ℤ, power_2 n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (mk_problem_instance T y) - epsilon_closure F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (mk_problem_instance U y) ≤ n * F.val (mk_problem_instance T y) - η) := by
  haveI := Fact.mk hℓ
  filter_upwards [sublinear_eventually_below_threshold h_min_spec h0 (lt_add_of_pos_right (epsilon_closure F ℓ G T y) hε)] with n hd η
  exact (hd.integral_approximation_existence hG h_min_spec (hT.power_2 n) _).imp fun b ⟨U, hU, hc, hb, boolean_component_weight⟩ =>
    ⟨U, hU, hc, hb, fun h => (boolean_component_weight h).trans_eq (by ring)⟩

private theorem nested_subadditivity (hS : S ≠ 0) (hT : T ≠ 0) (hU : good_element_closure U) :
    epsilon_closure F ℓ G (of_product S (of_product T U)) y ≤ epsilon_closure F ℓ G (of_product S T) y + F.val (mk_problem_instance U y) := by
  linarith [monotone_in_subring hℓ hG h_min_spec (tensor_associative_equiv S T U).2 (mul_ne_zero_2 hS (mul_ne_zero_2 hT hU.equiv_nonzero_T)),
    subadditivity_indexed_norm_entropy_fiber_3 hℓ hG h_min_spec (mul_ne_zero_2 hS hT) hU.equiv_nonzero_T, limit_height_le_a hℓ hG h_min_spec hU.filtration_element_integral hU.equiv_nonzero_T]

omit hℓ hG h_min_spec in
private theorem lower_bound_implies_def_bound {a : ℝ}
    (h : ∀ z : finite_cover_data V, a ≤ epsilon_closure F ℓ G (of_product T z.to_function) y - F.val (mk_problem_instance z.to_function y)) :
    a ≤ cover_adjusted_inf_cost F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact h z)

private theorem exists_simultaneous_bound {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → cover_adjusted_inf_cost F ℓ G (T i) y < s) :
    ∃ w : finite_cover_data V, ∀ i, T i ≠ 0 →
      epsilon_closure F ℓ G (of_product (T i) w.to_function) y - F.val (mk_problem_instance w.to_function y) < s := by
  let d : ι → finite_cover_data V → ℝ := fun i z => epsilon_closure F ℓ G (of_product (T i) z.to_function) y - F.val (mk_problem_instance z.to_function y)
  have hz : ∀ i, ∃ z : finite_cover_data V, T i ≠ 0 → d i z < s := fun i => by
    by_contra! hc
    exact (h i (hc ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (lower_bound_implies_def_bound fun z => (hc z).2)
  choose z hz using hz
  have key : ∀ i, T i ≠ 0 → ∀ a b w : finite_cover_data V, equiv_relation_entropy_decomposition_determinant w.to_function (of_product a.to_function b.to_function) → d i w ≤ d i a :=
      fun i hi a b w e => by
    simp only [d]
    linarith [monotone_in_subring hℓ hG h_min_spec (integer_factorizable.of_product (integer_factorizable.norm_self_le (T i)) e.1) (mul_ne_zero_2 hi w.nonzero_coeff_implies_total_nonzero),
      nested_subadditivity hℓ hG h_min_spec hi a.nonzero_coeff_implies_total_nonzero (good_element_closure.to_function b), F.lift_to_power e.2.lift_to_power y,
      F.mul _ _ y a.nonzero_coeff_implies_total_nonzero b.nonzero_coeff_implies_total_nonzero]
  let r : finite_cover_data V → finite_cover_data V → Prop := fun a b => ∀ i, T i ≠ 0 → d i b ≤ d i a
  haveI : IsTrans (finite_cover_data V) r := ⟨fun a b c h1 h2 i hi => (h2 i hi).trans (h1 i hi)⟩
  haveI : Nonempty (finite_cover_data V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed r id := fun a b => by
    obtain ⟨w, e⟩ := good_element_closure.of_product (good_element_closure.to_function a) (good_element_closure.to_function b)
    exact ⟨w, (key · · a b w e),
      (key · · b a w ⟨e.1.trans (tensor_symmetric_equiv _ _).1, (tensor_symmetric_equiv _ _).1.trans e.2⟩)⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : chain_and_tails_property F ℓ G y)
include ht

theorem def_is_lower_bound (h0 : T ≠ 0) (z : finite_cover_data V) :
    cover_adjusted_inf_cost F ℓ G T y ≤ epsilon_closure F ℓ G (of_product T z.to_function) y - F.val (mk_problem_instance z.to_function y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have := monotone_in_subring hℓ hG h_min_spec (S := T x • w.to_function) (T := of_product T w.to_function)
    (integer_factorizable.sub' (fun v a => (x v, a)) fun _ => by simp [of_product])
    (smul_ne_zero hx w.nonzero_coeff_implies_total_nonzero)
  rw [scalar_mul_equality hℓ hG h_min_spec w.nonzero_coeff_implies_total_nonzero hx] at this
  linarith [ht w]

private theorem def_bound_special_element (h0 : T ≠ 0) (hU : good_element_closure U) :
    cover_adjusted_inf_cost F ℓ G T y ≤ epsilon_closure F ℓ G (of_product T U) y - F.val (mk_problem_instance U y) := by
  obtain ⟨w, e⟩ := hU
  linarith [monotone_in_subring hℓ hG h_min_spec (integer_factorizable.of_product (integer_factorizable.norm_self_le T) e.1) (mul_ne_zero_2 h0 w.nonzero_coeff_implies_total_nonzero),
    def_is_lower_bound hℓ hG h_min_spec ht h0 w, F.congr e y]

theorem integral_upper_bound_indexed_norm_entropy_fiber (hT : Integral T) (h0 : T ≠ 0) : cover_adjusted_inf_cost F ℓ G T y ≤ F.val (mk_problem_instance T y) := by
  let z : finite_cover_data V := ⟨0, Fin.elim0, Fin.elim0⟩
  linarith [def_is_lower_bound hℓ hG h_min_spec ht h0 z, F.mul T z.to_function y h0 z.nonzero_coeff_implies_total_nonzero,
    limit_height_le_a hℓ hG h_min_spec (hT.of_product z.filtration_element_integral) (mul_ne_zero_2 h0 z.nonzero_coeff_implies_total_nonzero)]

theorem scalar_l_shift (h0 : T ≠ 0) : cover_adjusted_inf_cost F ℓ G ((ℓ : ℚ) • T) y = cover_adjusted_inf_cost F ℓ G T y - 1 := by
  have nonneg_l : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hk (z : finite_cover_data V) :
      epsilon_closure F ℓ G (of_product ((ℓ : ℚ) • T) z.to_function) y = epsilon_closure F ℓ G (of_product T z.to_function) y - 1 := by
    rw [show of_product ((ℓ : ℚ) • T) z.to_function = (ℓ : ℚ) • of_product T z.to_function from
        funext fun _ => by simp [of_product, mul_assoc],
      scalar_mul_equality hℓ hG h_min_spec (mul_ne_zero_2 h0 z.nonzero_coeff_implies_total_nonzero) nonneg_l, padicValRat.self hℓ.one_lt]
    simp
  refine le_antisymm (le_sub_iff_add_le.2 (lower_bound_implies_def_bound fun z => ?_)) (lower_bound_implies_def_bound fun z => ?_) <;>
    linarith [hk z, def_is_lower_bound hℓ hG h_min_spec ht (smul_ne_zero nonneg_l h0) z, def_is_lower_bound hℓ hG h_min_spec ht h0 z]

theorem height_monotone_indexed_norm_entropy_fiber (h : integer_factorizable S T) (h0 : S ≠ 0) : cover_adjusted_inf_cost F ℓ G S y ≤ cover_adjusted_inf_cost F ℓ G T y :=
  lower_bound_implies_def_bound fun z => by
    linarith [def_is_lower_bound hℓ hG h_min_spec ht h0 z,
      monotone_in_subring hℓ hG h_min_spec (integer_factorizable.of_product h (integer_factorizable.norm_self_le z.to_function)) (mul_ne_zero_2 h0 z.nonzero_coeff_implies_total_nonzero)]

theorem height_subadditive_indexed_norm_entropy_fiber (hS : S ≠ 0) (hT : T ≠ 0) :
    cover_adjusted_inf_cost F ℓ G (of_product S T) y ≤ cover_adjusted_inf_cost F ℓ G S y + cover_adjusted_inf_cost F ℓ G T y :=
  sub_le_iff_le_add.1 <| lower_bound_implies_def_bound fun z => sub_le_comm.1 <| lower_bound_implies_def_bound fun w => by
    linarith [def_bound_special_element hℓ hG h_min_spec ht (mul_ne_zero_2 hS hT) ((good_element_closure.to_function z).of_product (good_element_closure.to_function w)),
      monotone_in_subring hℓ hG h_min_spec (S := of_product (of_product S T) (of_product z.to_function w.to_function)) (T := of_product (of_product S z.to_function) (of_product T w.to_function))
        (integer_factorizable.sub' (fun _ p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) fun _ => by simp only [of_product]; ring)
        (mul_ne_zero_2 (mul_ne_zero_2 hS hT) (mul_ne_zero_2 z.nonzero_coeff_implies_total_nonzero w.nonzero_coeff_implies_total_nonzero)),
      subadditivity_indexed_norm_entropy_fiber_3 hℓ hG h_min_spec (mul_ne_zero_2 hS z.nonzero_coeff_implies_total_nonzero) (mul_ne_zero_2 hT w.nonzero_coeff_implies_total_nonzero),
      F.mul z.to_function w.to_function y z.nonzero_coeff_implies_total_nonzero w.nonzero_coeff_implies_total_nonzero]

theorem height_nsmul (n : ℕ) (h0 : T ≠ 0) : cover_adjusted_inf_cost F ℓ G (power_2 n T) y = n * cover_adjusted_inf_cost F ℓ G T y := by
  rcases n with _ | n
  · refine le_antisymm ?_ (lower_bound_implies_def_bound fun z => ?_)
    · simpa [F.pow] using
        integral_upper_bound_indexed_norm_entropy_fiber hℓ hG h_min_spec ht (T := power_2 0 T) (fun _ => ⟨1, by simp [power_2]⟩) (tensor_power_nonzero h0 0)
    · push_cast
      linarith [ht z, monotone_in_subring hℓ hG h_min_spec (S := z.to_function) (T := of_product (power_2 0 T) z.to_function)
        (integer_factorizable.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [of_product, power_2]) z.nonzero_coeff_implies_total_nonzero]
  have hm' : (0 : ℝ) < ↑(n + 1) := by positivity
  refine le_antisymm ((div_le_iff₀' hm').1 (lower_bound_implies_def_bound fun z => ?_)) (lower_bound_implies_def_bound fun z => ?_)
  · rw [div_le_iff₀ hm']
    linarith [def_bound_special_element hℓ hG h_min_spec ht (tensor_power_nonzero h0 (n + 1)) ((good_element_closure.to_function z).power_2 (n + 1)),
      monotone_in_subring hℓ hG h_min_spec (shift_mul_compat T z.to_function (n + 1)).2
        (mul_ne_zero_2 (tensor_power_nonzero h0 _) (tensor_power_nonzero z.nonzero_coeff_implies_total_nonzero _)),
      homogeneity_natural hℓ hG h_min_spec (mul_ne_zero_2 h0 z.nonzero_coeff_implies_total_nonzero) n.succ_pos, F.pow z.to_function y (n + 1)]
  · have := mul_le_mul_of_nonneg_left (def_is_lower_bound hℓ hG h_min_spec ht h0 z) hm'.le
    have := homogeneity_natural hℓ hG h_min_spec (mul_ne_zero_2 h0 z.nonzero_coeff_implies_total_nonzero) n.succ_pos
    have := monotone_in_subring hℓ hG h_min_spec (S := power_2 (n + 1) (of_product T z.to_function))
      (T := of_product (power_2 (n + 1) T) (of_product z.to_function (power_2 n z.to_function)))
      (integer_factorizable.sub' (fun _ x => (fun i => (x i).1, (x 0).2, fun j => (x j.succ).2)) fun _ => by
        simp only [power_2, of_product, Fin.prod_univ_succ, Finset.prod_mul_distrib])
      (tensor_power_nonzero (mul_ne_zero_2 h0 z.nonzero_coeff_implies_total_nonzero) _)
    push_cast at *
    linarith [nested_subadditivity hℓ hG h_min_spec (tensor_power_nonzero h0 (n + 1)) z.nonzero_coeff_implies_total_nonzero ((good_element_closure.to_function z).power_2 n),
      F.pow z.to_function y n]

theorem height_sum_bound_indexed_norm_entropy_fiber {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → cover_adjusted_inf_cost F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    cover_adjusted_inf_cost F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := exists_simultaneous_bound hℓ hG h_min_spec T
    fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have := sublinear_sum_asymptotic_bound h_min_spec (fun i => of_product (T i) w.to_function) (s := s + ε + F.val (mk_problem_instance w.to_function y))
    (fun i hi => by
      linarith [hw i fun h => hi (by ext; simp [h, of_product])])
    (by rw [← additive_function_distributes_over_sum T w.to_function]; exact mul_ne_zero_2 h0 w.nonzero_coeff_implies_total_nonzero)
  rw [← additive_function_distributes_over_sum T w.to_function] at this
  linarith [def_is_lower_bound hℓ hG h_min_spec ht h0 w]

theorem height_monotone_poly {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : polynomial_map_condition_indexed_norm_entropy_fiber_3 A e S T)
    (h0 : S ≠ 0) :
    cover_adjusted_inf_cost F ℓ G S y ≤ cover_adjusted_inf_cost F ℓ G T y :=
  lower_bound_implies_def_bound fun z => by
    obtain ⟨B, hB⟩ := h.polynomial_relation_preserved_under_extension z.to_function
    linarith [def_is_lower_bound hℓ hG h_min_spec ht h0 z, monotone_via_polynomial hℓ hG h_min_spec hB (mul_ne_zero_2 h0 z.nonzero_coeff_implies_total_nonzero)]

theorem height_complement_exact {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V)
    (h0 : T ≠ 0) :
    cover_adjusted_inf_cost F ℓ G (of_product T (of_finset_x (A := M) U)) y =
      cover_adjusted_inf_cost F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hu := F.subset_uniform_entropy (A := M) U y
  have hu0 := basis_element_nonzero_entropy_decomposition_determinant (A := M) U
  refine le_antisymm ?_ (lower_bound_implies_def_bound fun z => ?_)
  · linarith [height_subadditive_indexed_norm_entropy_fiber hℓ hG h_min_spec ht h0 hu0, integral_upper_bound_indexed_norm_entropy_fiber hℓ hG h_min_spec ht (basis_element_integral (A := M) U) hu0]
  · linarith [monotone_in_subring hℓ hG h_min_spec (tensor_associative_equiv T (of_finset_x (A := M) U) z.to_function).2
        (mul_ne_zero_2 h0 (mul_ne_zero_2 hu0 z.nonzero_coeff_implies_total_nonzero)),
      def_bound_special_element hℓ hG h_min_spec ht h0 ((good_element_closure.of_finset_x (M := M) U).of_product (good_element_closure.to_function z)),
      F.mul _ _ y hu0 z.nonzero_coeff_implies_total_nonzero]

def bounded_lattice_hom_instance : height_function_structure_indexed_norm_entropy_fiber V where
  val T := cover_adjusted_inf_cost F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.g_is_nonneg _
  g_le_b U := ((entropy_structure_instance F y).g_le_b U).trans hG
  mono := height_monotone_indexed_norm_entropy_fiber hℓ hG h_min_spec ht
  eval_eq_identity_under_condition := height_subadditive_indexed_norm_entropy_fiber hℓ hG h_min_spec ht
  pow := height_nsmul hℓ hG h_min_spec ht
  sum_le T _ := height_sum_bound_indexed_norm_entropy_fiber hℓ hG h_min_spec ht T
  map_gen_x := height_monotone_poly hℓ hG h_min_spec ht
  unit := height_complement_exact hℓ hG h_min_spec ht
end cl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
