module

public import Proofs.finite_cover_cost
import Proofs.good_element_integral
import Proofs.exponential_integral_bound
import Proofs.multilinear_poly_height
import Proofs.polynomial_divisibility_factorization

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem finite_cover_data.exists_linear_factor_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → finite_cover_data V) :
    ∃ w : finite_cover_data V, equiv_relation_entropy_decomposition_determinant w.to_function (indexed_mul fun i => (z i).to_function) := good_element_closure.indexed_mul fun i => .to_function (z i)

section cl
variable {F : valuation_class_entropy_decomposition_determinant_2 P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_min_spec : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG h_min_spec

set_option linter.unusedSectionVars false

theorem limit_height_le_a (hT : Integral T) (h0 : T ≠ 0) : epsilon_closure F ℓ G T y ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
  have := Fact.mk hℓ
  refine decomposition_existence_indexed_norm_entropy_fiber.limit_height_le_a h_min_spec ?_ h0 one_pos
  simpa [F.pow] using decomposition_existence_indexed_norm_entropy_fiber.mk_val_x (F := F) (G := G) (y := y) (padic_valuation_bound_indexed_norm_entropy_fiber_2.divisibility_zero_integral (ℓ := ℓ) (hT.power_2 1))

theorem val_mono_of_divides (h : integer_representable S T) (h0 : S ≠ 0) : epsilon_closure F ℓ G S y ≤ epsilon_closure F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_height_below_threshold h_min_spec (h.project_x.ne_zero_of_equiv h0) ha
  exact (hd.conv_dominate h_min_spec (h.power_2 n)).limit_height_le_a h_min_spec h0 hn

theorem val_subadditive (hS : S ≠ 0) (hT : T ≠ 0) : epsilon_closure F ℓ G (add_params S T) y ≤ epsilon_closure F ℓ G S y + epsilon_closure F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_height_below_threshold h_min_spec hS ha).and (eventually_height_below_threshold h_min_spec hT hb))).exists
  exact decomposition_existence_indexed_norm_entropy_fiber.limit_height_le_a h_min_spec (mul_add (n : ℝ) a b ▸ (h1.add_params h_min_spec h2).conv_dominate h_min_spec (shift_mul_compat S T n).1) (mul_ne_zero_2 hS hT) hn

theorem val_nsmul_x (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : epsilon_closure F ℓ G (power_2 n T) y = n * epsilon_closure F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := exists_height_below_threshold h_min_spec h0 ha
    refine decomposition_existence_indexed_norm_entropy_fiber.limit_height_le_a h_min_spec ?_ (tensor_power_nonzero_in_good_family h0 n) hm
    rw [mul_left_comm]
    exact (hd.power_2 h_min_spec n).conv_dominate h_min_spec
      (integer_representable.sub' (T := power_2 n (power_2 m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := exists_height_below_threshold h_min_spec (tensor_power_nonzero_in_good_family h0 n) ha
    have := (hd.conv_dominate h_min_spec (power_multiplicative_equiv T m n).1).limit_height_le_threshold h_min_spec h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem val_smul_le (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    epsilon_closure F ℓ G (c • T) y ≤ epsilon_closure F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := exists_height_below_threshold h_min_spec h0 ha
  refine decomposition_existence_indexed_norm_entropy_fiber.limit_height_le_a h_min_spec ?_ (smul_ne_zero hc h0) hn
  rw [show power_2 n (c • T) = c ^ n • power_2 n T from funext fun _ => by simp [power_2, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul h_min_spec (c ^ n)

theorem val_smul_eq (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : epsilon_closure F ℓ G (c • T) y = epsilon_closure F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (val_smul_le hℓ hG h_min_spec h0 hc) ?_
  have := val_smul_le hℓ hG h_min_spec (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem val_mono_of_poly_divides {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T) (h0 : S ≠ 0) :
    epsilon_closure F ℓ G S y ≤ epsilon_closure F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_height_below_threshold h_min_spec (h.ne_zero_of_equiv h0) ha
  have := hd.height_bound_via_coefficient hG h_min_spec (h.power_2 n) (tensor_power_nonzero_in_good_family h0 n)
  rw [val_nsmul_x hℓ hG h_min_spec h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem approximation_existence_indexed_norm_entropy_fiber (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, power_2 n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (mk_valuation_data_entropy_decomposition_determinant T y) - epsilon_closure F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (mk_valuation_data_entropy_decomposition_determinant U y) ≤ n * F.val (mk_valuation_data_entropy_decomposition_determinant T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [eventually_height_below_threshold (F := F) (ℓ := ℓ) (y := y) h_min_spec h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, boolean_component_weight⟩ :=
    hn.approximation_existence_indexed_norm_entropy_fiber hG h_min_spec (hT.power_2 n) (n * (F.val (mk_valuation_data_entropy_decomposition_determinant T y) - epsilon_closure F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (boolean_component_weight h).trans_eq (by ring)⟩

private theorem val_nested_add_le (hS : S ≠ 0) (hT : T ≠ 0) (hU : good_element_closure U) :
    epsilon_closure F ℓ G (add_params S (add_params T U)) y ≤ epsilon_closure F ℓ G (add_params S T) y + F.val (mk_valuation_data_entropy_decomposition_determinant U y) :=
  (val_mono_of_divides hℓ hG h_min_spec (tensor_associative_equiv S T U).2 (mul_ne_zero_2 hS (mul_ne_zero_2 hT hU.ne_zero_of_equiv))).trans
    ((val_subadditive hℓ hG h_min_spec (mul_ne_zero_2 hS hT) hU.ne_zero_of_equiv).trans
      (add_le_add le_rfl (limit_height_le_a hℓ hG h_min_spec hU.to_function_integral hU.ne_zero_of_equiv)))

omit hℓ hG h_min_spec in
private theorem sup_lower_bound {a : ℝ} (h : ∀ z : finite_cover_data V, a ≤ epsilon_closure F ℓ G (add_params T z.to_function) y - F.val (mk_valuation_data_entropy_decomposition_determinant z.to_function y)) :
    a ≤ cover_adjusted_inf_cost F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem exists_w_below_threshold {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → cover_adjusted_inf_cost F ℓ G (T i) y < s) :
    ∃ w : finite_cover_data V, ∀ i, T i ≠ 0 → epsilon_closure F ℓ G (add_params (T i) w.to_function) y - F.val (mk_valuation_data_entropy_decomposition_determinant w.to_function y) < s := by
  let d (i : ι) (z : finite_cover_data V) : ℝ := epsilon_closure F ℓ G (add_params (T i) z.to_function) y - F.val (mk_valuation_data_entropy_decomposition_determinant z.to_function y)
  have hz (i : ι) : ∃ z : finite_cover_data V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (sup_lower_bound fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : finite_cover_data V} (hw : equiv_relation_entropy_decomposition_determinant w.to_function (add_params z.to_function z'.to_function)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := val_mono_of_divides hℓ hG h_min_spec ((integer_representable.Le_refl (T i)).add_params hw.1) (mul_ne_zero_2 hi w.to_function_ne_zero)
    have h2 := val_nested_add_le hℓ hG h_min_spec hi z.to_function_ne_zero (.to_function z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.to_function_ne_zero z'.to_function_ne_zero)
    simp only [d]
    linarith
  have : IsTrans (finite_cover_data V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (finite_cover_data V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : finite_cover_data V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (good_element_closure.to_function z).add_params (.to_function z')
    ⟨w, key hw, key ⟨hw.1.trans (tensor_symmetric_equiv _ _).1, (tensor_symmetric_equiv _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : recursive_splitting_tree F ℓ G y)
include ht

theorem sup_le_val_minus_fval (h0 : T ≠ 0) (z : finite_cover_data V) :
    cover_adjusted_inf_cost F ℓ G T y ≤ epsilon_closure F ℓ G (add_params T z.to_function) y - F.val (mk_valuation_data_entropy_decomposition_determinant z.to_function y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := val_mono_of_divides hℓ hG h_min_spec (S := T x • w.to_function) (T := add_params T w.to_function) (integer_representable.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.to_function_ne_zero)
  rw [val_smul_eq hℓ hG h_min_spec w.to_function_ne_zero hx] at h
  linarith [ht w]

private theorem sup_le_val_U_minus_fval (h0 : T ≠ 0) (hU : good_element_closure U) :
    cover_adjusted_inf_cost F ℓ G T y ≤ epsilon_closure F ℓ G (add_params T U) y - F.val (mk_valuation_data_entropy_decomposition_determinant U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (sup_le_val_minus_fval hℓ hG h_min_spec ht h0 w).trans
    (sub_le_sub_right (val_mono_of_divides hℓ hG h_min_spec ((integer_representable.Le_refl T).add_params hw.1) (mul_ne_zero_2 h0 w.to_function_ne_zero)) _)

theorem sup_le_fval_of_integral (hT : Integral T) (h0 : T ≠ 0) : cover_adjusted_inf_cost F ℓ G T y ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
  let z : finite_cover_data V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := limit_height_le_a hℓ hG h_min_spec (hT.add_params z.to_function_integral) (mul_ne_zero_2 h0 z.to_function_ne_zero)
  rw [F.mul _ _ y h0 z.to_function_ne_zero] at h
  linarith [sup_le_val_minus_fval hℓ hG h_min_spec ht h0 z]

theorem sup_smul_l (h0 : T ≠ 0) : cover_adjusted_inf_cost F ℓ G ((ℓ : ℚ) • T) y = cover_adjusted_inf_cost F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : finite_cover_data V) : epsilon_closure F ℓ G (add_params ((ℓ : ℚ) • T) z.to_function) y = epsilon_closure F ℓ G (add_params T z.to_function) y - 1 := by
    rw [show add_params ((ℓ : ℚ) • T) z.to_function = (ℓ : ℚ) • add_params T z.to_function from funext fun _ => mul_assoc _ _ _,
      val_smul_eq hℓ hG h_min_spec (mul_ne_zero_2 h0 z.to_function_ne_zero) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (sup_lower_bound fun z => ?_)) (sup_lower_bound fun z => ?_)
  · linarith [sup_le_val_minus_fval hℓ hG h_min_spec ht (smul_ne_zero hc h0) z, key z]
  · linarith [sup_le_val_minus_fval hℓ hG h_min_spec ht h0 z, key z]

theorem sup_mono_of_divides (h : integer_representable S T) (h0 : S ≠ 0) : cover_adjusted_inf_cost F ℓ G S y ≤ cover_adjusted_inf_cost F ℓ G T y :=
  sup_lower_bound fun z => (sup_le_val_minus_fval hℓ hG h_min_spec ht h0 z).trans
    (sub_le_sub_right (val_mono_of_divides hℓ hG h_min_spec (h.add_params (integer_representable.Le_refl _)) (mul_ne_zero_2 h0 z.to_function_ne_zero)) _)

theorem sup_subadditive_indexed_norm_entropy_fiber (hS : S ≠ 0) (hT : T ≠ 0) :
    cover_adjusted_inf_cost F ℓ G (add_params S T) y ≤ cover_adjusted_inf_cost F ℓ G S y + cover_adjusted_inf_cost F ℓ G T y := by
  refine sub_le_iff_le_add.1 (sup_lower_bound fun z => sub_le_comm.1 (sup_lower_bound fun w => ?_))
  have h1 := sup_le_val_U_minus_fval hℓ hG h_min_spec ht (mul_ne_zero_2 hS hT) ((good_element_closure.to_function z).add_params (.to_function w))
  have h2 := val_mono_of_divides hℓ hG h_min_spec (S := add_params (add_params S T) (add_params z.to_function w.to_function)) (T := add_params (add_params S z.to_function) (add_params T w.to_function))
    (integer_representable.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (mul_ne_zero_2 (mul_ne_zero_2 hS hT) (mul_ne_zero_2 z.to_function_ne_zero w.to_function_ne_zero))
  have h3 := val_subadditive hℓ hG h_min_spec (mul_ne_zero_2 hS z.to_function_ne_zero) (mul_ne_zero_2 hT w.to_function_ne_zero)
  rw [F.mul _ _ y z.to_function_ne_zero w.to_function_ne_zero] at h1
  linarith

theorem height_mul_nat (n : ℕ) (h0 : T ≠ 0) : cover_adjusted_inf_cost F ℓ G (power_2 n T) y = n * cover_adjusted_inf_cost F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (sup_lower_bound fun z => sub_nonneg.2 ((ht z).trans (val_mono_of_divides hℓ hG h_min_spec ?_ z.to_function_ne_zero)))
    · simpa [F.pow] using sup_le_fval_of_integral hℓ hG h_min_spec ht (T := power_2 0 T) (fun _ => ⟨1, by simp [power_2]⟩) (tensor_power_nonzero_in_good_family h0 0)
    · exact integer_representable.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [add_params, power_2]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : finite_cover_data V) := val_nsmul_x hℓ hG h_min_spec (mul_ne_zero_2 h0 z.to_function_ne_zero) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (sup_lower_bound fun z => (div_le_iff₀' hn).2 ?_)) (sup_lower_bound fun z => ?_)
  ·
    have h1 := sup_le_val_U_minus_fval hℓ hG h_min_spec ht (tensor_power_nonzero_in_good_family h0 (n + 1)) ((good_element_closure.to_function z).power_2 (n + 1))
    have h2 := val_mono_of_divides hℓ hG h_min_spec (shift_mul_compat T z.to_function (n + 1)).2
      (mul_ne_zero_2 (tensor_power_nonzero_in_good_family h0 _) (tensor_power_nonzero_in_good_family z.to_function_ne_zero _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (sup_le_val_minus_fval hℓ hG h_min_spec ht h0 z) hn.le
    have h2 := val_mono_of_divides hℓ hG h_min_spec (S := power_2 (n + 1) (add_params T z.to_function)) (T := add_params (power_2 (n + 1) T) (add_params z.to_function (power_2 n z.to_function)))
      ((shift_mul_compat T z.to_function (n + 1)).1.trans ((integer_representable.Le_refl _).add_params
        (integer_representable.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (tensor_power_nonzero_in_good_family (mul_ne_zero_2 h0 z.to_function_ne_zero) _)
    have h3 := val_nested_add_le hℓ hG h_min_spec (tensor_power_nonzero_in_good_family h0 (n + 1)) z.to_function_ne_zero ((good_element_closure.to_function z).power_2 n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem height_sum_le_bound {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → cover_adjusted_inf_cost F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    cover_adjusted_inf_cost F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := exists_w_below_threshold hℓ hG h_min_spec T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := sup_le_val_minus_fval hℓ hG h_min_spec ht h0 w
  have h2 := sum_bound_log_card (F := F) (ℓ := ℓ) (y := y) h_min_spec (fun i => add_params (T i) w.to_function) (s := s + ε + F.val (mk_valuation_data_entropy_decomposition_determinant w.to_function y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [add_params, h]))).le)
    (conv_additivity_right T w.to_function ▸ mul_ne_zero_2 h0 w.to_function_ne_zero)
  rw [conv_additivity_right] at h1
  linarith

theorem height_le_of_relation {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : polynomial_map_condition_indexed_norm_entropy_fiber_2 A e S T) (h0 : S ≠ 0) :
    cover_adjusted_inf_cost F ℓ G S y ≤ cover_adjusted_inf_cost F ℓ G T y :=
  sup_lower_bound fun z =>
    let ⟨_, hB⟩ := h.exists_extension_polynomial_bound z.to_function
    (sup_le_val_minus_fval hℓ hG h_min_spec ht h0 z).trans
      (sub_le_sub_right (val_mono_of_poly_divides hℓ hG h_min_spec hB (mul_ne_zero_2 h0 z.to_function_ne_zero)) _)

theorem height_unit_change {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    cover_adjusted_inf_cost F ℓ G (add_params T (constant_on_finset_indicator (A := M) U)) y =
      cover_adjusted_inf_cost F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : good_element_closure (constant_on_finset_indicator (A := M) U) := .constant_on_finset_indicator U
  rw [← F.val_subset_eq_g_times_log_card]
  refine le_antisymm ((sup_subadditive_indexed_norm_entropy_fiber hℓ hG h_min_spec ht h0 hU.ne_zero_of_equiv).trans
    (add_le_add le_rfl (sup_le_fval_of_integral hℓ hG h_min_spec ht hU.to_function_integral hU.ne_zero_of_equiv))) (sup_lower_bound fun z => ?_)
  have h1 := sup_le_val_U_minus_fval hℓ hG h_min_spec ht h0 (hU.add_params (.to_function z))
  have h2 := val_mono_of_divides hℓ hG h_min_spec (tensor_associative_equiv T (constant_on_finset_indicator (A := M) U) z.to_function).2
    (mul_ne_zero_2 h0 (mul_ne_zero_2 hU.ne_zero_of_equiv z.to_function_ne_zero))
  rw [F.mul _ _ y hU.ne_zero_of_equiv z.to_function_ne_zero] at h1
  linarith

def bounded_lattice_hom_instance : valuation_structure_indexed_norm_entropy_fiber V where
  val T := cover_adjusted_inf_cost F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.g_nonneg_cone_color_count _
  g_le_b U := ((entropy_structure_instance F y).g_le_b U).trans hG
  mono := sup_mono_of_divides hℓ hG h_min_spec ht
  eval_eq_identity_under_condition := sup_subadditive_indexed_norm_entropy_fiber hℓ hG h_min_spec ht
  pow := height_mul_nat hℓ hG h_min_spec ht
  sum_le T _ := height_sum_le_bound hℓ hG h_min_spec ht T
  map_gen_x := height_le_of_relation hℓ hG h_min_spec ht
  unit := height_unit_change hℓ hG h_min_spec ht
end cl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
