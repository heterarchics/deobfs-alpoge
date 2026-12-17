module

public import Proofs.cone_pairing_decomposition

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
open normed_smul_metric_space

section height_data_structure_ultrafilter_limit_independence
variable {ι : Type} {n : ℕ}
def computable_list_tail (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem gaussian_rel_value_sup_inf_decomp (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : computable_list_tail (A + B) l m = computable_list_tail A l m + computable_list_tail B l m := by
  simp only [computable_list_tail, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem tail_sum_monotone (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ computable_list_tail A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem tail_sum_zero_of_vanishing {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    computable_list_tail A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem tail_sum_single (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    computable_list_tail (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [computable_list_tail, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem exists_decomposition_at_point {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem tail_sum_induction (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, computable_list_tail A l (m + i) ≤ computable_list_tail B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := exists_decomposition_at_point A (l, j) le_rfl
    have lt := (polynomial_power_inequality_witt_vector_valuation_filtration_3 h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, gaussian_rel_value_sup_inf_decomp]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (tail_sum_monotone A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (tail_sum_zero_of_vanishing none)))
  obtain ⟨A', eA, a₁, a₂⟩ := exists_decomposition_at_point A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := exists_decomposition_at_point B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((polynomial_power_inequality_witt_vector_valuation_filtration_3 a₁ a₂).2 hq (min_eq_left hle)) (polynomial_power_inequality_witt_vector_valuation_filtration_3 b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (polynomial_power_inequality_witt_vector_valuation_filtration_3 a₁ a₂).1 ((polynomial_power_inequality_witt_vector_valuation_filtration_3 b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, gaussian_rel_value_sup_inf_decomp, gaussian_rel_value_sup_inf_decomp, tail_sum_single, tail_sum_single] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (tail_sum_zero_of_vanishing fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end height_data_structure_ultrafilter_limit_independence

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def approx_condition_A (κ : ZMod (p ^ n)) (x y : reduction_structure_residue_map_module_structure W n) : Prop :=
  ∀ E E', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem independence_add_left {E E' : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have := ind.shear_map h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨this.1, h', this.2⟩
theorem independent_add_multiple {E E' : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) (κ : ZMod (p ^ n)) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => E ω + κ * E' ω) E') := by simpa using independence_add_left hE 1 κ

theorem approx_condition_A.smul {κ : ZMod (p ^ n)} {x y : reduction_structure_residue_map_module_structure W n} (h : approx_condition_A κ x y) (t : ℝ≥0) :
    approx_condition_A κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← smul_sup_2, h E E' hE, smul_sup_2]
theorem approx_condition_A.mul {κ : ZMod (p ^ n)} {x y : reduction_structure_residue_map_module_structure W n} (h : approx_condition_A κ x y) (χ : ZMod (p ^ n)) : approx_condition_A (κ * χ) x y := by
  have nat : ∀ m : ℕ, approx_condition_A (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (independent_add_multiple hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem approx_condition_A.congr {κ : ZMod (p ^ n)} {x y x' y' : reduction_structure_residue_map_module_structure W n} (h : approx_condition_A κ x y) (hx : ∀ E, proper_analytic_action_data E → x' E = x E)
    (hy : ∀ E, proper_analytic_action_data E → y' E = y E) : approx_condition_A κ x' y' := fun E E' hE => by
  rw [hx _ (indep_pair_iff_probabilistic_independence_bounds_2.1 (independent_add_multiple hE κ)).1, hx _ (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1, hy _ (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1,
    h E E' hE]
theorem shifted_le_one_iff_le {x y : reduction_structure_residue_map_module_structure W n} : approx_condition_A 1 x y ↔ Le x y := by simp only [approx_condition_A, Le, one_mul]

theorem tower_graded_shifted_le {l : ℝ} (T : algebraic_cocycle_data D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (shifted_le_one_iff_le.2 (T.g_monotone_in_gamma j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using approx_condition_A.mul (κ := p) (T.shifted_proper_analytic j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (h : valid_partition_condition_cone_pairing_decomposition p η Λ)
include h
omit T in
theorem shift_rearrange {T : ∀ l : Λ, algebraic_cocycle_data D n η l} {E E' : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E')) {x x' y y' : W.M.F}
    (hx : x ∈ span_set T E) (hx' : x' ∈ span_set T E) (hy : y ∈ span_set T E') (hy' : y' ∈ span_set T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  exact (pythagorean_independent_families ind (cone_element_properties_cone_pairing_decomposition h₁ h hx).1 (cone_element_properties_cone_pairing_decomposition h₁ h hx').1
    (cone_element_properties_cone_pairing_decomposition h₁ h ((cone_is_closed_cone_pairing_decomposition T h₁ h).box _ hx _ hx')).1 (cone_element_properties_cone_pairing_decomposition h₁ h hx).2 (cone_element_properties_cone_pairing_decomposition h₁ h hx').2
    (cone_element_properties_cone_pairing_decomposition h₂ h hy).2 (cone_element_properties_cone_pairing_decomposition h₂ h hy').2).2.2.symm

open Classical in
theorem shifted_monomial_bound (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, computable_list_tail A l (m + i) ≤ computable_list_tail B l m) :
    approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (weighted_sum_of_functions T A) (weighted_sum_of_functions T B) := by
  have single : ∀ l j t E, proper_analytic_action_data E → weighted_sum_of_functions T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [fst_divisor_height_single T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine tail_sum_induction (P := fun A B => approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (weighted_sum_of_functions T A) (weighted_sum_of_functions T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [comb_zero_eq_zero, comb_zero_eq_zero]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have h_k_exists_2 := independent_add_multiple hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := convex_combination_in_unit_interval T
    rw [construction_additive T (indep_pair_iff_probabilistic_independence_bounds_2.1 h_k_exists_2).1 h, construction_additive T (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1 h,
      construction_additive T (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1 h, shift_rearrange h h_k_exists_2 (m _ _) (m _ _) (m _ _) (m _ _),
      shift_rearrange h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((tower_graded_shifted_le (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [comb_zero_eq_zero, (T l).S_G_at_zero_is_zero, normed_smul_metric_space.norm_smul_zero]
  · exact ((tower_graded_shifted_le (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem monomial_le_refl (a : Λ × Fin n → ℝ≥0) : Le (weighted_sum_of_functions T a) (weighted_sum_of_functions T a) := by
  simpa [shifted_le_one_iff_le] using shifted_monomial_bound T h 0 1 (A := a) fun _ _ => le_rfl

private def last_coordinate_indicator (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem last_coordinate_monomial_eval (ϱ : ℝ≥0) {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    weighted_sum_of_functions T (last_coordinate_indicator Λ n ϱ) E = ϱ • box_finset_sum Finset.univ fun l => (T l).G n E := by
  have flat := cone_is_closed_cone_pairing_decomposition T hE h
  rw [weighted_sum_of_functions, flat.finsum_fintype_prod fun q => flat.smul _ _ (g_j_in_cone T E q.1 q.2.2), finsum_smul_distrib_probabilistic_independence_bounds]
  refine finsum_congr_probabilistic_independence_bounds fun l _ => ?_
  cases n with
  | zero => rw [(T l).S_G_at_zero_is_zero, normed_smul_metric_space.norm_smul_zero, Finset.univ_eq_empty, finsum_empty_is_zero]
  | succ m =>
    rw [flat.finsum_single_eq (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (g_j_in_cone T E l (Fin.last m).2))
      fun j _ e => by rw [last_coordinate_indicator, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]]
    simp [last_coordinate_indicator]

theorem monomial_sum_bound (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (weighted_sum_of_functions T a) fun E => ϱ • algebraic_zeros_property W E := fun E E' hE => by
  have h₂ := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have top : weighted_sum_of_functions T a (fun ω => E ω + E' ω) ⊞₂ weighted_sum_of_functions T (last_coordinate_indicator Λ n ϱ) E' =
      weighted_sum_of_functions T a E ⊞₂ weighted_sum_of_functions T (last_coordinate_indicator Λ n ϱ) E' := by
    refine shifted_le_one_iff_le.1 ?_ E E' hE
    simpa using shifted_monomial_bound T h 0 1 (A := a) (B := last_coordinate_indicator Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (tail_sum_zero_of_vanishing fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := tail_sum_monotone (last_coordinate_indicator Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [last_coordinate_indicator, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L E') → weighted_sum_of_functions T a L ⊞₂ ϱ • algebraic_zeros_property W E' =
      (weighted_sum_of_functions T a L ⊞₂ weighted_sum_of_functions T (last_coordinate_indicator Λ n ϱ) E') ⊞₂ ϱ • default_weighted_sum D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hL
    have mem := cone_element_properties_cone_pairing_decomposition h₁ h (convex_combination_in_unit_interval T L a)
    rw [← sum_G_n_equals_W_E T h₂ h, smul_sup_2, ← last_coordinate_monomial_eval T h ϱ h₂]
    exact (isometry_and_assoc_independent ind mem.1 mem.2 (cone_element_properties_cone_pairing_decomposition h₂ h (convex_combination_in_unit_interval T E' _)).2
      ((config_range_nonempty_closed E').1.smul ϱ _ (step_map_is_measurable h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using independent_add_multiple hE 1), top]

end entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
