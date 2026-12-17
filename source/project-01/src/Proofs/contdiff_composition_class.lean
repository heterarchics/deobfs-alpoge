import Mathlib
import Proofs.weierstrass_l_submodule
import Proofs.cholesky_gram_matrix

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.analysis_matrix_tools
open Finset zero_count_main zero_count_main.A Real
open scoped ContDiff

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : List (expressible_with_equality_constraint ι)} {α D : ℕ}

theorem approximating_set {κ : Type} (hL : chain_of_boxes α L) {F : κ → expressible_with_equality_constraint ι} (hF : ∀ a, cost_structure (F a) ∧ ∀ j, pderiv_lift_coeff j (F a) ∈ W (F a :: L) ^ α)
    (l : List κ) : chain_of_boxes α (l.map F ++ L) := by
  induction l with
  | nil => exact hL
  | cons a l ih => exact ⟨ih, (hF a).1, fun j => sub_2 (List.cons_subset_cons _ (List.subset_append_right ..)) ((hF a).2 j)⟩

omit [DecidableEq ι] in
theorem chain_rule_fderiv {u : expressible_with_equality_constraint ι} {h : ℝ → ℝ} {q : ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ u x) (hh : HasDerivAt h q (u x))
    (ξ : ι → ℝ) : fderiv ℝ (fun y => h (u y)) x ξ = q * fderiv ℝ u x ξ :=
  DFunLike.congr_fun (hh.comp_hasFDerivAt x hu.hasFDerivAt).fderiv ξ

omit [DecidableEq ι] in
theorem member_implies_contdiff (h : ∀ f ∈ L, ContDiff ℝ ω f) {f : expressible_with_equality_constraint ι} (hf : f ∈ W L ^ D) : ContDiff ℝ ω f := by
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact contDiff_const
  | add x y i _ _ a b => exact a.add b
  | mem_mul m hm i x hx a =>
    refine ContDiff.mul ?_ a
    induction hm using Submodule.span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [contDiff_const, contDiff_apply .., h g hg]
    | zero => exact contDiff_const
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.const_smul c

theorem composed_list_class_and_smoothness {κ : Type} (hL : chain_of_boxes α L ∧ ∀ f ∈ L, ContDiff ℝ ω f) {u q : κ → expressible_with_equality_constraint ι} {h : ℝ → ℝ} (hu : ∀ a, u a ∈ W L ^ D)
    (hh : ∀ a x, HasDerivAt h (q a x) (u a x) ∧ ContDiffAt ℝ ω h (u a x)) (hq : ∀ a, q a ∈ W ((fun x => h (u a x)) :: L) ^ 2)
    (l : List κ) : chain_of_boxes (2 + (D + α)) ((l.map fun a x => h (u a x)) ++ L) ∧
      ∀ f ∈ (l.map fun a x => h (u a x)) ++ L, ContDiff ℝ ω f := by
  have c := (number_field_extension_bound_main.1 ι L α 0).2.2.2.2.2.2.1 hL.1
  have and_of_pred : ∀ a, ContDiff ℝ ω fun x => h (u a x) := fun a =>
    contDiff_iff_contDiffAt.2 fun x => (hh a x).2.comp x (member_implies_contdiff hL.2 (hu a)).contDiffAt
  refine ⟨approximating_set (c.2.1 _ (by omega)) (fun a => ⟨fun k => (and_of_pred a).of_le le_top, fun j => ?_⟩) l, fun f hf => ?_⟩
  · have n := partial_in_weierstrass c.1 (hu a)
    exact Set.mem_of_eq_of_mem (funext fun x => chain_rule_fderiv (cost_structure.d n.1 x) (hh a x).1 _)
      (mul_mem_weierstrass_pow (hq a) (sub_2 (List.subset_cons_self ..) (n.2 j)))
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
      exact and_of_pred a
    · exact hL.2 f hf

omit [Fintype ι] [DecidableEq ι] in
theorem period_matrix_col0 {f : expressible_with_equality_constraint ι} (h : f ∈ L) : f ∈ W L ^ 1 := (pow_one (W L)).ge (L_mem_WL h)
omit [Fintype ι] [DecidableEq ι] in
theorem fintype_map_membership {κ : Type} [Fintype κ] (F : κ → expressible_with_equality_constraint ι) (a : κ) : F a ∈ univ.toList.map F ++ L :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ a)))
omit [Fintype ι] [DecidableEq ι] in
theorem neg_square_in_second_power {f : expressible_with_equality_constraint ι} : -(f * f) ∈ W (f :: L) ^ 2 :=
  neg_mem (mul_mem_weierstrass_pow (D := 1) (D' := 1) (period_matrix_col0 List.mem_cons_self) (period_matrix_col0 List.mem_cons_self))
end

theorem has_deriv_at_inv_and_smooth {s : ℝ} (h : s ≠ 0) : HasDerivAt (fun s : ℝ => s⁻¹) (-(s⁻¹ * s⁻¹)) s ∧ ContDiffAt ℝ ω (fun s : ℝ => s⁻¹) s :=
  ⟨(hasDerivAt_inv h).congr_deriv (by rw [sq, mul_inv]), contDiffAt_inv ℝ h⟩

def coefficient_true_branch (s : ℝ) : ℝ := 2 / π * arctan s

theorem scaled_arctan_bounded (s : ℝ) : |coefficient_true_branch s| < 1 := by
  rw [coefficient_true_branch, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one pi_pos]
  linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan s, arctan_lt_pi_div_two s⟩]

theorem scaled_arctan_tan_inverse {u : ℝ} (h : |u| < 1) : coefficient_true_branch (tan (π / 2 * u)) = u := by
  rw [abs_lt] at h
  rw [coefficient_true_branch, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
  field_simp

theorem scaled_arctan_injective {s t : ℝ} (h : coefficient_true_branch s = coefficient_true_branch t) : s = t := arctan_injective (mul_left_cancel₀ (by positivity) h)

abbrev derivation_on_polynomial_ring (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev low_rank_decomposition_circuit_complexity_encoding_3 (g : ℕ) := derivation_on_polynomial_ring g ⊕ derivation_on_polynomial_ring g
variable {g : ℕ}

def off_diag_param (p : derivation_on_polynomial_ring g) : expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g) := fun t => coefficient_true_branch (t (.inl p))
def nonunit_iff_has_zero (i j : Fin g) : expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g) :=
  if h : i < j then fun t => coefficient_true_branch (t (.inr ⟨(i, j), h.le⟩)) else fun _ => if i = j then 1 else 0
def threshold_count (l : ℕ) : expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g) :=
  if h : l < g then fun t => 2 + 2 * coefficient_true_branch (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)) else fun _ => 1
def e_anticommutation (k : ℕ) : expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g) := ∏ l ∈ range k, threshold_count l
def exponent_phase (k : Fin g) : expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g) := fun t => (e_anticommutation (k + 1) t)⁻¹
def point_y_coordinate (i j : Fin g) : expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g) := fun t => gram_matrix_analysis_matrix_tools (fun a b => nonunit_iff_has_zero a b t) (fun k => exponent_phase k t) i j
def inverse_sq_list (g : ℕ) : List (expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g)) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def inductive_hypothesis (g : ℕ) : List (expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g)) := (univ.toList.map fun l t => arctan (t l)) ++ inverse_sq_list g
def pade_approximation_main (g : ℕ) : List (expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g)) := univ.toList.map exponent_phase ++ inductive_hypothesis g
def analytic_coordinate_subalgebra (g : ℕ) : List (expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g)) := (univ.toList.map fun (p : derivation_on_polynomial_ring g) t => exp (-(2 * π) * point_y_coordinate p.1.1 p.1.2 t)) ++ pade_approximation_main g

theorem partial_product_recurrence (k : ℕ) (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) : e_anticommutation (k + 1) t = e_anticommutation k t * threshold_count k t := congrFun (prod_range_succ _ k) t

theorem factor_bounds (l : ℕ) (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) : 0 < threshold_count l t ∧ threshold_count l t ≤ 4 := by
  unfold threshold_count
  split_ifs with h
  · have := abs_lt.1 (scaled_arctan_bounded (t (.inr ⟨(⟨l, h⟩, ⟨l, h⟩), le_rfl⟩)))
    constructor <;> linarith [this.1, this.2]
  · norm_num

theorem partial_product_positive (k : ℕ) (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) : 0 < e_anticommutation k t := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [partial_product_recurrence]; exact mul_pos ih (factor_bounds k t).1

theorem partial_product_growth_bound {k n : ℕ} (h : k ≤ n) (hn : n ≤ g) (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) : e_anticommutation n t ≤ 4 ^ g * e_anticommutation k t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (partial_product_positive k t).le)
  clear hn
  induction h with
  | refl => exact le_mul_of_one_le_left (partial_product_positive k t).le (one_le_pow₀ (by norm_num))
  | step _ ih =>
    rw [partial_product_recurrence, pow_succ, mul_right_comm]
    exact mul_le_mul ih (factor_bounds _ t).2 (factor_bounds _ t).1.le (mul_pos (by positivity) (partial_product_positive k t)).le

theorem summable_partial_products (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) : is_doubling_weight (4 ^ g) fun k => exponent_phase k t :=
  ⟨fun _ => inv_pos.2 (partial_product_positive _ t), fun i => (le_mul_inv_iff₀ (partial_product_positive _ t)).2
    ((one_mul _).trans_le ((partial_product_growth_bound (Nat.zero_le _) i.2 t).trans_eq (mul_one _))), fun _ i h =>
      (le_mul_inv_iff₀ (partial_product_positive _ t)).2 ((inv_mul_le_iff₀ (partial_product_positive _ t)).2
        ((partial_product_growth_bound (Nat.succ_le_succ h) i.2 t).trans_eq (mul_comm _ _)))⟩

theorem zero_is_origin {i j : Fin g} (h : j < i) : nonunit_iff_has_zero i j = fun _ => 0 := by rw [nonunit_iff_has_zero, dif_neg h.not_gt, if_neg h.ne']

theorem teichm_ller_lift (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) : is_orthonormal_triangular fun a b => nonunit_iff_has_zero a b t :=
  ⟨fun i => by simp [nonunit_iff_has_zero], fun _ _ h => by simp only [zero_is_origin h], fun i j => by
    unfold nonunit_iff_has_zero
    split_ifs
    exacts [(scaled_arctan_bounded _).le, by simp, by simp]⟩

theorem scaled_in_ideal_level_one (l : low_rank_decomposition_circuit_complexity_encoding_3 g) : (fun t => coefficient_true_branch (t l)) ∈ W (inductive_hypothesis g) ^ 1 :=
  Submodule.smul_mem _ (2 / π) (period_matrix_col0 (fintype_map_membership (fun l (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) => arctan (t l)) l))

theorem in_ball (i j : Fin g) : nonunit_iff_has_zero i j ∈ W (inductive_hypothesis g) ^ 1 := by
  unfold nonunit_iff_has_zero
  by_cases h : i < j
  · rw [dif_pos h]; exact scaled_in_ideal_level_one _
  · rw [dif_neg h]; exact const_mem_WL_pow _

theorem rational_in_intermediate_field (k : ℕ) : e_anticommutation k ∈ W (inductive_hypothesis g) ^ k := by
  induction k with
  | zero => exact const_mem_WL_pow 1
  | succ k ih =>
    rw [e_anticommutation, prod_range_succ]
    refine mul_mem_weierstrass_pow ih ?_
    unfold threshold_count
    split_ifs
    exacts [add_mem (const_mem_WL_pow 2) (Submodule.smul_mem _ (2 : ℝ) (scaled_in_ideal_level_one _)), const_mem_WL_pow 1]

theorem character_decomposition_analysis_matrix_tools (i j : Fin g) : point_y_coordinate i j = ∑ k, exponent_phase k * nonunit_iff_has_zero k i * nonunit_iff_has_zero k j := funext fun t => by simp [point_y_coordinate, gram_matrix_analysis_matrix_tools]

theorem character_in_algebra_cube (i j : Fin g) : point_y_coordinate i j ∈ W (pade_approximation_main g) ^ 3 := by
  have h : ∀ a b, nonunit_iff_has_zero a b ∈ W (pade_approximation_main g) ^ 1 := fun a b => sub_2 (List.subset_append_right _ (inductive_hypothesis g)) (in_ball a b)
  have h' : ∀ k, exponent_phase k ∈ W (pade_approximation_main g) ^ 1 := fun k => period_matrix_col0 (fintype_map_membership exponent_phase k)
  rw [character_decomposition_analysis_matrix_tools]
  exact sum_mem fun k _ => A.mul_mem_weierstrass_pow (A.mul_mem_weierstrass_pow (h' k) (h k i)) (h k j)

theorem approximation_property_and_smoothness (g : ℕ) : chain_of_boxes (g + 14) (analytic_coordinate_subalgebra g) ∧ ∀ f ∈ analytic_coordinate_subalgebra g, ContDiff ℝ ω f := by
  have co : ∀ (L : List (expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g))) l, (fun t => t l) ∈ W L ^ 1 := fun L l => (pow_one (W L)).ge (co_in_cone l)
  have c1 := composed_list_class_and_smoothness (L := []) (α := 0) (D := 2) (u := fun l (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (const_mem_WL_pow 1) (A.mul_mem_weierstrass_pow (co _ l) (co _ l)))
    (fun l t => has_deriv_at_inv_and_smooth (by nlinarith [mul_self_nonneg (t l)])) (fun _ => neg_square_in_second_power) univ.toList
  have c2 := composed_list_class_and_smoothness (L := inverse_sq_list g) (q := fun l t => (1 + t l * t l)⁻¹) (h := arctan) c1 (co _)
    (fun l t => ⟨sq (t l) ▸ hasDerivAt_arctan' _, contDiff_arctan.contDiffAt⟩)
    (fun l => up one_le_two (period_matrix_col0 (List.mem_cons_of_mem _ (fintype_map_membership (fun l (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have matrix_divisibility_implies_subspace_preservation := composed_list_class_and_smoothness (L := inductive_hypothesis g) (D := g) (u := fun k : Fin g => e_anticommutation (k + 1)) (h := fun s => s⁻¹) c2
    (fun k => up k.2 (rational_in_intermediate_field _)) (fun _ t => has_deriv_at_inv_and_smooth (partial_product_positive _ t).ne') (fun _ => neg_square_in_second_power) univ.toList
  have four_element_fin_vector := composed_list_class_and_smoothness (L := pade_approximation_main g) (u := fun (p : derivation_on_polynomial_ring g) t => -(2 * π) * point_y_coordinate p.1.1 p.1.2 t) (h := exp) matrix_divisibility_implies_subspace_preservation
    (fun p => Submodule.smul_mem _ (-(2 * π)) (character_in_algebra_cube _ _)) (fun _ _ => ⟨hasDerivAt_exp _, contDiff_exp.contDiffAt⟩)
    (fun _ => up one_le_two (period_matrix_col0 List.mem_cons_self)) univ.toList
  exact ⟨((number_field_extension_bound_main.1 _ _ _ 0).2.2.2.2.2.2.1 four_element_fin_vector.1).2.1 _ (by omega), four_element_fin_vector.2⟩

theorem index_set_cardinality_bound (g : ℕ) : Fintype.card (derivation_on_polynomial_ring g) ≤ g * g := (Fintype.card_subtype_le _).trans_eq (by simp)

theorem family_length_bound (g : ℕ) : (analytic_coordinate_subalgebra g).length ≤ 5 * (g * g) + g := by
  have := index_set_cardinality_bound g
  simp only [analytic_coordinate_subalgebra, pade_approximation_main, inductive_hypothesis, inverse_sq_list, List.length_append, List.length_map, length_toList, card_univ, Fintype.card_sum,
    Fintype.card_fin, List.length_nil]
  omega

theorem power_bound_by_prime_power {D : ℕ} : W (inductive_hypothesis g) ^ D ≤ W (analytic_coordinate_subalgebra g) ^ D :=
  sub_2 fun _ h => List.mem_append_right _ (List.mem_append_right _ h)

theorem t_eq_t_prime_from_componentwise_agreement {t t' : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ} (hx : ∀ p, off_diag_param p t = off_diag_param p t') (hy : ∀ i j, i ≤ j → point_y_coordinate i j t = point_y_coordinate i j t') : t = t' := by
  have h1 := fun i j hij => (cholesky_exact (teichm_ller_lift t) (summable_partial_products t).pos (fun _ _ _ => rfl) i j hij).symm.trans
    (cholesky_exact (teichm_ller_lift t') (summable_partial_products t').pos hy i j hij)
  have h2 : ∀ i, exponent_phase i t = exponent_phase i t' := fun i => by simpa only [(teichm_ller_lift t).one, (teichm_ller_lift t').one, mul_one] using h1 i i le_rfl
  have h3 : ∀ k ≤ g, e_anticommutation k t = e_anticommutation k t' := fun k hk => by
    cases k with
    | zero => rfl
    | succ k => exact inv_injective (h2 ⟨k, hk⟩)
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact scaled_arctan_injective (hx p)
  rcases hij.eq_or_lt with e | l
  · obtain rfl : i = j := e
    have h4 := h3 (i + 1) i.2
    rw [partial_product_recurrence, partial_product_recurrence, h3 i i.2.le, mul_right_inj' (partial_product_positive _ _).ne', threshold_count, dif_pos i.2] at h4
    exact scaled_arctan_injective (by linarith)
  · have h4 := h1 i j hij
    rw [h2, mul_right_inj' ((summable_partial_products t').pos i).ne', nonunit_iff_has_zero, dif_pos (show i < j from l)] at h4
    exact scaled_arctan_injective h4

theorem existence_of_approximating_solution {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : derivation_on_polynomial_ring g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (real_combined_power_bound : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |safe_pair_index Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, off_diag_param p t = X p) ∧ (∀ i, exponent_phase i t = safe_pair_index Y i i) ∧ ∀ i j, i ≤ j → point_y_coordinate i j t = Y i j := by
  have w : ∀ i, d i - η ≤ safe_pair_index Y i i ∧ safe_pair_index Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have kronecker_delta_index : ∀ i, 0 < safe_pair_index Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then safe_pair_index Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = safe_pair_index Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * safe_pair_index Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨kronecker_delta_index _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / safe_pair_index Y p.1.1 p.1.1 / 2 - 1 else safe_pair_index Y p.1.1 p.1.2 / safe_pair_index Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, threshold_count i t = D i / safe_pair_index Y i i := fun i => by
    have a := div_pos (D2 i).1 (kronecker_delta_index i)
    have b := (div_lt_iff₀ (kronecker_delta_index i)).2 (D2 i).2
    rw [threshold_count, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [scaled_arctan_tan_inverse (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, e_anticommutation k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [partial_product_recurrence, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, exponent_phase i t = safe_pair_index Y i i := fun i => by rw [exponent_phase, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → nonunit_iff_has_zero i j t = safe_pair_index Y i j / safe_pair_index Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (kronecker_delta_index i).ne']; exact (teichm_ller_lift t).one i
    · rw [nonunit_iff_has_zero, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine scaled_arctan_tan_inverse ?_
      have a := abs_sub_abs_le_abs_sub (safe_pair_index Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (kronecker_delta_index i), div_lt_one (kronecker_delta_index i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (real_combined_power_bound i j l) (d0 i).le]
  refine ⟨t, fun p => scaled_arctan_tan_inverse (hX p), e1, fun i j hij => ?_⟩
  rw [point_y_coordinate, gram_matrix_split (teichm_ller_lift t), e1, e2 i j hij, mul_div_cancel₀ _ (kronecker_delta_index i).ne', successor_injective_up_to_two, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (kronecker_delta_index k).ne', mul_div_assoc]

theorem fderiv_bound_analysis_matrix_tools {t ξ : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ} {Λ : ℝ} (h1 : ∀ i j, |fderiv ℝ (nonunit_iff_has_zero i j) t ξ| ≤ Λ)
    (h2 : ∀ k : Fin g, |fderiv ℝ (e_anticommutation (k + 1)) t ξ| ≤ Λ) (i j : Fin g) :
    |fderiv ℝ (point_y_coordinate i j) t ξ| ≤ g * (3 * ((4 ^ g * exponent_phase i t) ^ 2 * Λ)) := by
  have rel_iff_char_equiv : ∀ {f : expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g)} {D}, f ∈ W (analytic_coordinate_subalgebra g) ^ D → DifferentiableAt ℝ f t := fun h =>
    ((member_implies_contdiff (approximation_property_and_smoothness g).2 h).differentiable (by simp)) t
  have a := fun a b => rel_iff_char_equiv (power_bound_by_prime_power (in_ball a b))
  have b := fun k => rel_iff_char_equiv (period_matrix_col0 (List.mem_append_right _ (fintype_map_membership exponent_phase k)))
  have h_nonneg_9 := (abs_nonneg _).trans (h1 i j)
  rw [character_decomposition_analysis_matrix_tools, fderiv_sum fun k _ => ((b k).mul (a k i)).mul (a k j), ContinuousLinearMap.sum_apply]
  refine sum_abs_bound_analysis_matrix_tools _ (by positivity) fun k _ => ?_
  rcases le_or_gt k i with l | l
  · have e := chain_rule_fderiv (rel_iff_char_equiv (power_bound_by_prime_power (rational_in_intermediate_field (k + 1)))) (has_deriv_at_inv_and_smooth (partial_product_positive (k + 1) t).ne').1 ξ
    change fderiv ℝ (exponent_phase k) t ξ = -(exponent_phase k t * exponent_phase k t) * _ at e
    rw [fderiv_mul ((b k).mul (a k i)) (a k j), fderiv_mul (b k) (a k i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, e]
    have g1 := (summable_partial_products t).le k i l
    have g2 := (summable_partial_products t).one i
    have g_at_base := (summable_partial_products t).pos k
    generalize 4 ^ g * exponent_phase i t = A at g1 g2 ⊢
    have m : ∀ c u v, 0 ≤ c → c ≤ A ^ 2 → |u| ≤ 1 → |v| ≤ Λ → |c * u * v| ≤ A ^ 2 * Λ := fun c u v c0 hc hu ratio_le_sum_cross => by
      rw [abs_mul, abs_mul, abs_of_nonneg c0]
      exact mul_le_mul ((mul_le_of_le_one_right c0 hu).trans hc) ratio_le_sum_cross (abs_nonneg _) (sq_nonneg _)
    have m1 := abs_le.1 (m _ _ _ g_at_base.le (by nlinarith) ((teichm_ller_lift t).le k i) (h1 k j))
    have rho_inv_mul_eq_one := abs_le.1 (m _ _ _ g_at_base.le (by nlinarith) ((teichm_ller_lift t).le k j) (h1 k i))
    have implication_chain_14 := abs_le.1 (m (exponent_phase k t * exponent_phase k t) (nonunit_iff_has_zero k i t * nonunit_iff_has_zero k j t) _ (mul_self_nonneg _) (by nlinarith)
      ((abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) ((teichm_ller_lift t).le k i)).trans ((teichm_ller_lift t).le k j))) (h2 k))
    rw [abs_le]
    constructor <;> linarith [m1.1, m1.2, rho_inv_mul_eq_one.1, rho_inv_mul_eq_one.2, implication_chain_14.1, implication_chain_14.2]
  · rw [zero_is_origin l, show exponent_phase k * (fun _ => 0) * nonunit_iff_has_zero k j = fun _ => 0 from funext fun _ => by simp]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
    positivity

open Complex in
theorem cexp_cayley_transform_identity (u y : ℝ) : cexp (2 * π * I * (coefficient_true_branch u + y * I)) =
    ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) * ((1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ)) *
      (Real.exp (-(2 * π) * y) : ℝ) := by
  have h : cexp (2 * Real.arctan u * I) = (1 + I * u) * (1 + I * u) * ((1 + u * u)⁻¹ : ℝ) := by
    rw [mul_assoc, two_mul, Complex.exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan, ← sq u]
    conv_rhs => rw [← Real.sq_sqrt (show 0 ≤ 1 + u ^ 2 by positivity)]
    push_cast; ring
  rw [← h, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, coefficient_true_branch]
  generalize Real.arctan u = a
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  congr 1
  push_cast
  field_simp
  linear_combination (π * y) * I_sq

end approximation_growth_bounds.analysis_matrix_tools
