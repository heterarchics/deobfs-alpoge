module

public import Proofs.weighted_product_norm

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J hensel_lift_structure T : Type} [Fintype J] [Fintype hensel_lift_structure] [Fintype T]
  (A : conditional_gate_encoding x w) (good_point_structure_analytic_rigidity_jet_transfer : dependent_function_type J hensel_lift_structure T x w) (c : J → Bool ⊕ hensel_lift_structure → F)

abbrev core_index_type (J hensel_lift_structure : Type) (x w : ℕ) := J × ((Bool ⊕ hensel_lift_structure) ⊕ structure_factorization_bound x w) ⊕ Bool × J × structure_factorization_bound x w
def core_hypothesis : Prop := ∀ h a m,
  involutive_structure (Sum.elim (fun q : Bool × (structure_factorization_bound x w ⊕ approx_condition_A x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1
                       == h)
                       fun q : Bool × structure_factorization_bound x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def power_param (x w : ℕ) (α : J × index_type_circuit_complexity_encoding_2 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def core_bound_hypothesis_weighted_index_constructions_3 (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ hensel_lift_structure) → F), mf_truncation (fun j k => c (j, k))
    →
  ∀ α : J × index_type_circuit_complexity_encoding_2 (x + 1) → F, involutive_structure (fun r : J × structure_factorization_bound κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + power_param x w α)
    fun z => ∑ y, lift_equiv (∀ j, y (j, .inl (.inl true)) = α j) * (good_point_structure_analytic_rigidity_jet_transfer κ (Sum.elim (Sum.elim c z) y) * e7_structure
        y)
def Core (m : J → structure_special_element_closure_congruence x → F) (α : decomposition_data_weight_decomposition_proximity x → J × index_type_circuit_complexity_encoding_2 (x + 1) → F) (z : core_index_type J hensel_lift_structure x w → F) : p_adic_condition :=
  ∑ σ : J × approx_condition_A x w → F, (∑ θ : J → is_real_vector x × Fin w → F, lift_equiv (∀ j, θ j = θ (swap_pair c j)) *
    epsilon_lift A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j =>
                 Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, lift_equiv (∀ j, Y (j, .inl (.inl true)) = α κ j) * (transpose_2 good_point_structure_analytic_rigidity_jet_transfer c m (fun j q => σ (j, q)) κ Y *
        e7_structure Y)

lemma of_x_times_w {Λ : Type} (sd : Λ → Bool) (r : Bool × structure_factorization_bound x w → Λ) : involutive_structure sd (x * w) fun z => approximation_scheme_axioms fun q
    => z (r q) := by
  refine ((involutive_structure.height_prod_le fun k : structure_factorization_bound x w => involutive_structure.delta_object (sd := sd) (r (false, k)) (r (true, k))).mono
      ?_).congr
    fun z => ?_
  · calc _ ≤ ∑ _k : structure_factorization_bound x w, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
      _ = x * w := by simp
  · simp only [approximation_scheme_axioms, indicator_prod_eq_forall]

def ite_equiv (h : Bool) : core_index_type J hensel_lift_structure x w ⊕ J × approx_condition_A x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1)
      && q.2.1 == h
def weight_nnratio (h : Bool) (m : structure_special_element_closure_congruence x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def single_term (m : J → structure_special_element_closure_congruence x → F) (z : core_index_type J hensel_lift_structure x w ⊕ J × approx_condition_A x w → F) (j : J) (θ : is_real_vector x × Fin w → F) : p_adic_condition
    :=
  jac_times_prod A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A good_point_structure_analytic_rigidity_jet_transfer c} {π : J → J} {m : J → structure_special_element_closure_congruence x → F}
lemma single_term_bound_weighted_index_constructions (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    involutive_structure (ite_equiv c h) (weight_nnratio h (m j) w) fun y => ∑ θ, single_term A c m y j θ := by
  refine (((involutive_structure.height_prod_le fun q : approx_condition_A x w => involutive_structure.unit_avoidance_subset (sd := ite_equiv c h) (T := fun y => lift_equiv (y (.inr (j,
      q)) = 0))
      (ite_equiv c h (.inr (j, q))) fun y y' hy => by rw [hy _ rfl]).mul
    (of_x_times_w (ite_equiv c h) fun q => .inl (.inr (q.1, j, q.2)))).mono ?_).congr fun y => ?_
  · simp [weight_nnratio, z]
  · rw [Fintype.sum_eq_single 0]
    · simp [single_term, jac_times_prod, a, z, indicator_prod_eq_forall, funext_iff]
    · intro θ n
      simp only [single_term, jac_times_prod, if_neg a, z]
      rw [negative_eq_zero fun p => n (funext fun k => by simpa using congrFun p.1 (.inr k)), zero_mul]

lemma cone_shift_subtraction (h0 : stable_under_renaming A) (h2 : core_hypothesis A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j
    (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    involutive_structure (ite_equiv c h) (weight_nnratio h (m j) w + weight_nnratio h (m j') w) fun y => ∑ θ, single_term A c m y j θ * single_term A
                         c m y j' θ := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := k
  refine (((h2 h (fun r => m j (.inl r)) fun κ => m j (.inr κ)).project_all (h_mem := ite_equiv c h)
    (Sum.elim (fun q => q.2.elim (fun l => .inl (.inl (cond q.1 j' j, .inr l)))
      fun s => .inr (cond q.1 j' j, s)) fun q => .inl (.inr (q.1, j, q.2))) ?_).mul
    (of_x_times_w (ite_equiv c h) fun q => .inl (.inr (q.1, j', q.2)))).mono ?_ |>.congr fun y => ?_
  · rintro (⟨_ | _, _ | _⟩ | _) <;> simp [ite_equiv, matrix_left_inverse, pair_four_eq_neg_2]
  · rw [← e]; simp only [weight_nnratio]; linarith
  · simp only [single_term, jac_times_prod, if_pos matrix_right_inverse, if_pos matrix_left_inverse, if_pos unit_shift_lemma, if_neg pair_four_eq_neg_2, ← e, sum_mul,
      Fintype.prod_bool]
    refine sum_congr rfl fun θ _ => ?_
    rw [h0 _ _ (fun q => y (.inl (.inr (q.1, j', q.2)))) fun q => y (.inl (.inr (q.1, j, q.2))),
      ← mul_assoc, mul_comm (A false _)]
    congr 3 <;> funext p <;> rcases p with ((_ | _) | _) | ((_ | _) | _) <;> rfl

lemma core_bound_lemma (h3 : core_bound_hypothesis_weighted_index_constructions_3 good_point_structure_analytic_rigidity_jet_transfer γ) (h : Bool) (κ : decomposition_data_weight_decomposition_proximity x) (v : mf_truncation fun j k => matrix_map_K_to_C c (fun j => m j (.inr
    κ)) (j, k))
    (α : J × index_type_circuit_complexity_encoding_2 (x + 1) → F) : involutive_structure (ite_equiv c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + power_param x w α else 0)
      fun y => ∑ Y, lift_equiv (∀ j, Y (j, .inl (.inl true)) = α j) * (transpose_2 good_point_structure_analytic_rigidity_jet_transfer c m (fun j q => y (.inr (j,
          q))) κ Y * e7_structure Y) := by
  by_cases hκ : κ.1 = h
  · rw [if_pos hκ]
    exact (h3 κ.2 (matrix_map_K_to_C c fun j => m j (.inr κ)) v α).project_all (h_mem := ite_equiv c h)
      (fun p => .inr (p.1, (κ.1, ⟨κ.2, p.2⟩))) fun p => by simp [ite_equiv, matrix_map_K_to_C, hκ]
  · rw [if_neg hκ]
    exact involutive_structure.unit_avoidance_subset false fun y y' hy => by
      simp only [transpose_2, fun p : J × structure_factorization_bound κ.2 w => hy (.inr (p.1, κ.1, ⟨κ.2, p.2⟩)) (by simp [ite_equiv, hκ])]

lemma total_weight_bound_weighted_index_constructions (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, weight_nnratio h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2
        + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have h1 : (∑ κ : Fin (x + 2), wt (fun j => m j (.inr (h, κ))) : ℝ) ≤ card J := by
    exact_mod_cast (wt_sum_swap fun j κ => m j (.inr (h, κ))).symm.trans_le
      ((sum_le_sum fun j _ => z j).trans (by simp))
  have h2 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) =
      (∑ j, ∑ c : Fin (x + 2), if m j (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 +
        2 * w * ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) := by
    rw [sum_comm]
    simp only [wt_eq_count_ones, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, mul_sum,
      sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp only [weight_nnratio, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  rw [h2]
  nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

lemma core_bound_with_cardinality (h0 : stable_under_renaming A) (h2 : core_hypothesis A) (h3 : core_bound_hypothesis_weighted_index_constructions_3 good_point_structure_analytic_rigidity_jet_transfer γ) (v : mf_truncation c) (z : ∀ j, activation_weight_constraint (c j (.inl
    true)) (m j))
    (e : ∀ j, m j = m (swap_pair c j)) (α : decomposition_data_weight_decomposition_proximity x → J × index_type_circuit_complexity_encoding_2 (x + 1) → F) (h : Bool) :
    involutive_structure (Sum.elim (fun _ => false) fun q : Bool × J × structure_factorization_bound x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, power_param x w (α (h, κ))) (Core A good_point_structure_analytic_rigidity_jet_transfer c m
          α) := by
  have boolean_component_weight := involution_from_condition c v
  have hP : ∀ j : {j // structure_lt_m c j}, involutive_structure (ite_equiv c h)
      (weight_nnratio h (m j) w + if swap_pair c j.1 = j.1 then 0 else weight_nnratio h (m (swap_pair c j)) w)
      fun y => ∑ θ, single_term A c m y j θ * if swap_pair c j.1 = j.1 then 1 else single_term A c m y (swap_pair c j) θ
          :=
    fun j => if n : swap_pair c j.1 = j.1 then by
      simpa only [if_pos n, mul_one, add_zero] using single_term_bound_weighted_index_constructions h (involution_fixed_point_nonunit boolean_component_weight n) ((z j).1 (involution_fixed_point_nonunit
          boolean_component_weight n))
    else by simpa only [if_neg n] using cone_shift_subtraction h0 h2 h (involution_nonfixed_value_pattern boolean_component_weight n j.2) (e j)
  have ha := total_weight_bound_weighted_index_constructions (m := m) (w := w) h fun j => (z j).2.1 h
  refine (involutive_structure.height_sum_le_bounded_arithmetic_instances_3 (sd := Sum.elim (fun _ => false) fun q : Bool × J × structure_factorization_bound x w => q.1 == h)
    (fun q : J × approx_condition_A x w => decide (c q.1 (.inl false) = 1) && q.2.1 == h) (((involutive_structure.height_prod_le hP).mul
      (involutive_structure.height_prod_le fun κ => core_bound_lemma h3 h κ ((invariant_family_equivalence (L := Unit) (b := fun j => m j (.inr κ)) boolean_component_weight fun j =>
        ⟨fun a => by rw [(z j).1 a]; rfl, congrFun (e j) (.inr κ)⟩).1) (α κ))).mono ?_)).congr
    fun y => sum_congr rfl fun σ _ =>
      congrArg₂ (· * ·) (bounded_factorial_instance (involution_properties_weighted_index_constructions_3 boolean_component_weight) fun j => single_term A c m (Sum.elim y σ) j) rfl
  rw [← sum_pair (involution_properties_weighted_index_constructions_3 boolean_component_weight) fun j => weight_nnratio h (m j) w]
  cases h <;> simp [Fintype.sum_prod_type, sum_add_distrib] at ha ⊢ <;> linarith
end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
