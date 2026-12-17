module
public import Proofs.recursive_decomposition_step
public import Proofs.circuit_complexity_encoding_10
public import Proofs.frame_counting_inequality
import Proofs.sum_type_complexity_framework

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma wt_prod_fubini {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma box_monotonicity [Val] {T : ℕ} {ι : Type} [Fintype ι] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i : ℕ} {p q : box_parameter} {f : (bool_vec T → ι → F) → valuation_and_derivative_properties}
    (H : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p f) (e : p.bounded_complexity_in_range = q.bounded_complexity_in_range) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, uniformly_expressible_family.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

lemma sum_bound_via_activation {pair_of_type : Type} [Fintype pair_of_type] {b : pair_of_type → ℝ} {act fl : pair_of_type → ℕ} {S : ℝ} {N w x σ analytic_polynomial_approximation Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * analytic_polynomial_approximation ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ analytic_polynomial_approximation) (h_index_2 : card pair_of_type * N ≤ analytic_polynomial_approximation) (hΔ : Δ ≤ analytic_polynomial_approximation * w)
    (hν : ν ≤ analytic_polynomial_approximation * w) : ∑ t, b t ≤ 2 * (card pair_of_type * S - Δ - ν) := by
  have h_act_def : (64 * analytic_polynomial_approximation : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have floor_add_one_2 : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ analytic_polynomial_approximation := by exact_mod_cast hσ
  have h_card_mul_le_bound : (card pair_of_type * N : ℝ) ≤ analytic_polynomial_approximation := by exact_mod_cast h_index_2
  have delta_ne_zero : (Δ : ℝ) ≤ analytic_polynomial_approximation * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ analytic_polynomial_approximation * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card pair_of_type * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => show (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      (2 * S + 9 * N * w) - w / 4 * act t + 2 * (x + 2) * w * fl t by ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have h1 := (Finset.sum_le_sum fun t _ => hb t).trans e.le
  nlinarith [mul_le_mul_of_nonneg_left h_act_def hw, mul_le_mul_of_nonneg_left floor_add_one_2 (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ' hw, mul_le_mul_of_nonneg_right h_card_mul_le_bound hw]

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def int_valuation (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def sum_elim_with_parameter (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma sum_elim_composition (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (sum_elim_with_parameter e q v)) = int_valuation (fun v => y (e q v)) fun j => u (q, j) := by
  funext v; rcases v with (v | j) | j <;> rfl

lemma reindex_sum_pair_to_curried {A : Type} [Fintype Q] [Fintype A] (f : (bool_vec T × Q → A → F) → valuation_and_derivative_properties) :
    ∑ u : bool_vec T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def tangent_cone_condition {pair_of_type A weight_support_and_adic_conditions : Type} [Fintype pair_of_type] [Fintype weight_support_and_adic_conditions] (fl : Bool × Bool → weight_support_and_adic_conditions → A) (σ : ℕ) (y : pair_of_type → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma box_construction_with_coproduct [Val] [Fintype Q] {weight_support_and_adic_conditions : Type} [Fintype weight_support_and_adic_conditions] {s : ℕ} {good_point_analytic_differentiability : ((X ⊕ A₁) ⊕ A₂ → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s good_point_analytic_differentiability)
    (e : Q → X → Y) (fl : Bool × Bool → weight_support_and_adic_conditions → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × weight_support_and_adic_conditions) ≤ 2 ^ T) :
    expressible_by_small_shifted_circuit_single (4 * (10 ^ 5 * (card (Q × weight_support_and_adic_conditions) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : bool_vec T → Y ⊕ Q × (A₁ ⊕ A₂) → F => of_submodule (tangent_cone_condition fl σ fun (t : bool_vec T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : bool_vec T × Q, good_point_analytic_differentiability fun v => x t.1 (sum_elim_with_parameter e t.2 v) := by
  have hb : uniformly_expressible_family (card (Bool × Bool) * (10 ^ 5 * (card (Q × weight_support_and_adic_conditions) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : bool_vec T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, of_submodule (∑ g, wt (fun k : Q × weight_support_and_adic_conditions => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    uniformly_expressible_family.prod_finite fun c => uniformly_expressible_family.intro_2 (weight_sum_indicator_complexity (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : uniformly_expressible_family (card Q * s) 0 fun (_ : Unit) (x : bool_vec T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, good_point_analytic_differentiability fun v => x g (sum_elim_with_parameter e q v) := uniformly_expressible_family.depends_on (product_measure_bound fun q => reindex_preserves_measure h (sum_elim_with_parameter e q))
  refine uniformly_expressible_family.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [tangent_cone_condition, ← indicator_prod_eq_forall (K := valuation_and_derivative_properties)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => prop_to_field_indicator_iff (K := valuation_and_derivative_properties) ?_
    simp only [Fintype.sum_prod_type, wt_prod_fubini]
  · exact (Fintype.prod_prod_type fun t : bool_vec T × Q => good_point_analytic_differentiability fun v => x t.1 (sum_elim_with_parameter e t.2 v)).symm

lemma weight_product_factorization [Fintype Q] {J coproduct_type Kv S : Type} (z : bool_vec T → Q × J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) (a b : bool_vec T → Q × S → F) :
    product_with_bool_split z * of_submodule (a = b) = ∏ t, well_typed_assignment (fun j => conditional_split (min_add_x z a b) t (.inl j)) *
      of_submodule (∀ j, conditional_split (min_add_x z a b) t (.inr (false, j)) = conditional_split (min_add_x z a b) t (.inr (true, j))) := by
  simp only [product_with_bool_split, conditional_split, min_add_x, pair_shift, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, indicator_prod_eq_forall]
  congr 1
  exact prop_to_field_indicator_iff ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma boolean_prop_weight_bound (P : Prop) {lo hi : ℕ} : support_in_range lo hi (of_submodule P : valuation_and_derivative_properties) := by
  unfold of_submodule; split_ifs
  · simpa using support_in_range.support_in_interval_coe_int (lo := lo) (hi := hi) 1
  · exact support_in_range.zero_2

theorem finite_product_over_index [Val] {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {p' : box_parameter}
    (HI : recursive_decomposition_property dual_pair_condition_orthogonal_partial_sums_bilinear_forms.D i p x w s C) (hF : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Flat i (i + 3) h) (Q J coproduct_type : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type]
    (hQ : card Q ≤ W) (left_kernel_of_one_minus_eps : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card coproduct_type ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.parameter_constraints_modular_lift_approximations h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (restrict_theta_to_j : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → good_function_structure_probabilistic_independence_bounds S) ∧
        Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h (i + 3) p' fun y : bool_vec T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          of_submodule (good_function_structure_probabilistic_independence_bounds fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * product_with_bool_split y) :
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := index_pair_type_circuit_complexity_encoding x w)) := by
  obtain ⟨A₁, A₂, J', weight_support_and_adic_conditions, is_norm_on_R2, _, _, _, _, _, F₁, good_point_analytic_differentiability, r, f₁, f₂, nm, hA, hJ', h_eval_factor, mem_adjoin_inverse_eval, h_transpose_commute, hLc, hr, modular_form_fourier_parity, E2, hnm, h_k_g_snd⟩ :=
    HI J coproduct_type N k τ left_kernel_of_one_minus_eps hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨good_function_structure_probabilistic_independence_bounds, h_bounded, hB⟩ := restrict_theta_to_j J' hJ'
  choose power_product_matrix h_place_height hbb' using h_k_g_snd
  have fiber_ratio_result : card (bool_vec T) = 2 ^ T := by simp
  have combined_param : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have supported_by_K_only : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card weight_support_and_adic_conditions ≤ W * (E * N) := Nat.mul_le_mul hQ (h_eval_factor.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → weight_support_and_adic_conditions → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have path_lifting_approximation := box_construction_with_coproduct (T := T) h_transpose_commute (pair_shift (Q := Q) (Λ := J × ((Bool ⊕ coproduct_type) ⊕ index_pair_type_circuit_complexity_encoding x w)) (S := J × index_pair_type_circuit_complexity_encoding x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ ceil_t_pow : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.depends_on_single_coord
      fun v : ((Q × J × ((Bool ⊕ coproduct_type) ⊕ index_pair_type_circuit_complexity_encoding x w) ⊕ Bool × Q × J × index_pair_type_circuit_complexity_encoding x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (sum_elim_with_parameter pair_shift ceil_t_pow.1 u)) ceil_t_pow.2 := fun ceil_t_pow => by
    obtain ⟨i₀, φ, hφ⟩ := hr ceil_t_pow.2
    exact ⟨sum_elim_with_parameter pair_shift ceil_t_pow.1 i₀, φ, fun v => hφ _⟩
  have H := Box.box_extend (f := product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := index_pair_type_circuit_complexity_encoding x w)) (e := 3) (m := m) _ _ hr' path_lifting_approximation
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) left_kernel_of_one_minus_eps)
    refine box_monotonicity H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨transcendence_height_bounds.indicator_mul_commute.trans ((transcendence_height_bounds.product_size_bound fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (boolean_prop_weight_bound _).mul (support_in_range.prod_finite fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, fiber_ratio_result, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (supported_by_K_only.trans hm')
  · intro c hc
    have norm_inv_two_complex_le_one : c + card (bool_vec T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + dual_pair_condition_orthogonal_partial_sums_bilinear_forms.s ≤ h := by
      have : card (bool_vec T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, fiber_ratio_result, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have h_ineq_5 : C * N * w ≤ E * N * w := by gcongr
    have galois_root_adjoin := product_sum_bound_box_counting_inequalities (Z := bool_vec T → Q × (J × ((Bool ⊕ coproduct_type) ⊕ index_pair_type_circuit_complexity_encoding x w)) → F) (power_series_divisibility_instances := bool_vec T → Q × (J × index_pair_type_circuit_complexity_encoding x w) → F)
      (pair_of_type := bool_vec T × Q) (m' := E * N * w) (σ := σ)
      (modular_form_fourier_parity.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.comp_2 le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) norm_inv_two_complex_le_one
      (monotone_in_u hp (by rw [Fintype.card_prod, fiber_ratio_result]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => conditional_split (min_add_x q.1 q.2.1 q.2.2) t
    have hc3 : c + card (bool_vec T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (bool_vec T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, fiber_ratio_result, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → valuation_and_derivative_properties, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let quadruple_with_auxiliary_type : (bool_vec T × Q → index_type_def_circuit_complexity_encoding J coproduct_type x w → F) → (bool_vec T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      good_function_structure_probabilistic_independence_bounds fun rr => r (int_valuation (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : bool_vec T × Q → index_type_def_circuit_complexity_encoding J coproduct_type x w → F) (a : bool_vec T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (int_valuation (z t) (a t)) = nm (int_valuation (z' t) (a' t))) → (tangent_cone_condition fl σ a → tangent_cone_condition fl σ a') ∧ (quadruple_with_auxiliary_type z' a' → quadruple_with_auxiliary_type z a) := by
      intro z a z' a' hn
      have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
        obtain ⟨b, c⟩ := c
        cases b
        exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
      refine ⟨fun hb c => by simpa only [ha] using hb c, fun hg => ?_⟩
      have e : (fun rr : bool_vec T × Q × J' => r (int_valuation (z (rr.1, rr.2.1)) (a (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))) =
          fun rr => r (int_valuation (z' (rr.1, rr.2.1)) (a' (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true)) :=
        funext fun rr => (hnm _ _ (hn _)).1 _
      show good_function_structure_probabilistic_independence_bounds _
      rw [e]
      exact hg
    refine approximation_property_circuit_complexity_encoding.trans (k := 2) (k' := 1) (approximation_property_circuit_complexity_encoding.congr galois_root_adjoin (fun z a b => ?_) (fun z a b => ?_))
      (approximation_property_circuit_complexity_encoding.congr (frame_counting_inequality (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.comp_2 (by omega) (by omega) le_rfl) (fun z a => good_point_analytic_differentiability (int_valuation z a) * well_typed_assignment (r (int_valuation z a))) (fun z a => nm (int_valuation z a)) power_product_matrix
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (boolean_prop_weight_bound _),
          by rw [mul_comm]; exact transcendence_height_bounds.indicator_mul_commute.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact h_place_height ν c) (fun _ y => tangent_cone_condition fl σ y) quadruple_with_auxiliary_type hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact weight_product_factorization z a b
    · rw [sum_decompose_sum_type_circuit_complexity_encoding_3]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine prop_to_field_indicator_iff (K := valuation_and_derivative_properties) ?_
      simp only [tangent_cone_condition, counting_estimate_sieve, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a homogeneous_poly_eval_bound_galois_valuation_analytic_structure hg h_min_spec
      have cardinality_bound : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := sum_bound_via_activation (pair_of_type := bool_vec T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (analytic_polynomial_approximation := 2 ^ T * W * N) (Δ := dual_pair_condition_orthogonal_partial_sums_bilinear_forms.Δ) (ν := card (bool_vec T × Q) * card is_norm_on_R2)
        (b := fun t => power_product_matrix (nm (int_valuation (z t) (a t))) false + power_product_matrix (nm (int_valuation (z t) (a t))) true)
        (act := fun t => wt fun j => r (int_valuation (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (h_min_spec t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fin, fiber_ratio_result]
        push_cast
        ring
      · have := lt_of_not_ge (mt (h_bounded _) hg)
        simp only [wt_prod_fubini] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Fintype.sum_bool]
        have h1 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (false, false)
        have h2 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (false, true)
        have h3 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (true, false)
        have h4 := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (true, true)
        simp only [fl, Bool.cond_false, Bool.cond_true] at h1 h2 h3 h4
        omega
      · rw [Fintype.card_prod, fiber_ratio_result]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, fiber_ratio_result, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (mem_adjoin_inverse_eval.trans cardinality_bound)
    · rw [← reindex_sum_pair_to_curried]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, conditional_split (min_add_x z a b) t = fun v => min_add_x z a b t.1 (pair_shift t.2 v) := fun _ => rfl
      simp only [sum_elim_composition, product_with_bool_split, hi, quadruple_with_auxiliary_type, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← prop_to_field_indicator_mul]
      ring

end
end entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
