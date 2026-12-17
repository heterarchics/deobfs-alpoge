module
public import Proofs.recursive_decomposition_step
public import Proofs.circuit_complexity_encoding_10
public import Proofs.frame_counting_inequality
import Proofs.sum_type_complexity_framework

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.matrix_reduction_relation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma wt_prod_fubini {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma box_monotonicity [Val] {T : ℕ} {ι : Type} [Fintype ι] {period_domain_seminorm_axiom_bundle : Frame} {h i : ℕ} {p q : box_parameter} {f : (bool_vec T → ι → F) → p_adic_condition}
    (H : Box period_domain_seminorm_axiom_bundle h i p f) (e : p.term_soudpy = q.term_soudpy) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box period_domain_seminorm_axiom_bundle h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, uniformly_expressible_family.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

lemma sum_bound_via_activation {integral_matrix : Type} [Fintype integral_matrix] {b : integral_matrix → ℝ} {act fl : integral_matrix → ℕ} {S : ℝ} {N w x σ analytic_with_poly_derivatives Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * analytic_with_poly_derivatives ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ analytic_with_poly_derivatives) (h_index_2 : card integral_matrix * N ≤ analytic_with_poly_derivatives) (hΔ : Δ ≤ analytic_with_poly_derivatives * w)
    (hν : ν ≤ analytic_with_poly_derivatives * w) : ∑ t, b t ≤ 2 * (card integral_matrix * S - Δ - ν) := by
  have h_act_def : (64 * analytic_with_poly_derivatives : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have floor_add_one_2 : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ analytic_with_poly_derivatives := by exact_mod_cast hσ
  have h_card_mul_le_bound : (card integral_matrix * N : ℝ) ≤ analytic_with_poly_derivatives := by exact_mod_cast h_index_2
  have delta_ne_zero_3 : (Δ : ℝ) ≤ analytic_with_poly_derivatives * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ analytic_with_poly_derivatives * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card integral_matrix * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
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

lemma reindex_sum_pair_to_curried {A : Type} [Fintype Q] [Fintype A] (f : (bool_vec T × Q → A → F) → p_adic_condition) :
    ∑ u : bool_vec T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def shift_le_out {integral_matrix A filtration_structure_filtration_weight_decomposition : Type} [Fintype integral_matrix] [Fintype filtration_structure_filtration_weight_decomposition] (fl : Bool × Bool → filtration_structure_filtration_weight_decomposition → A) (σ : ℕ) (y : integral_matrix → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma box_construction_with_coproduct [Val] [Fintype Q] {filtration_structure_filtration_weight_decomposition : Type} [Fintype filtration_structure_filtration_weight_decomposition] {s : ℕ} {good_point_structure_analytic_rigidity_jet_transfer : ((X ⊕ A₁) ⊕ A₂ → F) → p_adic_condition} (h : expressible_by_small_circuit s good_point_structure_analytic_rigidity_jet_transfer)
    (e : Q → X → Y) (fl : Bool × Bool → filtration_structure_filtration_weight_decomposition → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × filtration_structure_filtration_weight_decomposition) ≤ 2 ^ T) :
    expressible_by_small_shifted_circuit_single (4 * (10 ^ 5 * (card (Q × filtration_structure_filtration_weight_decomposition) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : bool_vec T → Y ⊕ Q × (A₁ ⊕ A₂) → F => lift_equiv (shift_le_out fl σ fun (t : bool_vec T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : bool_vec T × Q, good_point_structure_analytic_rigidity_jet_transfer fun v => x t.1 (sum_elim_with_parameter e t.2 v) := by
  have hb : uniformly_expressible_family (card (Bool × Bool) * (10 ^ 5 * (card (Q × filtration_structure_filtration_weight_decomposition) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : bool_vec T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, lift_equiv (∑ g, wt (fun k : Q × filtration_structure_filtration_weight_decomposition => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    uniformly_expressible_family.height_prod_le fun c => uniformly_expressible_family.of_exists_and_bound (weight_sum_indicator_complexity (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : uniformly_expressible_family (card Q * s) 0 fun (_ : Unit) (x : bool_vec T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, good_point_structure_analytic_rigidity_jet_transfer fun v => x g (sum_elim_with_parameter e q v) := uniformly_expressible_family.unit_avoidance_subset (product_measure_bound fun q => reindex_preserves_measure h (sum_elim_with_parameter e q))
  refine uniformly_expressible_family.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [shift_le_out, ← indicator_prod_eq_forall (K := p_adic_condition)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => prop_to_field_indicator_iff (K := p_adic_condition) ?_
    simp only [Fintype.sum_prod_type, wt_prod_fubini]
  · exact (Fintype.prod_prod_type fun t : bool_vec T × Q => good_point_structure_analytic_rigidity_jet_transfer fun v => x t.1 (sum_elim_with_parameter e t.2 v)).symm

lemma weight_product_factorization [Fintype Q] {J hensel_lift_structure Kv S : Type} (z : bool_vec T → Q × J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F) (a b : bool_vec T → Q × S → F) :
    product_with_bool_split z * lift_equiv (a = b) = ∏ t, e7_structure (fun j => conditional_split (min_add_x z a b) t (.inl j)) *
      lift_equiv (∀ j, conditional_split (min_add_x z a b) t (.inr (false, j)) = conditional_split (min_add_x z a b) t (.inr (true, j))) := by
  simp only [product_with_bool_split, conditional_split, min_add_x, pair_shift, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, indicator_prod_eq_forall]
  congr 1
  exact prop_to_field_indicator_iff ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma boolean_prop_weight_bound (P : Prop) {lo hi : ℕ} : central_idempotent_structure lo hi (lift_equiv P : p_adic_condition) := by
  unfold lift_equiv; split_ifs
  · simpa using central_idempotent_structure.val_int_int_cast (lo := lo) (hi := hi) 1
  · exact central_idempotent_structure.integrable_zero_2

theorem finite_product_over_index [Val] {period_domain_seminorm_axiom_bundle : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {p' : box_parameter}
    (HI : recursive_decomposition_property period_domain_seminorm_axiom_bundle.D i p x w s C) (hF : period_domain_seminorm_axiom_bundle.Flat i (i + 3) h) (Q J hensel_lift_structure : Type) [Fintype Q] [Fintype J] [Fintype hensel_lift_structure]
    (hQ : card Q ≤ W) (left_kernel_of_one_minus_eps : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card hensel_lift_structure ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.parameter_constraints_modular_lift_approximations h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : period_domain_seminorm_axiom_bundle.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (restrict_theta_to_j : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → good_function_structure_probabilistic_independence_bounds S) ∧
        Box period_domain_seminorm_axiom_bundle h (i + 3) p' fun y : bool_vec T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          lift_equiv (good_function_structure_probabilistic_independence_bounds fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * product_with_bool_split y) :
    Box period_domain_seminorm_axiom_bundle h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (product_with_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := structure_factorization_bound x w)) := by
  obtain ⟨A₁, A₂, J', filtration_structure_filtration_weight_decomposition, seminorm_structure, _, _, _, _, _, F₁, good_point_structure_analytic_rigidity_jet_transfer, r, f₁, f₂, nm, hA, hJ', h_eval_factor, mem_adjoin_inverse_eval, h_transpose_commute, hLc, hr, A_succ2_E1, E2, hnm, h_k_g_snd⟩ :=
    HI J hensel_lift_structure N k τ left_kernel_of_one_minus_eps hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨good_function_structure_probabilistic_independence_bounds, h_bounded, hB⟩ := restrict_theta_to_j J' hJ'
  choose sign_form h_place_height hbb' using h_k_g_snd
  have fiber_ratio_result : card (bool_vec T) = 2 ^ T := by simp
  have combined_param : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have supported_by_K_only : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card filtration_structure_filtration_weight_decomposition ≤ W * (E * N) := Nat.mul_le_mul hQ (h_eval_factor.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → filtration_structure_filtration_weight_decomposition → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have bounded_at_level := box_construction_with_coproduct (T := T) h_transpose_commute (pair_shift (Q := Q) (Λ := J × ((Bool ⊕ hensel_lift_structure) ⊕ structure_factorization_bound x w)) (S := J × structure_factorization_bound x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ ceil_t_pow : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.depends_on_single_coord
      fun v : ((Q × J × ((Bool ⊕ hensel_lift_structure) ⊕ structure_factorization_bound x w) ⊕ Bool × Q × J × structure_factorization_bound x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (sum_elim_with_parameter pair_shift ceil_t_pow.1 u)) ceil_t_pow.2 := fun ceil_t_pow => by
    obtain ⟨i₀, φ, hφ⟩ := hr ceil_t_pow.2
    exact ⟨sum_elim_with_parameter pair_shift ceil_t_pow.1 i₀, φ, fun v => hφ _⟩
  have H := Box.box_extend (f := product_with_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := structure_factorization_bound x w)) (e := 3) (m := m) _ _ hr' bounded_at_level
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) left_kernel_of_one_minus_eps)
    refine box_monotonicity H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨transcendence_height_bounds.indicator_mul_commute.trans ((transcendence_height_bounds.product_size_bound fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (boolean_prop_weight_bound _).mul (central_idempotent_structure.height_prod_le fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, fiber_ratio_result, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (supported_by_K_only.trans hm')
  · intro c hc
    have norm_inv_two_complex_le_one : c + card (bool_vec T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + period_domain_seminorm_axiom_bundle.s ≤ h := by
      have : card (bool_vec T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, fiber_ratio_result, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have h_ineq_2 : C * N * w ≤ E * N * w := by gcongr
    have galois_root_adjoin := product_sum_bound_box_counting_inequalities (Z := bool_vec T → Q × (J × ((Bool ⊕ hensel_lift_structure) ⊕ structure_factorization_bound x w)) → F) (divisibility_data := bool_vec T → Q × (J × structure_factorization_bound x w) → F)
      (integral_matrix := bool_vec T × Q) (m' := E * N * w) (σ := σ)
      (A_succ2_E1.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.sub_2 le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) norm_inv_two_complex_le_one
      (monotone_in_u hp (by rw [Fintype.card_prod, fiber_ratio_result]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => conditional_split (min_add_x q.1 q.2.1 q.2.2) t
    have hc3 : c + card (bool_vec T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (bool_vec T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, fiber_ratio_result, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → p_adic_condition, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let hypothesis_structure_nonzero_weights : (bool_vec T × Q → integer_valued_function J hensel_lift_structure x w → F) → (bool_vec T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      good_function_structure_probabilistic_independence_bounds fun rr => r (int_valuation (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : bool_vec T × Q → integer_valued_function J hensel_lift_structure x w → F) (a : bool_vec T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (int_valuation (z t) (a t)) = nm (int_valuation (z' t) (a' t))) → (shift_le_out fl σ a → shift_le_out fl σ a') ∧ (hypothesis_structure_nonzero_weights z' a' → hypothesis_structure_nonzero_weights z a) := by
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
    refine is_morphism_data.trans (k := 2) (k' := 1) (is_morphism_data.congr galois_root_adjoin (fun z a b => ?_) (fun z a b => ?_))
      (is_morphism_data.congr (frame_counting_inequality (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.sub_2 (by omega) (by omega) le_rfl) (fun z a => good_point_structure_analytic_rigidity_jet_transfer (int_valuation z a) * e7_structure (r (int_valuation z a))) (fun z a => nm (int_valuation z a)) sign_form
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (boolean_prop_weight_bound _),
          by rw [mul_comm]; exact transcendence_height_bounds.indicator_mul_commute.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact h_place_height ν c) (fun _ y => shift_le_out fl σ y) hypothesis_structure_nonzero_weights hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact weight_product_factorization z a b
    · rw [sum_decompose_sum_type_circuit_complexity_encoding_3]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine prop_to_field_indicator_iff (K := p_adic_condition) ?_
      simp only [shift_le_out, counting_estimate_sieve, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a homogeneous_poly_eval_bound_galois_valuation_analytic_structure hg h_min_spec
      have cardinality_bound : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := sum_bound_via_activation (integral_matrix := bool_vec T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (analytic_with_poly_derivatives := 2 ^ T * W * N) (Δ := period_domain_seminorm_axiom_bundle.Δ) (ν := card (bool_vec T × Q) * card seminorm_structure)
        (b := fun t => sign_form (nm (int_valuation (z t) (a t))) false + sign_form (nm (int_valuation (z t) (a t))) true)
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
      simp only [sum_elim_composition, product_with_bool_split, hi, hypothesis_structure_nonzero_weights, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← prop_to_field_indicator_mul]
      ring

end
end entropy_decomposition_determinant.circuit_complexity_encoding.matrix_reduction_relation
