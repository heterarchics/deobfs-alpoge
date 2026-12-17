module

public import Proofs.recursive_construction_bound
public import Proofs.poly_circuit_encoding
public import Proofs.frame_counting_inequality

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.matrix_reduction_relation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma wt_prod_fubini {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma box_monotone_extension [Val] {T : ℕ} {ι : Type} [Fintype ι] {dual_basis_structure_galois_valuation_descent : Frame} {h i : ℕ} {p q : box_parameter} {f : (bool_vec T → ι → F) → weight_data}
    (H : Box dual_basis_structure_galois_valuation_descent h i p f) (e : p.poly_range_in_domain = q.poly_range_in_domain) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box dual_basis_structure_galois_valuation_descent h i q f := by
  obtain ⟨S, _, B, a, b, c, d⟩ := H
  have := Nat.mul_le_mul_right (2 ^ T) h1
  exact ⟨S, _, B, a.trans h4, b.mono h2 h3 fun _ _ => rfl,
    fun x => ⟨(c x).1.trans (pow_le_pow_right₀ one_le_two this), e ▸ (c x).2⟩, fun c' hc => e ▸ d c' (by omega)⟩

lemma weighted_sum_bound_box_counting_inequalities {bounded_valuation_growth : Type} [Fintype bounded_valuation_growth] {b : bounded_valuation_growth → ℝ} {act fl : bounded_valuation_growth → ℕ} {S : ℝ} {N w x σ prime_ideal_with_homogeneous_conditions Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * prime_ideal_with_homogeneous_conditions ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ prime_ideal_with_homogeneous_conditions) (h_index_3 : card bounded_valuation_growth * N ≤ prime_ideal_with_homogeneous_conditions) (hΔ : Δ ≤ prime_ideal_with_homogeneous_conditions * w)
    (hν : ν ≤ prime_ideal_with_homogeneous_conditions * w) : ∑ t, b t ≤ 2 * (card bounded_valuation_growth * S - Δ - ν) := by
  refine (sum_le_sum fun t _ => hb t).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← sum_mul, ← mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have h1 : 2 * (x + 2) * (∑ t, fl t) * w ≤ prime_ideal_with_homogeneous_conditions * w :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hfl).trans (by linarith))
  have h2 := Nat.mul_le_mul_right w hact
  have h3 := Nat.mul_le_mul_right w h_index_3
  rify at h1 h2 h3 hΔ hν
  push_cast
  linarith

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def int_valuation (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def sum_elim_with_parameter (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma sum_elim_coe_inl_eq (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (sum_elim_with_parameter e q v)) = int_valuation (fun v => y (e q v)) fun j => u (q, j) :=
  funext fun v => by rcases v with (_ | _) | _ <;> rfl

lemma reindex_sum_pair_to_curried {A : Type} [Fintype Q] [Fintype A] (f : (bool_vec T × Q → A → F) → weight_data) :
    ∑ u : bool_vec T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def bounded_by_m {bounded_valuation_growth A bounded_height_hom_structure : Type} [Fintype bounded_valuation_growth] [Fintype bounded_height_hom_structure] (fl : Bool × Bool → bounded_height_hom_structure → A) (σ : ℕ) (y : bounded_valuation_growth → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma box_weight_product_bound [Val] [Fintype Q] {bounded_height_hom_structure : Type} [Fintype bounded_height_hom_structure] {s : ℕ} {continuity_law_structure : ((X ⊕ A₁) ⊕ A₂ → F) → weight_data} (h : is_pi_partial_homeomorph s continuity_law_structure)
    (e : Q → X → Y) (fl : Bool × Bool → bounded_height_hom_structure → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × bounded_height_hom_structure) ≤ 2 ^ T) :
    expressible_by_small_shifted_circuit_single (4 * (10 ^ 5 * (card (Q × bounded_height_hom_structure) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : bool_vec T → Y ⊕ Q × (A₁ ⊕ A₂) → F => is_unit_of_is_unit_submodule (bounded_by_m fl σ fun (t : bool_vec T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : bool_vec T × Q, continuity_law_structure fun v => x t.1 (sum_elim_with_parameter e t.2 v) := by
  refine ((uniformly_expressible_family.prod_2 fun c : Bool × Bool => uniformly_expressible_family.of_le_pow_two (poly_count_leq (ι := Y ⊕ Q × (A₁ ⊕ A₂))
    (a := fun x (p : Q × bounded_height_hom_structure) => x (.inr (p.1, fl c p.2))) (fun _ => .G_base_variable _) σ hT)).mul
    (uniformly_expressible_family.implies_loc (measurable_finprod fun q => measurable_precompose h (sum_elim_with_parameter e q)))).mono (by simp) (by simp) fun _ x => ?_
  simp only [prod_ite_eq_ite_all, bounded_by_m, wt_prod_fubini, Fintype.sum_prod_type, Fintype.prod_prod_type]

lemma box_bool_split_equality [Fintype Q] {J coproduct_type Kv S : Type} (z : bool_vec T → Q × J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) (a b : bool_vec T → Q × S → F) :
    product_with_bool_split z * is_unit_of_is_unit_submodule (a = b) = ∏ t, homogeneous_prime_annihilator (fun j => conditional_split (merge_two_families z a b) t (.inl j)) *
      is_unit_of_is_unit_submodule (∀ j, conditional_split (merge_two_families z a b) t (.inr (false, j)) = conditional_split (merge_two_families z a b) t (.inr (true, j))) := by
  rw [prod_mul_distrib, prod_ite_eq_ite_all, Fintype.prod_prod_type]
  exact congrArg₂ _ rfl (prop_to_field_indicator_iff ⟨fun e _ _ => by subst e; rfl, fun e => funext₂ fun g p => e (g, p.1) p.2⟩)

theorem finite_product_over_index [Val] {dual_basis_structure_galois_valuation_descent : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {p' : box_parameter}
    (HI : recursive_construction_property dual_basis_structure_galois_valuation_descent.D i p x w s C) (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + 3) h) (Q J coproduct_type : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type]
    (hQ : card Q ≤ W) (left_kernel_of_one_minus_eps : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card coproduct_type ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.tendsto_cubic_bound h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : dual_basis_structure_galois_valuation_descent.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (restrict_theta_to_j : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ good_basis_data : (bool_vec T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → good_basis_data S) ∧
        Box dual_basis_structure_galois_valuation_descent h (i + 3) p' fun y : bool_vec T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          is_unit_of_is_unit_submodule (good_basis_data fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * product_with_bool_split y) :
    Box dual_basis_structure_galois_valuation_descent h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := fiber_structure x w)) := by
  obtain ⟨A₁, A₂, J', bounded_height_hom_structure, dimension_parameters, _, _, _, _, _, F₁, continuity_law_structure, r, f₁, f₂, nm, combined_param, vec_to_int, cF, cN, hL, struct_factor_bound_def, hr, E₁, E₂, hnm, h_k_g_snd⟩ :=
    HI J coproduct_type N k τ left_kernel_of_one_minus_eps hN hK hk ((Nat.mul_le_mul_right _ hC).trans hw)
  obtain ⟨good_basis_data, hG, hB⟩ := restrict_theta_to_j J' vec_to_int
  choose b hb term_mgvplw using h_k_g_snd
  have h_c0_le_n : C * N ≤ E * N := Nat.mul_le_mul_right _ hC
  have h_card_param_bound : card (A₁ ⊕ A₂) ≤ E * N * w := by simpa using combined_param.trans (Nat.mul_le_mul_right _ h_c0_le_n)
  have cs : C * N * (s + w) ≤ E * N * (s + w) := Nat.mul_le_mul_right _ h_c0_le_n
  have h_card_bound_7 : card (bool_vec T × Q) ≤ 2 ^ T * W := by simpa using hQ
  have h_card_bound_21 : card (Q × bounded_height_hom_structure) ≤ W * (E * N) := by simpa using Nat.mul_le_mul hQ (cF.trans h_c0_le_n)
  have norm_squared_bound : ∀ z, support_in_range 0 (i + 2) (continuity_law_structure z * homogeneous_prime_annihilator (r z)) ∧ hermitian_norm dual_basis_structure_galois_valuation_descent.D (continuity_law_structure z * homogeneous_prime_annihilator (r z)) ≤ 2 ^ (E * N * (s + w)) := fun z =>
    ⟨((struct_factor_bound_def z).1.mono (by omega) le_rfl).mul (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain, sup_det_mul_bound.trans ((mul_le_of_le_one_right
      (sup_det_nonneg _ _) (weight_valuation_le_one _)).trans ((struct_factor_bound_def z).2.trans (pow_le_pow_right₀ one_le_two cs)))⟩
  let fl : Bool × Bool → bounded_height_hom_structure → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  refine box_monotone_extension (Box.Box_extend (m := m) (e := 3) _ (fun y p => r (fun v => y (sum_elim_with_parameter pair_shift p.1 v)) p.2) (fun p => (hr p.2).multi_poly_index_map _)
    (box_weight_product_bound hL pair_shift fl σ (h_card_bound_21.trans hT)) (fun y => ⟨?_, ?_⟩) (fun c hc => ?_) hB) rfl ?_ ?_ le_rfl ?_
  · refine sup_det_mul_bound.trans ((mul_le_of_le_one_left (sup_det_nonneg _ _) (weight_valuation_le_one _)).trans ?_)
    refine (weight_finset_prod_le_circuit_complexity_encoding _ _).trans ((prod_le_prod₀ (fun _ _ => sup_det_nonneg _ _) fun _ _ => (struct_factor_bound_def _).2).trans ?_)
    rw [prod_const, card_univ, ← pow_mul]
    refine pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul cs h_card_bound_7).trans ?_)
    rw [mul_comm (2 ^ T), ← mul_assoc, mul_comm _ W]
    exact Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ (by omega)) hm)
  · exact (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.prod_2 fun _ _ => (struct_factor_bound_def _).1.mono (by omega) (by omega))
  · have hc' : c + card (bool_vec T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + dual_basis_structure_galois_valuation_descent.s ≤ h := by
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left ((Nat.mul_le_mul_right _ h_card_bound_7).trans ?_) _) _) hc
      rw [mul_assoc, mul_comm]
      exact Nat.mul_le_mul_right _ hm
    have R₁ := product_sum_bound_under_flatness (E₁.mono (Nat.le_mul_of_pos_left N hE) ((Nat.mul_le_mul_left _ (by omega)).trans cs))
      (E₂.mono h_c0_le_n cs) (hF.sub_2 le_rfl (by omega) (by omega)) (m' := E * N * w)
      (by rw [card_function_type_box_counting_inequalities_2, ZMod.card]; exact Nat.pow_le_pow_right two_pos (le_trans (by simp) h_card_param_bound)) hc'
      (predicate_monotone_in_upper_bound hp (Nat.mul_le_mul_right _ h_card_bound_7)) fun z => conditional_split (merge_two_families z.1 z.2.1 z.2.2)
    have R₂ := frame_counting_inequality (T := T) (Q := Q) (c := c) (i := i + 2) (hF.sub_2 (by omega) (by omega) le_rfl)
      (fun z a => continuity_law_structure (int_valuation z a) * homogeneous_prime_annihilator (r (int_valuation z a))) (fun z a => nm (int_valuation z a)) b (fun _ _ => norm_squared_bound _)
      (m' := E * N * w) (by rw [card_function_type_box_counting_inequalities_2, ZMod.card]; exact Nat.pow_le_pow_right two_pos h_card_param_bound)
      (by rw [mul_add] at hc'; omega) (fun ν c => (hb ν c).congr fun z => sum_decompose_sum_type_circuit_complexity_encoding_2 _) (fun _ y => bounded_by_m fl σ y)
      (fun z y => good_basis_data fun t => r (int_valuation (z (t.1, t.2.1)) (y (t.1, t.2.1))) (t.2.2, .inl (.inl true)))
      (fun z y z' y' e => ⟨fun H c => ?_, fun H => ?_⟩) fun z y mollified_bound term_neg_x nz => ?_
    · refine (R₁.trans (R₂.congr (fun z a a' => ?_) fun _ _ _ => rfl)).congr (fun z a a' => box_bool_split_equality ..)
        fun z a a' => ?_
      · rw [sum_elim_decomposition_circuit_complexity_encoding]
        refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => congrArg₂ _ (prop_to_field_indicator_iff ?_) rfl
        rw [bounded_by_m, Prod.forall, Bool.forall_bool]
        rfl
      · rw [← reindex_sum_pair_to_curried]
        refine sum_congr rfl fun u _ => ?_
        simp only [product_with_bool_split, sum_elim_coe_inl_eq, prod_mul_distrib, ← prop_to_field_indicator_mul, Fintype.prod_prod_type]
        exact mul_mul_mul_comm ..
    · refine le_trans (sum_le_sum fun t _ => le_of_eq (congrArg wt (funext fun j => ?_))) (H c)
      rcases c with ⟨_ | _, c⟩
      exacts [((hnm _ _ (e t)).2 c j).1.symm, ((hnm _ _ (e t)).2 c j).2.symm]
    · simpa only [(hnm _ _ (e _)).1] using H
    · refine (weighted_sum_bound_box_counting_inequalities (Δ := dual_basis_structure_galois_valuation_descent.Δ) (ν := card (bool_vec T × Q) * card dimension_parameters) (fun t => term_mgvplw _ _ rfl (nz t)) ?_ ?_ hσ
        (Nat.mul_le_mul_right _ h_card_bound_7) hΔ ?_).trans_eq ?_
      · have := not_le.1 (mt (hG _) term_neg_x)
        rw [wt_prod_fubini, show 64 * N * W * 2 ^ T = 64 * (2 ^ T * W * N) by ring] at this
        simpa only [wt_prod_fubini, Fintype.sum_prod_type] using this.le
      · have := sum_le_card_nsmul univ _ σ fun c _ => mollified_bound c
        rw [sum_comm, card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at this
        refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) this
        rw [Fintype.sum_prod_type, sum_add_distrib, add_comm]
        symm
        rw [Fintype.sum_bool]
        rfl
      · rw [mul_assoc _ N]
        refine Nat.mul_le_mul h_card_bound_7 (cN.trans ?_)
        rw [mul_comm C, mul_assoc]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      · simp only [Fintype.card_prod, Fintype.card_fin, card_function_type_box_counting_inequalities_2, ZMod.card]
        push_cast
        ring
  · exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul hQ h_card_param_bound) _) _
  · refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul hQ cs))
      (by simpa using Nat.mul_le_mul hQ h_card_param_bound)) _
    omega
  · exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) left_kernel_of_one_minus_eps)) _

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.matrix_reduction_relation
