module
public import Proofs.derivation_span_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.valuation_height_bounds_2
open Module diophantine_approximation_height_bounds Filter Matrix bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois

section Algebra
variable {K : Type} [Field K] [CharZero K] {r : ℕ}

def derivation_ratio_matrix (v : Fin r → Derivation ℚ K K) (f : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

def global_map (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) : Derivation ℚ K K :=
  ∑ b, (derivation_ratio_matrix v f)⁻¹ a b • v b

theorem wronskian_update_col (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    derivation_ratio_matrix v (Function.update f a g) = (derivation_ratio_matrix v f).updateCol a fun b => v b g / g := by
  ext b k
  by_cases h : k = a
  · subst h; simp [derivation_ratio_matrix, Matrix.updateCol_apply]
  · simp [derivation_ratio_matrix, Matrix.updateCol_apply, Function.update_apply, h]

theorem derivation_from_inverse_matrix_expanded (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    global_map v f a g = ∑ b, (derivation_ratio_matrix v f)⁻¹ a b * v b g := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K))
    (fun b => (derivation_ratio_matrix v f)⁻¹ a b • v b) Finset.univ) g
  simpa [global_map, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem wronskian_det_update_relation (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (hf : (derivation_ratio_matrix v f).det ≠ 0) (a : Fin r)
    {g : K} (hg : g ≠ 0) :
    global_map v f a g * (derivation_ratio_matrix v f).det = g * (derivation_ratio_matrix v (Function.update f a g)).det := by
  have hc : ((derivation_ratio_matrix v f)⁻¹ *ᵥ fun b => v b g / g) a =
      ((derivation_ratio_matrix v f).det)⁻¹ * (derivation_ratio_matrix v (Function.update f a g)).det := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, wronskian_update_col]
    simp [Matrix.cramer_apply, Ring.inverse_eq_inv']
  have hs : ∑ b, (derivation_ratio_matrix v f)⁻¹ a b * v b g = g * ((derivation_ratio_matrix v f)⁻¹ *ᵥ fun b => v b g / g) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [derivation_from_inverse_matrix_expanded, hs, hc]
  field_simp


theorem iterated_derivation_succ (D : Fin r → Derivation ℚ K K) {m : ℕ} (a : Fin (m + 1) → Fin r) (y : K) :
    product_eval (D ∘ a) y = D (a 0) (product_eval (D ∘ Fin.tail a) y) := by
  simp [product_eval, List.ofFn_succ, Function.comp_def, Fin.tail]

theorem iterated_derivation_zero_wronskian_derivation_construction (D : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : product_eval (D ∘ a) y = y := by
  simp [product_eval]

theorem iterated_derivation_bound_wronskian_derivation_construction (D : Fin r → Derivation ℚ K K) (φ : K → ℝ) (hφ : ∀ z, 0 ≤ φ z) {e : ℝ} (he : 1 ≤ e)
    {x : K} (hx : φ x ≤ 1) {m : ℕ}
    (reduce_polynomial_identity_to_S : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      φ (D b (product_eval (D ∘ a) x)) ≤ e * max 1 (φ (product_eval (D ∘ a) x)) ^ 2) :
    ∀ j ≤ m, ∀ a : Fin j → Fin r, φ (product_eval (D ∘ a) x) * e ≤ e ^ 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [iterated_derivation_zero_wronskian_derivation_construction, pow_zero, pow_one]
    exact mul_le_of_le_one_left (by linarith) hx
  | succ j ih =>
    intro hj a
    rw [iterated_derivation_succ]
    have h1 := reduce_polynomial_identity_to_S j (by omega) (Fin.tail a) (a 0)
    have h2 := ih (by omega) (Fin.tail a)
    have ht := hφ (product_eval (D ∘ Fin.tail a) x)
    have h3 : e * max 1 (φ (product_eval (D ∘ Fin.tail a) x)) ≤ e ^ 2 ^ j := by
      rw [mul_max_of_nonneg _ _ (by linarith), mul_one]
      exact max_le (le_self_pow₀ he (by positivity)) (by linarith [mul_comm (φ (product_eval (D ∘ Fin.tail a) x)) e])
    calc φ (D (a 0) (product_eval (D ∘ Fin.tail a) x)) * e
        ≤ e * max 1 (φ (product_eval (D ∘ Fin.tail a) x)) ^ 2 * e := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (e * max 1 (φ (product_eval (D ∘ Fin.tail a) x))) ^ 2 := by ring
      _ ≤ (e ^ 2 ^ j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)) h3 2
      _ = e ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]

end Algebra

theorem nonarchimedean_one_plus_s {q : Nat.Primes} (hna : IsNonarchimedean (choose_witness (some q))) {s : ℚ}
    (hs : choose_witness (some q) s < 1) : choose_witness (some q) (1 + s) = 1 := by
  have h := IsNonarchimedean.add_eq_max_of_ne (f := choose_witness (some q)) (hna := hna)
    (f_neg := fun z => AbsoluteValue.map_neg _ z) (a := 1) (b := s) (by rw [map_one]; exact hs.ne')
  rw [h, map_one]
  exact max_eq_left hs.le

theorem derivation_valuation_bound_wronskian_derivation_construction {𝒮 : setup_data} (X : structure_submodule_embedding_data 𝒮) (option_eval_helper : product_formula_axiom) (i : ℕ) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (v_le_bound_expr : ∀ g ∈ Φ', X.valid_row_add_condition i w g →
      choose_witness w (𝒮.𝔸.val i (X.ι (D g))) * V ≤ choose_witness w (𝒮.𝔸.val i (X.ι g)) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (h0 : 𝒮.𝔸.val i 0 = 0) (hm1 : 𝒮.𝔸.val i (-1) = -1)
    (hy1 : 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y))
    (hy2 : 𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹)
    (h_recursion_snd : y ≠ 0 → 𝒮.𝔸.val i (X.ι (D y)) = -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (D (1 + y⁻¹)))) :
    choose_witness w (𝒮.𝔸.val i (X.ι (D y))) * V ≤ max 1 (choose_witness w (𝒮.𝔸.val i (X.ι y))) ^ 2 * V' := by
  obtain ⟨t, ht⟩ : ∃ t, 𝒮.𝔸.val i (X.ι y) = t := ⟨_, rfl⟩
  rw [ht] at hy1 hy2 h_recursion_snd ⊢
  have hM : 1 ≤ max 1 (choose_witness w t) := le_max_left _ _
  have m_eq_n_mul_two_t : choose_witness w t ≤ max 1 (choose_witness w t) := le_max_right _ _
  have hM2 : max 1 (choose_witness w t) ≤ max 1 (choose_witness w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · have hD : D y = 0 := by rw [hy, map_zero]
    rw [hD, map_zero, h0, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, h_middle_component, h2Φ⟩ := hmem hy
  have h_y_neg_one : y = -1 → t = -1 := fun h => by rw [← ht, h, map_neg, map_one, hm1]
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := option_eval_helper.2.1 q
    have h_valid_row_add : ∀ g, choose_witness (some q) (𝒮.𝔸.val i (X.ι g)) = 1 → X.valid_row_add_condition i (some q) g := by
      intro g h q' hq' _
      cases hq'
      rw [← option_eval_helper.1]
      exact h
    rcases lt_trichotomy (choose_witness (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := h_y_neg_one (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : choose_witness (some q) (𝒮.𝔸.val i (X.ι (1 + y))) = 1 := by
        rw [hy1]; exact nonarchimedean_one_plus_s hna hlt
      have hk := v_le_bound_expr (1 + y) (h_middle_component hne1) (h_valid_row_add _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := v_le_bound_expr y hyΦ (h_valid_row_add _ (by rw [ht]; exact heq))
      rw [ht, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have height_of_finite_family_nonneg : t ≠ 0 := by
        intro h; rw [h, map_zero] at hgt; linarith
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [h_y_neg_one hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : choose_witness (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hg : choose_witness (some q) (𝒮.𝔸.val i (X.ι (1 + y⁻¹))) = 1 := by
        rw [hy2]; exact nonarchimedean_one_plus_s hna hinv
      have hk := v_le_bound_expr (1 + y⁻¹) (h2Φ hne1) (h_valid_row_add _ hg)
      rw [hg, one_mul] at hk
      rw [h_recursion_snd hy, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := v_le_bound_expr y hyΦ (fun q hq h_q_exists_4 => absurd ⟨q, hq, h_q_exists_4⟩ hw)
    rw [ht] at hk
    calc _ ≤ choose_witness w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (m_eq_n_mul_two_t.trans hM2) hV'


theorem _root_.bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.auxiliary_condition_chain_holds : auxiliary_condition_implication := by
  intro values option_eval_helper prop_lift_pres_b 𝒮 X Φ S r m v hΦ boolean_component_weight
  classical
  obtain ⟨hq, hneg, hinv, -, -, -, -, det_bound_divisibility⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => product_eval (global_map v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  let P' : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ'
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have phi_nonzero : ∀ g ∈ Φ', g ≠ 0 := by
    intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hΦ.1 g h
    · exact (Finset.mem_filter.1 h).2
  have h_pair_in_s : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have h_product_eval : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, product_eval (global_map v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  refine ⟨Φ', fun f => (derivation_ratio_matrix v f)⁻¹,
    ⟨phi_nonzero, fun k => ⟨hsub (hΦ.2 k).1, hsub (hΦ.2 k).2.1, hsub (hΦ.2 k).2.2⟩⟩, hsub, ?_⟩
  have hvol := (prop_lift_pres_b 𝒮 X Φ (Fin r) v r v hΦ boolean_component_weight boolean_component_weight rfl).1
  have e0 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i h
    simpa using h
  have h_eventually_neg_one : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (-1) = -1 := by
    filter_upwards [hq (-1)] with i h
    simpa using h
  have h_eventually_det : ∀ᶠ i in 𝒮.U, ∀ f ∈ P', 𝒮.𝔸.val i (X.ι (derivation_ratio_matrix v f).det) =
      ((Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i)).det := by
    rw [Filter.eventually_all_finset]
    intro f _
    have hι : X.ι (derivation_ratio_matrix v f).det = (Matrix.of fun b a => X.ι (v a (f b) / f b)).det := by
      rw [RingHom.map_det, ← Matrix.det_transpose]
      congr 1
    rw [hι]
    exact det_bound_divisibility (Fin r) _
  have h_eventually_3 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ g ∈ Φ',
      𝒮.𝔸.val i (X.ι (global_map v f a g) * X.ι (derivation_ratio_matrix v f).det) =
        𝒮.𝔸.val i (X.ι (global_map v f a g)) * 𝒮.𝔸.val i (X.ι (derivation_ratio_matrix v f).det) ∧
      𝒮.𝔸.val i (X.ι g * X.ι (derivation_ratio_matrix v (Function.update f a g)).det) =
        𝒮.𝔸.val i (X.ι g) * 𝒮.𝔸.val i (X.ι (derivation_ratio_matrix v (Function.update f a g)).det) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro g _
    exact (𝒮.𝔸.val_mul _ _).and (𝒮.𝔸.val_mul _ _)
  have eval_mv_poly_map : ∀ᶠ i in 𝒮.U, ∀ y ∈ Y, 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y) ∧
      𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹ := by
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_add 1 (X.ι y), 𝒮.𝔸.val_add 1 (X.ι y)⁻¹, hinv (X.ι y), 𝒮.𝔸.val_one]
      with i h1 h2 h3 h4
    simp only [map_add, map_one, map_inv₀]
    exact ⟨by rw [h1, h4], by rw [h2, h3, h4]⟩
  have scaled_product_param : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ y ∈ Y,
      𝒮.𝔸.val i (-(X.ι y) ^ 2 * X.ι (global_map v f a (1 + y⁻¹))) =
        -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (global_map v f a (1 + y⁻¹))) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_mul (-(X.ι y) ^ 2) (X.ι (global_map v f a (1 + y⁻¹))), hneg ((X.ι y) ^ 2),
      𝒮.𝔸.val_mul (X.ι y) (X.ι y)] with i h1 h2 h3
    rw [h1, h2, sq (X.ι y), h3]
    ring
  filter_upwards [hvol, e0, h_eventually_neg_one, h_eventually_det, h_eventually_3, eval_mv_poly_map, scaled_product_param] with i hvol e0 h_eventually_neg_one h_eventually_det h_eventually_3 eval_mv_poly_map scaled_product_param
  intro w
  obtain ⟨V, deriv_norm_bound⟩ : ∃ V, max_det_abs (choose_witness w) (prodLift_x X Φ (derivation_log_map X v) i w) = V := ⟨_, rfl⟩
  obtain ⟨V', h_param_bound_2⟩ : ∃ V', max_det_abs (choose_witness w) (prodLift_x X Φ' (derivation_log_map X v) i w) = V' := ⟨_, rfl⟩
  have hV : 0 < V := deriv_norm_bound ▸ hvol.1 w
  have height_bound_bilinear : ∀ (Ψ : Finset X.K) (f : Fin r → Ψ), (∀ k, X.valid_row_add_condition i w (f k)) →
      (Matrix.of fun b a => prodLift_x X Ψ (derivation_log_map X v) i w (f b) a) =
        (Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i) := by
    intro Ψ f hf
    ext b a
    simp [prodLift_x, hf b, derivation_log_map]
  have kernel_nonzero : Nonempty (Fin r → Φ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : max_det_abs (choose_witness w) (prodLift_x X Φ (derivation_log_map X v) i w) = 0 := Real.iSup_of_isEmpty _
    rw [deriv_norm_bound] at h0
    linarith
  obtain ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin r → Φ => choose_witness w (Matrix.of fun b a => prodLift_x X Φ (derivation_log_map X v) i w (f b) a).det)
  have h_equiv_eq : choose_witness w (Matrix.of fun b a => prodLift_x X Φ (derivation_log_map X v) i w (pair_zero_eq_encode_decode_state b) a).det = V := by
    rw [← deriv_norm_bound]; exact rational_in_zmultiples_implies_zero
  have h_row_add_valid : ∀ k, X.valid_row_add_condition i w (pair_zero_eq_encode_decode_state k) := by
    intro k
    by_contra hk
    have h0 : (Matrix.of fun b a => prodLift_x X Φ (derivation_log_map X v) i w (pair_zero_eq_encode_decode_state b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [prodLift_x, hk]
    rw [h0, map_zero] at h_equiv_eq
    linarith
  let ackermann_13 : Fin r → X.K := fun k => pair_zero_eq_encode_decode_state k
  have h_ackermann_mem : ackermann_13 ∈ P := Fintype.mem_piFinset.2 fun k => (pair_zero_eq_encode_decode_state k).2
  have h_ackermann_in_p : ackermann_13 ∈ P' := Fintype.mem_piFinset.2 fun k => hsub (pair_zero_eq_encode_decode_state k).2
  have h_scalar_det_zero : choose_witness w (𝒮.𝔸.val i (X.ι (derivation_ratio_matrix v ackermann_13).det)) = V := by
    rw [h_eventually_det ackermann_13 h_ackermann_in_p, ← h_equiv_eq, height_bound_bilinear Φ pair_zero_eq_encode_decode_state h_row_add_valid]
  have h_nonzero_det : (derivation_ratio_matrix v ackermann_13).det ≠ 0 := by
    intro h
    rw [h, map_zero, e0, map_zero] at h_scalar_det_zero
    linarith
  have hle : ∀ f ∈ P', (∀ k, X.valid_row_add_condition i w (f k)) → choose_witness w (𝒮.𝔸.val i (X.ι (derivation_ratio_matrix v f).det)) ≤ V' := by
    intro f hf bilinear_form_add_left_pointwise_product_bilinear_shift
    have finrank_pos_3 : ∀ k, f k ∈ Φ' := Fintype.mem_piFinset.1 hf
    let f' : Fin r → Φ' := fun k => ⟨f k, finrank_pos_3 k⟩
    rw [h_eventually_det f hf, ← height_bound_bilinear Φ' f' bilinear_form_add_left_pointwise_product_bilinear_shift, ← h_param_bound_2]
    exact le_ciSup (f := fun f : Fin r → Φ' => choose_witness w (Matrix.of fun b a => prodLift_x X Φ' (derivation_log_map X v) i w (f b) a).det)
      (Set.finite_range _).bddAbove f'
  have h_exp_v_ge_one : V ≤ V' := by
    rw [← h_scalar_det_zero]; exact hle ackermann_13 h_ackermann_in_p h_row_add_valid
  refine ⟨ackermann_13, fun k => ⟨(pair_zero_eq_encode_decode_state k).2, h_row_add_valid k⟩, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_nonzero_det), ?_⟩
  intro x hx hx1 a
  have v_le_bound_expr : ∀ b : Fin r, ∀ g ∈ Φ', X.valid_row_add_condition i w g →
      choose_witness w (𝒮.𝔸.val i (X.ι (global_map v ackermann_13 b g))) * V ≤ choose_witness w (𝒮.𝔸.val i (X.ι g)) * V' := by
    intro b g hg hga
    have fiber_product_construction := congrArg (fun z => choose_witness w (𝒮.𝔸.val i (X.ι z))) (wronskian_det_update_relation v ackermann_13 h_nonzero_det b (phi_nonzero g hg))
    simp only [map_mul] at fiber_product_construction
    rw [(h_eventually_3 ackermann_13 h_ackermann_mem b g hg).1, (h_eventually_3 ackermann_13 h_ackermann_mem b g hg).2, map_mul, map_mul, h_scalar_det_zero] at fiber_product_construction
    have bound_monotone_exponent : Function.update ackermann_13 b g ∈ P' := Fintype.mem_piFinset.2 fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hg
      · simpa [Function.update_apply, hk] using hsub (pair_zero_eq_encode_decode_state k).2
    have h_upper_bound_3 : ∀ k, X.valid_row_add_condition i w (Function.update ackermann_13 b g k) := by
      intro k
      by_cases hk : k = b
      · subst hk; simpa using hga
      · simpa [Function.update_apply, hk] using h_row_add_valid k
    rw [fiber_product_construction]
    exact mul_le_mul_of_nonneg_left (hle _ bound_monotone_exponent h_upper_bound_3) ((choose_witness w).nonneg _)
  have reduce_polynomial_identity_to_S : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      choose_witness w (𝒮.𝔸.val i (X.ι (global_map v ackermann_13 b (product_eval (global_map v ackermann_13 ∘ a) x)))) ≤
        V' / V * max 1 (choose_witness w (𝒮.𝔸.val i (X.ι (product_eval (global_map v ackermann_13 ∘ a) x)))) ^ 2 := by
    intro j hj a b
    have term_ydexqx := h_product_eval ackermann_13 h_ackermann_mem j hj a x hx
    have h_recursion_snd : product_eval (global_map v ackermann_13 ∘ a) x ≠ 0 → 𝒮.𝔸.val i (X.ι (global_map v ackermann_13 b (product_eval (global_map v ackermann_13 ∘ a) x))) =
        -(𝒮.𝔸.val i (X.ι (product_eval (global_map v ackermann_13 ∘ a) x))) ^ 2 *
          𝒮.𝔸.val i (X.ι (global_map v ackermann_13 b (1 + (product_eval (global_map v ackermann_13 ∘ a) x)⁻¹))) := by
      intro hy0
      have hK : global_map v ackermann_13 b (product_eval (global_map v ackermann_13 ∘ a) x) = -(product_eval (global_map v ackermann_13 ∘ a) x) ^ 2 *
          global_map v ackermann_13 b (1 + (product_eval (global_map v ackermann_13 ∘ a) x)⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      rw [hK, map_mul, map_neg, map_pow, scaled_product_param ackermann_13 h_ackermann_mem b _ term_ydexqx]
    have h := derivation_valuation_bound_wronskian_derivation_construction X option_eval_helper i w Φ' (global_map v ackermann_13 b) V V' (hV.le.trans h_exp_v_ge_one) (v_le_bound_expr b) _ (h_pair_in_s _ term_ydexqx) e0 h_eventually_neg_one
      (eval_mv_poly_map _ term_ydexqx).1 (eval_mv_poly_map _ term_ydexqx).2 h_recursion_snd
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hV, one_mul]; exact h_exp_v_ge_one
  have j_inv_variant_div : choose_witness w (𝒮.𝔸.val i (X.ι x)) ≤ 1 := by rw [option_eval_helper.1]; exact hx1
  have hch := iterated_derivation_bound_wronskian_derivation_construction (global_map v ackermann_13) (fun z => choose_witness w (𝒮.𝔸.val i (X.ι z))) (fun z => (choose_witness w).nonneg _) he
    j_inv_variant_div reduce_polynomial_identity_to_S m le_rfl a
  rw [deriv_norm_bound, h_param_bound_2, ← option_eval_helper.1]
  change choose_witness w (𝒮.𝔸.val i (X.ι (product_eval (global_map v ackermann_13 ∘ a) x))) * V ^ 2 ^ m ≤ V' ^ 2 ^ m
  have hA := (choose_witness w).nonneg (𝒮.𝔸.val i (X.ι (product_eval (global_map v ackermann_13 ∘ a) x)))
  have h1 : choose_witness w (𝒮.𝔸.val i (X.ι (product_eval (global_map v ackermann_13 ∘ a) x))) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hA he) hch
  calc choose_witness w (𝒮.𝔸.val i (X.ι (product_eval (global_map v ackermann_13 ∘ a) x))) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance.valuation_height_bounds_2
