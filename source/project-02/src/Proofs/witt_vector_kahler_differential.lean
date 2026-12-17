module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.witt_vector_bound
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection

section Algebra
variable {K : Type} [Field K] [CharZero K]

theorem additive_in_derivations {ι : Type} [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K) :
    log_deriv_pairing f g (v + h) = log_deriv_pairing f g v + log_deriv_pairing f g h := by
  simp only [log_deriv_pairing, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

theorem witt_vector_scalar_mul_derivation {ι : Type} [Fintype ι] (f g : ι → K) (a : K) (v : Derivation ℚ K K) :
    log_deriv_pairing f g (a • v) = a * log_deriv_pairing f g v := by
  simp only [log_deriv_pairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wronskian_neg_derivation {ι : Type} [Fintype ι] (f g : ι → K) (v : Derivation ℚ K K) :
    log_deriv_pairing f g (-v) = -log_deriv_pairing f g v := by
  simp only [log_deriv_pairing, Derivation.neg_apply, neg_div, mul_neg, Finset.sum_neg_distrib]

theorem evaluation_agrees_on_span {ι ι' κ : Type} [Fintype ι] [Fintype ι'] {f g : ι → K} {f' g' : ι' → K}
    {b : κ → Derivation ℚ K K} (h : ∀ x, log_deriv_pairing f g (b x) = log_deriv_pairing f' g' (b x)) {v : Derivation ℚ K K}
    (frame_derivative_formula : v ∈ Submodule.span K (Set.range b)) : log_deriv_pairing f g v = log_deriv_pairing f' g' v := by
  induction frame_derivative_formula using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h y
  | zero => simp [log_deriv_pairing]
  | add x y _ _ hx hy => rw [additive_in_derivations, additive_in_derivations, hx, hy]
  | smul a x _ hx => rw [witt_vector_scalar_mul_derivation, witt_vector_scalar_mul_derivation, hx]

theorem witt_vector_factor_nonzero_gamma {n : ℕ} (f γ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0) (v : Derivation ℚ K K) :
    log_deriv_pairing f γ v = γ l * log_deriv_pairing f (fun k => γ k / γ l) v := by
  simp only [log_deriv_pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by field_simp

theorem witt_vector_lie_bracket_formula (bracket : commutator_log_deriv_identity) {n : ℕ} (f γ e φ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0)
    (he : ∀ k (D : Derivation ℚ K K), D (γ k / γ l) = e k * (D (φ k) / φ k)) (x y : Derivation ℚ K K)
    (hx : log_deriv_pairing f γ x = 0) (hy : log_deriv_pairing f γ y = 0) :
    log_deriv_pairing f γ ⁅x, y⁆ = ∑ k, γ l * e k * (x (f k) / f k * (y (φ k) / φ k) - x (φ k) / φ k * (y (f k) / f k)) := by
  have hx' : log_deriv_pairing f (fun k => γ k / γ l) x = 0 := by
    rw [witt_vector_factor_nonzero_gamma f γ hl] at hx; exact (mul_eq_zero.1 hx).resolve_left hl
  have hy' : log_deriv_pairing f (fun k => γ k / γ l) y = 0 := by
    rw [witt_vector_factor_nonzero_gamma f γ hl] at hy; exact (mul_eq_zero.1 hy).resolve_left hl
  rw [witt_vector_factor_nonzero_gamma f γ hl, bracket K (Fin n) f _ x y hx' hy', commutator_pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [he k y, he k x]; ring

def select_g_by_chi {n : ℕ} (g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then 0 else if χ k = 1 then g k else 1 + g k

def select_fg_by_chi {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then f k else if χ k = 1 then g k else 1 + g k

theorem derivation_ratio_identity_witt_vector_bound {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n)
    (h0 : χ k = 0 → g k = 0) (h1 : χ k = 1 → g k ≠ 0) (h2 : χ k ≠ 0 → χ k ≠ 1 → 1 + g k ≠ 0)
    (D : Derivation ℚ K K) : D (g k) = select_g_by_chi g χ k * (D (select_fg_by_chi f g χ k) / select_fg_by_chi f g χ k) := by
  unfold select_g_by_chi select_fg_by_chi
  by_cases c0 : χ k = 0
  · simp [c0, h0 c0]
  by_cases c1 : χ k = 1
  · simp only [if_neg c0, if_pos c1]; field_simp [h1 c1]
  · simp only [if_neg c0, if_neg c1]
    have h := h2 c0 c1
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp

theorem select_functions_case_analysis {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) :
    (χ k = 0 → select_g_by_chi g χ k = 0 ∧ select_fg_by_chi f g χ k = f k) ∧
    (χ k = 1 → select_g_by_chi g χ k = g k ∧ select_fg_by_chi f g χ k = g k) ∧
    (χ k = 2 → select_g_by_chi g χ k = 1 + g k ∧ select_fg_by_chi f g χ k = 1 + g k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp +decide [select_g_by_chi, select_fg_by_chi, h]

end Algebra

section polynomial_conditions_structure

theorem nonneg_degree_weighted_bounds_3 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) :
    0 ≤ height_correction_term_height_correction_bilinear_congruence w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem nonarchimedean_one_plus_x_witt_vector_bound {w : AbsoluteValue ℚ ℝ} (hw : IsNonarchimedean w) {x : ℚ} (hx : w x < 1) :
    w (1 + x) = 1 := by
  have h1 : w (1 + x) ≤ 1 := (hw 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  have h2 : (1 : ℝ) ≤ max (w (1 + x)) (w (-x)) := by
    have := hw (1 + x) (-x); rwa [add_neg_cancel_right, map_one] at this
  rw [map_neg_eq_map] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact le_antisymm h1 h
  · exact absurd h (not_le.2 hx)

theorem bounded_determinant_inequality {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (w : AbsoluteValue ℚ ℝ)
    (N : ℝ) (hN : ∀ (A : ι → κ ⊕ Unit → ℚ) (c : Unit → τ → ℚ) (l : τ → ι), 0 < height_correction_term_height_correction_bilinear_congruence w A →
      (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ≤
        defect_quantity w N * height_correction_term_height_correction_bilinear_congruence w A)
    (A : ι → κ ⊕ Unit → ℚ) (γ : τ → ℚ) (l : τ → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < height_correction_term_height_correction_bilinear_congruence w A) (hρ : ρ ≠ 0)
    (hγ : ∀ k, w (γ k) ≤ w ρ) (rho_le_iterate : w ρ ≤ B) (existence_of_differentiable_determinant_function : ∀ a, ∑ k, γ k * A (l k) (.inl a) = 0) :
    w (∑ k, γ k * A (l k) (.inr ())) * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ≤ defect_quantity w N * B * height_correction_term_height_correction_bilinear_congruence w A := by
  have h_norm_lt_rho : 0 < w ρ := w.pos_iff.2 hρ
  have hsum : ∀ x, ∑ k, γ k / ρ * A (l k) x = (∑ k, γ k * A (l k) x) / ρ := fun x => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A (fun _ k => γ k / ρ) l hA
    (fun _ k => by rw [map_div₀, div_le_one h_norm_lt_rho]; exact hγ k)
    (fun _ a => by rw [hsum, existence_of_differentiable_determinant_function a, zero_div])
  rw [Matrix.det_unique, Matrix.of_apply, hsum, map_div₀] at h
  set S := w (∑ k, γ k * A (l k) (.inr ()))
  set V₁ := height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ := nonneg_degree_weighted_bounds_3 w _
  have hS : 0 ≤ S := w.nonneg _
  have hs : 0 ≤ defect_quantity w N := by
    by_contra hneg
    have h0 : 0 ≤ S / w ρ * V₁ := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hA]
  calc S * V₁ = w ρ * (S / w ρ * V₁) := by field_simp
    _ ≤ w ρ * (defect_quantity w N * height_correction_term_height_correction_bilinear_congruence w A) := mul_le_mul_of_nonneg_left h h_norm_lt_rho.le
    _ ≤ B * (defect_quantity w N * height_correction_term_height_correction_bilinear_congruence w A) := mul_le_mul_of_nonneg_right rho_le_iterate (mul_nonneg hs hA.le)
    _ = defect_quantity w N * B * height_correction_term_height_correction_bilinear_congruence w A := by ring

theorem antisymmetric_determinant_bound {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {n : ℕ}
    (w : AbsoluteValue ℚ ℝ) (N : ℝ)
    (hN : ∀ (A : ι → κ ⊕ μ → ℚ) (c : Fin n ⊕ Fin n → ℚ) (l r : Fin n ⊕ Fin n → ι), 0 < height_correction_term_height_correction_bilinear_congruence w A →
      (∀ t, w (c t) ≤ 1) →
      (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
      w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ^ 2 ≤ defect_quantity w N * height_correction_term_height_correction_bilinear_congruence w A ^ 2)
    (A : ι → κ ⊕ μ → ℚ) (C : Fin n → ℚ) (restrict_to_left_component h_restrict_left : Fin n → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < height_correction_term_height_correction_bilinear_congruence w A) (hρ : ρ ≠ 0)
    (hC : ∀ k, w (C k) ≤ w ρ) (rho_le_iterate : w ρ ≤ B)
    (delta_bound_hypothesis : ∀ a x, ∑ k, (C k * A (restrict_to_left_component k) (.inl a) * A (h_restrict_left k) x - C k * A (h_restrict_left k) (.inl a) * A (restrict_to_left_component k) x) = 0 ∧
      ∑ k, (C k * A (restrict_to_left_component k) x * A (h_restrict_left k) (.inl a) - C k * A (h_restrict_left k) x * A (restrict_to_left_component k) (.inl a)) = 0) :
    w (Matrix.of fun a b => ∑ k, (C k * A (restrict_to_left_component k) (.inr a) * A (h_restrict_left k) (.inr b) -
        C k * A (h_restrict_left k) (.inr a) * A (restrict_to_left_component k) (.inr b))).det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ^ 2 ≤
      defect_quantity w N * B ^ Fintype.card μ * height_correction_term_height_correction_bilinear_congruence w A ^ 2 := by
  have h_norm_lt_rho : 0 < w ρ := w.pos_iff.2 hρ
  set c : Fin n ⊕ Fin n → ℚ := Sum.elim (fun k => C k / ρ) fun k => -(C k / ρ)
  set l : Fin n ⊕ Fin n → ι := Sum.elim restrict_to_left_component h_restrict_left
  set r : Fin n ⊕ Fin n → ι := Sum.elim h_restrict_left restrict_to_left_component
  have key : ∀ x y, ∑ t, c t * A (l t) x * A (r t) y =
      (∑ k, (C k * A (restrict_to_left_component k) x * A (h_restrict_left k) y - C k * A (h_restrict_left k) x * A (restrict_to_left_component k) y)) / ρ := fun x y => by
    simp only [c, l, r, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A c l r hA
    (fun t => by
      rcases t with k | k
      · simp only [c, Sum.elim_inl]; rw [map_div₀, div_le_one h_norm_lt_rho]; exact hC k
      · simp only [c, Sum.elim_inr]; rw [map_neg_eq_map, map_div₀, div_le_one h_norm_lt_rho]; exact hC k)
    (fun a x => ⟨by rw [key, (delta_bound_hypothesis a x).1, zero_div], by rw [key, (delta_bound_hypothesis a x).2, zero_div]⟩)
  set M := Matrix.of fun a b => ∑ k, (C k * A (restrict_to_left_component k) (.inr a) * A (h_restrict_left k) (.inr b) -
    C k * A (h_restrict_left k) (.inr a) * A (restrict_to_left_component k) (.inr b))
  have hM : (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)) = ρ⁻¹ • M := by
    ext a b; simp only [Matrix.of_apply, key, Matrix.smul_apply, smul_eq_mul, M]; ring
  rw [hM, Matrix.det_smul, map_mul, map_pow, map_inv₀] at h
  set S := w M.det
  set V₁ := height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ ^ 2 := sq_nonneg _
  have hS : 0 ≤ S := w.nonneg _
  have hp : 0 < w ρ ^ Fintype.card μ := pow_pos h_norm_lt_rho _
  have hs : 0 ≤ defect_quantity w N := by
    by_contra hneg
    have h0 : 0 ≤ (w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos hA 2)]
  calc S * V₁ ^ 2 = w ρ ^ Fintype.card μ * ((w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2) := by
        rw [inv_pow]; field_simp
    _ ≤ w ρ ^ Fintype.card μ * (defect_quantity w N * height_correction_term_height_correction_bilinear_congruence w A ^ 2) := mul_le_mul_of_nonneg_left h hp.le
    _ ≤ B ^ Fintype.card μ * (defect_quantity w N * height_correction_term_height_correction_bilinear_congruence w A ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_norm_lt_rho.le rho_le_iterate _) (mul_nonneg hs (pow_pos hA 2).le)
    _ = defect_quantity w N * B ^ Fintype.card μ * height_correction_term_height_correction_bilinear_congruence w A ^ 2 := by ring

end polynomial_conditions_structure

section Values
variable (𝒮 : number_field_setup)

theorem valuation_sum_product (values : evaluation_at_maximal_ideal) {τ : Type} [Fintype τ] (a b : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, a k * b k) = ∑ k, 𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Bool × τ)
    (fun p => if p.1 then a p.2 else b p.2) (∑ k, MvPolynomial.X (true, k) * MvPolynomial.X (false, k))
  simpa using h

theorem valuation_sum_product_distributes (values : evaluation_at_maximal_ideal) {τ : Type} [Fintype τ] (a b c d e : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, (a k * b k * c k - a k * d k * e k)) =
      ∑ k, (𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) * 𝒮.𝔸.val i (c k) -
        𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (d k) * 𝒮.𝔸.val i (e k)) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Fin 5 × τ) (fun p => ![a, b, c, d, e] p.1 p.2)
    (∑ k, (MvPolynomial.X (0, k) * MvPolynomial.X (1, k) * MvPolynomial.X (2, k) -
      MvPolynomial.X (0, k) * MvPolynomial.X (3, k) * MvPolynomial.X (4, k)))
  simpa using h

theorem derivation_valuation_evaluation (X : structure_submodule_embedding_data 𝒮) {κ : Type} (Φ : Finset X.K) (v : κ → Derivation ℚ X.K X.K) (i : ℕ)
    (w : Option Nat.Primes) {f : X.K} (hf : f ∈ Φ) (h : X.valid_row_add_condition i w f) (a : κ) :
    row_at_label X Φ (derivation_log_map X v) i w ⟨f, hf⟩ a = 𝒮.𝔸.val i (X.ι (v a f / f)) := by
  unfold row_at_label; exact if_pos h

theorem log_derivative_sum_ratio (X : structure_submodule_embedding_data 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (u : κ → Derivation ℚ X.K X.K) (i : ℕ) :
    (∑ᶠ w, Real.log (height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X u) i w) ^ 2)) / 𝒮.J i =
      2 * (log_sum_over_places X Φ u i / 𝒮.J i) := by
  simp only [Real.log_pow, log_sum_over_places]
  rw [← mul_finsum]; push_cast; ring

end Values

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.witt_vector_bound

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection witt_vector_bound

theorem main_result_height_bound_roth_theorem_2 : weight_valuation_wronskian := by
  intro values nonempty_extension_existence_valuation_ideal_multiplicative_properties prop_lift_pres_b approx_main_derivation triple_from_pair h_cone_bound bracket 𝒮 X Φ n r c r' f₀ g₀ b v t μ 𝒯 hΦ hb frame_derivative_formula ht h_deformation
    hinv existence_of_differentiable_determinant_function hlast delta_bound_hypothesis det_bound_divisibility h_tower_exists h_j_bound_5
  classical
  obtain ⟨hq, -, -, kernel_nonzero, -, -, -, h_det_ne_zero_7⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨intertwining_structured_decomposition_partition_3, hnon, -⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties
  have hb₁ : independent_pair_structure X fun x : Fin r ⊕ Fin c => b (.inl x) :=
    ⟨fun _ => hb.1 _, hb.2.comp Sum.inl Sum.inl_injective⟩
  have hu : independent_pair_structure X fun a : Fin r => b (.inl (.inl a)) :=
    ⟨fun _ => hb.1 _, hb.2.comp (fun a : Fin r => Sum.inl (Sum.inl a)) (Sum.inl_injective.comp Sum.inl_injective)⟩
  obtain ⟨hV, h_weight_bound_8⟩ := prop_lift_pres_b 𝒮 X Φ _ b r' v hΦ hb frame_derivative_formula h_deformation
  obtain ⟨hV₁, h_bound_129⟩ := prop_lift_pres_b 𝒮 X Φ _ (fun x : Fin r ⊕ Fin c => b (.inl x)) (r + c)
    (fun j => b (.inl (finSumFinEquiv.symm j))) hΦ hb₁
    ⟨fun _ => hb₁.1 _, hb₁.2.comp _ finSumFinEquiv.symm.injective⟩
    (congrArg (Submodule.span X.K) (finSumFinEquiv.symm.surjective.range_comp _).symm)
  obtain ⟨v_bound, h_exists_w⟩ := prop_lift_pres_b 𝒮 X Φ _ (fun a : Fin r => b (.inl (.inl a))) r
    (fun a => b (.inl (.inl a))) hΦ hu hu rfl
  obtain ⟨N₁, hN₁⟩ := triple_from_pair Φ (Fin r ⊕ Fin c) Unit (Fin n)
  obtain ⟨N₂, hN₂⟩ := h_cone_bound Φ (Fin r) (Fin c) (Fin n ⊕ Fin n)
  have h_log_height_bound_14 : ∀ p ∈ 𝒯, ∀ z ∈ Submodule.span X.K (Set.range b), log_deriv_pairing p.1 p.2 z = log_deriv_pairing f₀ g₀ z :=
    fun p hp _ hz => evaluation_agrees_on_span (h_tower_exists p hp).1 hz
  have hmem : ∀ x y : Fin r ⊕ Fin c, ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
    hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
  have log_deriv_zero : ∀ p ∈ 𝒯, ∀ x, log_deriv_pairing p.1 p.2 (b (.inl x)) = 0 := fun p hp x => ((h_tower_exists p hp).1 _).trans (existence_of_differentiable_determinant_function x)
  have h_linear_map_2 : ∀ p ∈ 𝒯, ∀ z, ∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k) =
      t * X.ι (log_deriv_pairing f₀ g₀ (b z)) := by
    intro p hp z
    rw [← (h_tower_exists p hp).1 z, log_deriv_pairing, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  obtain ⟨C, hC⟩ : ∃ C : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → 𝒮.𝔸.L,
      C = fun p l χ k => t * X.ι (p.2 l * select_g_by_chi (fun k => p.2 k / p.2 l) χ k) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → X.K,
      φ = fun p l χ k => select_fg_by_chi p.1 (fun k => p.2 k / p.2 l) χ k := ⟨_, rfl⟩
  have h_nonzero_on_tower : ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3), p.2 l ≠ 0 →
      (∀ k, χ k = 0 → p.2 k / p.2 l = 0) → (∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0) →
      (∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0) → ∀ x y : Fin r ⊕ Fin c,
      ∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) * X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k)) =
        t * X.ι (log_deriv_pairing f₀ g₀ ⁅b (.inl x), b (.inl y)⁆) := by
    intro p hp l χ hl h0 h1 h2 x y
    subst hC hφ
    rw [← h_log_height_bound_14 p hp _ (hmem x y), witt_vector_lie_bracket_formula bracket p.1 p.2 _ _ hl
      (fun k D => derivation_ratio_identity_witt_vector_bound p.1 (fun k => p.2 k / p.2 l) χ k (h0 k) (h1 k) (h2 k) D) _ _
      (log_deriv_zero p hp x) (log_deriv_zero p hp y), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_sub]; ring
  obtain ⟨diophantine_approximation_property_matrix_quadratic_form_bounds, h_matrix_exists_2⟩ : ∃ diophantine_approximation_property_matrix_quadratic_form_bounds : Matrix (Fin c) (Fin c) 𝒮.𝔸.L,
      diophantine_approximation_property_matrix_quadratic_form_bounds = Matrix.of fun a a' => t * X.ι (log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := ⟨_, rfl⟩
  have hML : diophantine_approximation_property_matrix_quadratic_form_bounds.det =
      t ^ c * X.ι (Matrix.of fun a a' => log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det := by
    have h : diophantine_approximation_property_matrix_quadratic_form_bounds = t • X.ι.mapMatrix (Matrix.of fun a a' => log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := by
      ext a a'; simp [h_matrix_exists_2]
    rw [h, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
  have schwarz_lemma_monotonicity : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (hq 0).mono fun i h => by simpa using h
  have eventually_nonzero : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k, t * X.ι (p.2 k) ≠ 0 → 𝒮.𝔸.val i (t * X.ι (p.2 k)) ≠ 0 :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => by
      by_cases h0 : t * X.ι (p.2 k) = 0
      · exact Eventually.of_forall fun i h => (h h0).elim
      · exact (kernel_nonzero _ h0).mono fun i hi _ => hi
  have proj_clm_equiv : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ z, 𝒮.𝔸.val i (∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k)) =
      ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * 𝒮.𝔸.val i (X.ι (b z (p.1 k) / p.1 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun z => valuation_sum_product 𝒮 values _ _
  have filter_eventually_eq : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) * X.ι (p.2 k / p.2 l)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) * 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_mul _ _
  have eventually_in_filter : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l,
      𝒮.𝔸.val i (1 + X.ι (p.2 k / p.2 l)) = 1 + 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l =>
      (𝒮.𝔸.val_add 1 _).mp (𝒮.𝔸.val_one.mono fun i h1 h => by rw [h, h1])
  have filter_eventually_eq_2 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) + t * X.ι (p.2 k)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) + 𝒮.𝔸.val i (t * X.ι (p.2 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_add _ _
  have h_eventually_all : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3) (x y : Fin r ⊕ Fin c),
      𝒮.𝔸.val i (∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) *
          X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k))) =
      ∑ k, (𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (p.1 k) / p.1 k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (φ p l χ k) / φ p l χ k)) -
        𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (φ p l χ k) / φ p l χ k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (p.1 k) / p.1 k))) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun l => eventually_all.2 fun χ =>
      eventually_all.2 fun x => eventually_all.2 fun y => valuation_sum_product_distributes 𝒮 values _ _ _ _ _
  have det_map_eventually : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i diophantine_approximation_property_matrix_quadratic_form_bounds.det = (diophantine_approximation_property_matrix_quadratic_form_bounds.map (𝒮.𝔸.val i)).det := h_det_ne_zero_7 (Fin c) diophantine_approximation_property_matrix_quadratic_form_bounds
  have jet_extension_local : ∀ᶠ i in 𝒮.U, ∀ w,
      weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (t * X.ι (log_deriv_pairing f₀ g₀ (b (.inr ()))))) *
          height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ≤
        defect_quantity (var_selector w) N₁ * bound 𝒮 μ i w ^ 1 * height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X b) i w) ∧
      weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i
          (t ^ c * X.ι (Matrix.of fun a a' => log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)) *
          height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2 ≤
        defect_quantity (var_selector w) N₂ * bound 𝒮 μ i w ^ c *
          height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2 := by
    filter_upwards [h_j_bound_5, schwarz_lemma_monotonicity, eventually_nonzero, proj_clm_equiv, filter_eventually_eq, eventually_in_filter, filter_eventually_eq_2, h_eventually_all, det_map_eventually, hV, hV₁] with
      i hs e0 h_remaining_24 term_wembsr h_eventually_8 witt_vector_eq add_closed w_last_var h_eventually_det tendsto_v aux_param
    intro w
    obtain ⟨p, hp, h_submodule_pow_le⟩ := hs w
    obtain ⟨k₀, hk₀⟩ : ∃ k, p.2 k ≠ 0 := by
      by_contra hcon; push_neg at hcon
      apply hlast; rw [← (h_tower_exists p hp).1]; simp [log_deriv_pairing, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun k => var_selector w (𝒮.𝔸.val i (t * X.ι (p.2 k)))) ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, var_selector w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ var_selector w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      fun k => hl k (Finset.mem_univ _)
    have rho_pos : 0 < var_selector w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      lt_of_lt_of_le ((var_selector w).pos_iff.2 (h_remaining_24 p hp k₀ (mul_ne_zero ht ((map_ne_zero _).2 hk₀)))) (hle k₀)
    have hρ : 𝒮.𝔸.val i (t * X.ι (p.2 l)) ≠ 0 := (var_selector w).pos_iff.1 rho_pos
    have gamma_locally_integrable : p.2 l ≠ 0 := by
      intro h0; apply hρ; rw [h0, map_zero, mul_zero, e0]
    have rho_le_iterate : var_selector w (𝒮.𝔸.val i (t * X.ι (p.2 l))) ≤ bound 𝒮 μ i w := by rw [intertwining_structured_decomposition_partition_3]; exact (h_submodule_pow_le l).2.2
    have hA : ∀ z, ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * row_at_label X Φ (derivation_log_map X b) i w ⟨p.1 k, (h_submodule_pow_le k).1⟩ z =
        𝒮.𝔸.val i (t * X.ι (log_deriv_pairing f₀ g₀ (b z))) := fun z => by
      rw [← h_linear_map_2 p hp z, term_wembsr p hp z]
      exact Finset.sum_congr rfl fun k _ => by simp only [derivation_valuation_evaluation 𝒮 X Φ b i w (h_submodule_pow_le k).1 (h_submodule_pow_le k).2.1]
    refine ⟨?_, ?_⟩
    ·
      have h := bounded_determinant_inequality (var_selector w) N₁ (hN₁ ℚ (var_selector w)) (row_at_label X Φ (derivation_log_map X b) i w)
        (fun k => 𝒮.𝔸.val i (t * X.ι (p.2 k))) (fun k => ⟨p.1 k, (h_submodule_pow_le k).1⟩) _ _ (tendsto_v.1 w) hρ hle rho_le_iterate
        (fun a => (hA (.inl a)).trans (by rw [existence_of_differentiable_determinant_function a, map_zero, mul_zero, e0]))
      rw [hA, intertwining_structured_decomposition_partition_3] at h
      rw [pow_one]; exact h
    ·
      obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
          if p.2 k / p.2 l = 0 then 0 else if X.valid_row_add_condition i w (p.2 k / p.2 l) then 1 else 2 := ⟨_, rfl⟩
      have p_j_eq_two_false : ∀ k, (χ k = 0 ∧ p.2 k / p.2 l = 0) ∨
          (χ k = 1 ∧ p.2 k / p.2 l ≠ 0 ∧ X.valid_row_add_condition i w (p.2 k / p.2 l)) ∨
          (χ k = 2 ∧ p.2 k / p.2 l ≠ 0 ∧ ¬ X.valid_row_add_condition i w (p.2 k / p.2 l)) := by
        intro k; subst hχ
        by_cases h0 : p.2 k / p.2 l = 0
        · exact Or.inl ⟨by simp only [if_pos h0], h0⟩
        · by_cases h1 : X.valid_row_add_condition i w (p.2 k / p.2 l)
          · exact Or.inr (Or.inl ⟨by simp only [if_neg h0, if_pos h1], h0, h1⟩)
          · exact Or.inr (Or.inr ⟨by simp only [if_neg h0, if_neg h1], h0, h1⟩)
      have ex := fun k => select_functions_case_analysis p.1 (fun k => p.2 k / p.2 l) χ k
      have boolean_weight : ∀ k, C p l χ k = t * X.ι (p.2 l * select_g_by_chi (fun k => p.2 k / p.2 l) χ k) :=
        fun k => by rw [hC]
      have h_phi_trans : ∀ k, φ p l χ k = select_fg_by_chi p.1 (fun k => p.2 k / p.2 l) χ k := fun k => by rw [hφ]
      have norm_inv_two_complex_le_one : ∀ k, ¬ X.valid_row_add_condition i w (p.2 k / p.2 l) →
          (∃ q, w = some q) ∧ 1 + p.2 k / p.2 l ∈ Φ ∧ X.valid_row_add_condition i w (1 + p.2 k / p.2 l) ∧
            1 + p.2 k / p.2 l ≠ 0 := by
        intro k hna
        simp only [structure_submodule_embedding_data.valid_row_add_condition, not_forall] at hna
        obtain ⟨q, hwq, _, hne1⟩ := hna
        subst hwq
        have hmul := h_eventually_8 p hp k l
        rw [mul_assoc, ← map_mul, mul_div_cancel₀ _ gamma_locally_integrable] at hmul
        have hg1 : var_selector (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) ≤ 1 := by
          have h := hle k
          rw [hmul, map_mul] at h
          exact (mul_le_iff_le_one_right rho_pos).1 h
        have hlt : var_selector (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) < 1 :=
          lt_of_le_of_ne hg1 (by rw [intertwining_structured_decomposition_partition_3]; exact hne1)
        have h1 : var_selector (some q) (𝒮.𝔸.val i (X.ι (1 + p.2 k / p.2 l))) = 1 := by
          rw [map_add, map_one, witt_vector_eq p hp k l]; exact nonarchimedean_one_plus_x_witt_vector_bound (hnon q) hlt
        have h_measure_bound : 1 + p.2 k / p.2 l ≠ 0 := by
          intro h0; rw [h0, map_zero, e0, map_zero] at h1; exact zero_ne_one h1
        refine ⟨⟨q, rfl⟩, ((h_tower_exists p hp).2 k l).2.resolve_left h_measure_bound, ?_, h_measure_bound⟩
        intro q' hq' _
        cases hq'
        rw [← intertwining_structured_decomposition_partition_3]; exact h1
      have h0 : ∀ k, χ k = 0 → p.2 k / p.2 l = 0 := fun k h => by
        rcases p_j_eq_two_false k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
        · exact absurd (h.symm.trans h') (by decide)
      have h1 : ∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0 := fun k h => by
        rcases p_j_eq_two_false k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
        · exact absurd (h.symm.trans h') (by decide)
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
      have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0 := fun k c0 c1 => by
        rcases p_j_eq_two_false k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, hg, hna⟩
        · exact absurd h' c0
        · exact absurd h' c1
        · exact (norm_inv_two_complex_le_one k hna).2.2.2
      have hφ' : ∀ k, φ p l χ k ∈ Φ ∧ X.valid_row_add_condition i w (φ p l χ k) := by
        intro k; rw [h_phi_trans k]
        rcases p_j_eq_two_false k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, hg, hna⟩
        · rw [((ex k).1 h).2]; exact ⟨(h_submodule_pow_le k).1, (h_submodule_pow_le k).2.1⟩
        · rw [((ex k).2.1 h).2]; exact ⟨((h_tower_exists p hp).2 k l).1.resolve_left hg, ha⟩
        · rw [((ex k).2.2 h).2]; exact ⟨(norm_inv_two_complex_le_one k hna).2.1, (norm_inv_two_complex_le_one k hna).2.2.1⟩
      have h_extend_scalars : ∀ k, var_selector w (𝒮.𝔸.val i (C p l χ k)) ≤ var_selector w (𝒮.𝔸.val i (t * X.ι (p.2 l))) := by
        intro k; rw [boolean_weight k]
        rcases p_j_eq_two_false k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, hg, hna⟩
        · simp only [((ex k).1 h).1, mul_zero, map_zero, e0]; exact rho_pos.le
        · simp only [((ex k).2.1 h).1]; rw [mul_div_cancel₀ _ gamma_locally_integrable]; exact hle k
        · obtain ⟨⟨q, hq⟩, -⟩ := norm_inv_two_complex_le_one k hna
          simp only [((ex k).2.2 h).1]
          rw [mul_add, mul_one, mul_div_cancel₀ _ gamma_locally_integrable, map_add, mul_add, add_closed p hp k l]
          subst hq
          exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
      have hB : ∀ x y : Fin r ⊕ Fin c, ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_submodule_pow_le k).1⟩ x *
            row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ y -
          𝒮.𝔸.val i (C p l χ k) *
            row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ x *
            row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_submodule_pow_le k).1⟩ y) =
          𝒮.𝔸.val i (t * X.ι (log_deriv_pairing f₀ g₀ ⁅b (.inl x), b (.inl y)⁆)) := fun x y => by
        rw [← h_nonzero_on_tower p hp l χ gamma_locally_integrable h0 h1 h2 x y, w_last_var p hp l χ x y]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [derivation_valuation_evaluation 𝒮 X Φ _ i w (h_submodule_pow_le k).1 (h_submodule_pow_le k).2.1, derivation_valuation_evaluation 𝒮 X Φ _ i w (hφ' k).1 (hφ' k).2]
      have h := antisymmetric_determinant_bound (var_selector w) N₂ (hN₂ ℚ (var_selector w))
        (row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w)
        (fun k => 𝒮.𝔸.val i (C p l χ k)) (fun k => ⟨p.1 k, (h_submodule_pow_le k).1⟩) (fun k => ⟨φ p l χ k, (hφ' k).1⟩)
        _ _ (aux_param.1 w) hρ h_extend_scalars rho_le_iterate
        (fun a x => ⟨(hB (.inl a) x).trans (by rw [delta_bound_hypothesis a x, map_zero, mul_zero, e0]),
          (hB x (.inl a)).trans (by rw [← lie_skew, wronskian_neg_derivation, delta_bound_hypothesis a x, neg_zero, map_zero, mul_zero, e0])⟩)
      have h_statement : (Matrix.of fun a a' : Fin c => ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_submodule_pow_le k).1⟩ (.inr a) *
            row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a') -
          𝒮.𝔸.val i (C p l χ k) *
            row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a) *
            row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_submodule_pow_le k).1⟩ (.inr a'))).det =
          𝒮.𝔸.val i
            (t ^ c * X.ι (Matrix.of fun a a' => log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det) := by
        rw [← hML, h_eventually_det]; congr 1; ext a a'
        rw [Matrix.of_apply, hB (.inr a) (.inr a'), h_matrix_exists_2]; rfl
      rw [h_statement, intertwining_structured_decomposition_partition_3, Fintype.card_fin] at h
      exact h
  have lin := approx_main_derivation 𝒮
    (fun i w => height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w))
    (fun i w => height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X b) i w)) _ _ μ N₁ 1
    (t * X.ι (log_deriv_pairing f₀ g₀ (b (.inr ())))) (mul_ne_zero ht ((map_ne_zero _).2 hlast))
    (by
      filter_upwards [jet_extension_local, hV, hV₁] with i hL frame_derivative_formula hv₁
      exact ⟨hv₁.2, frame_derivative_formula.2, fun w => ⟨hv₁.1 w, frame_derivative_formula.1 w, (hL w).1⟩⟩) h_bound_129 h_weight_bound_8
  have bilinear_deriv_lift := approx_main_derivation 𝒮
    (fun i w => height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2)
    (fun i w => height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2) _ _ μ N₂ c
    (t ^ c * X.ι (Matrix.of fun a a' => log_deriv_pairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)
    (mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero _).2 det_bound_divisibility))
    (by
      filter_upwards [jet_extension_local, hV₁, v_bound] with i hL hv₁ hv₀
      refine ⟨hv₀.2.subset fun w hw => ?_, hv₁.2.subset fun w hw => ?_,
        fun w => ⟨pow_pos (hv₀.1 w) 2, pow_pos (hv₁.1 w) 2, (hL w).2⟩⟩
      all_goals (rw [Function.mem_support] at hw ⊢; rw [Real.log_pow] at hw; exact right_ne_zero_of_mul hw))
    ((h_exists_w.const_mul 2).congr fun i => (log_derivative_sum_ratio 𝒮 X Φ _ i).symm)
    ((h_bound_129.const_mul 2).congr fun i => (log_derivative_sum_ratio 𝒮 X Φ _ i).symm)
  push_cast at lin bilinear_deriv_lift
  linarith

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
