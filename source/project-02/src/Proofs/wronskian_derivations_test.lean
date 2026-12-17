module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_dimension_and_covering_bounds

def scaled_submatrix {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : Fin r → X.K) : X.K :=
  (Matrix.of fun a k => v a (f k) / f k).det

def test_functions {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

def three_element_inverse_map {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {K ι : Type} [Field K] [CharZero K] (t : Finset ι) (d : ι → Derivation ℚ K K) (x : K) :
    (∑ c ∈ t, d c) x = ∑ c ∈ t, d c x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem exists_nonsingular_sigma (expansion : derivation_span_by_transcendence_basis) {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (frame_derivative_formula : X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v) :
    ∃ σ : Fin r → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix (Fin r) (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have height_bound_bilinear : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h_gj_eq_zero : ∀ j, ∑ a, g a * v a (X.T j) = 0 := fun j => by
      have := congrFun hg j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, g a • v a) = 0 := by
      have h0 : ∀ x ∈ X.κ, (∑ a, g a • v a) x = 0 := fun x hx => by
        rw [sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, frame_derivative_formula.1 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [h_gj_eq_zero j, zero_smul]
    exact Fintype.linearIndependent_iff.1 frame_derivative_formula.2 g hE
  have hr : V.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card height_bound_bilinear, Fintype.card_fin]
  obtain ⟨ι', p, hp, h_deformation, hli⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = r := by
    rw [← finrank_span_eq_card hli, h_deformation, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : Fin r ≃ ι' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (hli.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

theorem exists_admissible_extension {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ]
    {u : κ → Derivation ℚ X.K X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hu : LinearIndependent X.K u)
    (frame_derivative_formula : LinearIndependent X.K v)
    (h_deformation : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    ∃ (e : κ ≃ Fin r) (G : Matrix κ κ X.K), G.det ≠ 0 ∧
      ∀ f : κ → X.K, (Matrix.of fun b a => u a (f b) / f b).det = G.det * scaled_submatrix X v fun k => f (e.symm k) := by
  have hcard : Fintype.card κ = r := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) h_deformation
    simp only [finrank_span_eq_card hu, finrank_span_eq_card frame_derivative_formula, Fintype.card_fin] at h
    exact h
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq hcard
  have hmem : ∀ a, ∃ c : Fin r → X.K, ∑ k, c k • v k = u a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (h_deformation ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose g hg using hmem
  let G : Matrix κ κ X.K := Matrix.of fun a b => g a (e b)
  refine ⟨e, G, ?_, ?_⟩
  · intro h0
    obtain ⟨x, hx, h_g_def_2⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hx
    refine funext (Fintype.linearIndependent_iff.1 hu x ?_)
    have hcol : ∀ k, ∑ a, x a * g a k = 0 := fun k => by
      have := congrFun h_g_def_2 (e.symm k)
      simpa [Matrix.vecMul, dotProduct, G] using this
    calc ∑ a, x a • u a = ∑ a, x a • ∑ k, g a k • v k := by simp_rw [hg]
      _ = ∑ k, (∑ a, x a * g a k) • v k := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_smul]
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hcol k, zero_smul]
  · intro f
    have hM : (Matrix.of fun b a => u a (f b) / f b) =
        ((Matrix.of fun a k => v a (f (e.symm k)) / f (e.symm k)).submatrix e e).transpose * G.transpose := by
      ext b a
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, G]
      rw [← hg a, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Finset.sum_div]
      refine (Fintype.sum_equiv e _ _ fun c => ?_).symm
      rw [Derivation.smul_apply, smul_eq_mul]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose, Matrix.det_submatrix_equiv_self, mul_comm]
    rfl

theorem test_functions_in_set {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) {Φ : Finset X.K} (hΦ : X.fiber_data_structure Φ) (m : Fin 3) (j : Fin X.s) :
    test_functions X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2 j).1
  | 1 => exact (hΦ.2 j).2.1
  | 2 => exact (hΦ.2 j).2.2

theorem three_element_inverse_map_nonzero {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) {Φ : Finset X.K} (hΦ : X.fiber_data_structure Φ) (m : Fin 3)
    (j : Fin X.s) : three_element_inverse_map X m j ≠ 0 := by
  have h0 := hΦ.1 _ (hΦ.2 j).1
  have h1 := hΦ.1 _ (hΦ.2 j).2.1
  have h2 := hΦ.1 _ (hΦ.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

theorem derivation_ratio_formula {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (test_functions X m j) / test_functions X m j = three_element_inverse_map X m j * d (X.T j) := by
  match m with
  | 0 => simp [test_functions, three_element_inverse_map, div_eq_inv_mul]
  | 1 => simp [test_functions, three_element_inverse_map, div_eq_inv_mul]
  | 2 =>
    simp only [test_functions, three_element_inverse_map, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

theorem wronskian_test_functions_nonzero {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) {Φ : Finset X.K} (hΦ : X.fiber_data_structure Φ) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} {σ : Fin r → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : Fin r → Fin 3) :
    scaled_submatrix X v (fun k => test_functions X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (test_functions X (ch k) (σ k)) / test_functions X (ch k) (σ k)) =
      Matrix.of fun a k => three_element_inverse_map X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact derivation_ratio_formula X (v a) _ _
  rw [scaled_submatrix, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => three_element_inverse_map_nonzero X hΦ _ _) hσ

theorem padic_norm_trichotomy (q : Nat.Primes) (t : ℚ) :
    padicNorm (q : ℕ) t = 1 ∨ padicNorm (q : ℕ) (1 + t) = 1 ∨ padicNorm (q : ℕ) (1 + t⁻¹) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rcases lt_trichotomy (padicNorm (q : ℕ) t) 1 with h | h | h
  · right; left
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h.ne'), padicNorm.one, max_eq_left h.le]
  · left; exact h
  · right; right
    have h' : padicNorm (q : ℕ) t⁻¹ < 1 := by
      rw [← one_div, padicNorm.div, padicNorm.one]
      exact (div_lt_one (by linarith)).2 h
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h'.ne'), padicNorm.one, max_eq_left h'.le]

theorem exists_for_three_element {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) (i : ℕ) (w : Option Nat.Primes)
    (h : ∀ j, 𝒮.𝔸.val i (1 + X.ι (X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)) ∧
      𝒮.𝔸.val i (1 + (X.ι (X.T j))⁻¹) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹) (j : Fin X.s) :
    ∃ m : Fin 3, X.valid_row_add_condition i w (test_functions X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases padic_norm_trichotomy q (𝒮.𝔸.val i (X.ι (X.T j))) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [weighted_norm_adelic_transcendence_setup, test_functions, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [weighted_norm_adelic_transcendence_setup, test_functions, (h j).1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [weighted_norm_adelic_transcendence_setup, test_functions, (h j).2, h']

theorem finiteness_of_constrained_tuples {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (r i : ℕ) (w : Option Nat.Primes) :
    Finite {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)} :=
  Finite.of_injective (fun f k => (⟨f.1 k, (f.2 k).1⟩ : Φ)) fun _ _ h =>
    Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))

theorem wronskian_determinant_formula_wronskian_derivations {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : Fin r → X.K) :
    (Matrix.of fun a k => X.log_derivatives v (f k) a).det = X.ι (scaled_submatrix X v f) := by
  rw [scaled_submatrix, RingHom.map_det]
  rfl

theorem abs_val_pos_of_ne_zero (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < weighted_norm_adelic_transcendence_setup w x := by
  rw [← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1]
  exact (var_selector w).pos hx

theorem valuation_product_formula_wronskian_derivations (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) {𝒮 : number_field_setup} (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : κ ≃ Fin r)
    (g : 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes)
    (det_bound_divisibility : ∀ f : κ → Φ, (Matrix.of fun b a => 𝒮.𝔸.val i (X.ι (u a (f b) / f b))).det =
      𝒮.𝔸.val i g * 𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f (e.symm k))))
    (hpos : ∃ f : Fin r → Φ, 𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k)) ≠ 0 ∧ ∀ k, X.valid_row_add_condition i w (f k)) :
    height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X u) i w) = weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i g) * X.max_det_norm Φ (X.log_derivatives v) i w ∧
      0 < X.max_det_norm Φ (X.log_derivatives v) i w ∧ ∃ f : Fin r → Φ, 𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k)) ≠ 0 ∧
        X.max_det_norm Φ (X.log_derivatives v) i w = weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k))) := by
  classical
  have hL : X.max_det_norm Φ (X.log_derivatives v) i w = ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)},
      var_selector w (𝒮.𝔸.val i (X.ι (scaled_submatrix X v f.1))) := by
    simp only [structure_submodule_embedding_data.max_det_norm, wronskian_determinant_formula_wronskian_derivations, ← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1]
  have := finiteness_of_constrained_tuples X Φ r i w
  have hnn : ∀ x, 0 ≤ var_selector w x := fun x => AbsoluteValue.nonneg _ _
  obtain ⟨f₀, hf₀, pos_bound⟩ := hpos
  let s₀ : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)} :=
    ⟨fun k => f₀ k, fun k => ⟨(f₀ k).2, pos_bound k⟩⟩
  have : Nonempty {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)} := ⟨s₀⟩
  have hbdd := (Set.finite_range fun f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)} =>
      var_selector w (𝒮.𝔸.val i (X.ι (scaled_submatrix X v f.1)))).bddAbove
  have h_pow_pos_4 : 0 < X.max_det_norm Φ (X.log_derivatives v) i w := by
    rw [hL]
    exact lt_of_lt_of_le ((var_selector w).pos hf₀) (le_ciSup hbdd s₀)
  refine ⟨?_, h_pow_pos_4, ?_⟩
  · rw [← nonempty_extension_existence_valuation_ideal_multiplicative_properties.1 w, hL, Real.mul_iSup_of_nonneg (hnn _)]
    unfold height_correction_term_height_correction_bilinear_congruence
    have height_bound_bilinear : ∀ f : κ → Φ, (∀ b, X.valid_row_add_condition i w (f b)) →
        (Matrix.of fun b a => row_at_label X Φ (derivation_log_map X u) i w (f b) a) =
          Matrix.of fun b a => 𝒮.𝔸.val i (X.ι (u a (f b) / f b)) := fun f hf => by
      ext b a
      simp [row_at_label, derivation_log_map, hf b]
    apply le_antisymm
    · refine Real.iSup_le (fun f => ?_) (Real.iSup_nonneg fun _ => mul_nonneg (hnn _) (hnn _))
      by_cases hf : ∀ b, X.valid_row_add_condition i w (f b)
      · rw [height_bound_bilinear f hf, det_bound_divisibility f, map_mul]
        exact le_ciSup_of_le (Set.finite_range _).bddAbove
          ⟨fun k => f (e.symm k), fun k => ⟨(f (e.symm k)).2, hf _⟩⟩ le_rfl
      · obtain ⟨b, hb⟩ := not_forall.1 hf
        rw [Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [row_at_label, hb], map_zero]
        exact Real.iSup_nonneg fun _ => mul_nonneg (hnn _) (hnn _)
    · refine Real.iSup_le (fun f => ?_) (Real.iSup_nonneg fun _ => hnn _)
      let f' : κ → Φ := fun b => ⟨f.1 (e b), (f.2 (e b)).1⟩
      have hf' : (fun k => ((f' (e.symm k) : Φ) : X.K)) = f.1 := funext fun k => by simp [f']
      refine le_ciSup_of_le (Set.finite_range _).bddAbove f' ?_
      rw [height_bound_bilinear f' fun b => (f.2 (e b)).2, det_bound_divisibility f', map_mul, hf']
  · obtain ⟨f, hf⟩ := exists_eq_ciSup_of_finite (f := fun f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧
      X.valid_row_add_condition i w (f k)} => var_selector w (𝒮.𝔸.val i (X.ι (scaled_submatrix X v f.1))))
    refine ⟨fun k => ⟨f.1 k, (f.2 k).1⟩, fun h0 => ?_, ?_⟩
    · have h1 : X.max_det_norm Φ (X.log_derivatives v) i w = 0 := by
        rw [hL, ← hf]
        exact (congrArg (var_selector w) h0).trans (map_zero _)
      exact h_pow_pos_4.ne' h1
    · rw [hL, ← hf, nonempty_extension_existence_valuation_ideal_multiplicative_properties.1]

theorem log_sum_bound_via_decomposition {W F : Type} (N : Finset F) (V c L : W → ℝ) (h : F → W → ℝ) (H : F → ℝ)
    (hV : ∀ w, V w = c w * L w) (hc : ∀ w, 0 < c w) (hL : ∀ w, 0 < L w) (h_l_bound_2 : ∀ w, ∃ f ∈ N, L w = h f w)
    (h_card_bound_58 : (Function.support fun w => Real.log (c w)).Finite) (c_witness_2 : ∑ᶠ w, Real.log (c w) = 0)
    (log_support_finite_2 : ∀ f ∈ N, (Function.support fun w => Real.log (h f w)).Finite)
    (h_extra_81 : ∀ f ∈ N, ∑ᶠ w, |Real.log (h f w)| ≤ H f) :
    (Function.support fun w => Real.log (V w)).Finite ∧ ∑ᶠ w, Real.log (V w) = ∑ᶠ w, Real.log (L w) ∧
      |∑ᶠ w, Real.log (L w)| ≤ ∑ f ∈ N, H f := by
  classical
  have h_weight_bound_14 : (⋃ f ∈ N, Function.support fun w => Real.log (h f w)).Finite :=
    Set.Finite.biUnion N.finite_toSet fun f hf => log_support_finite_2 f hf
  set S : Finset W := h_card_bound_58.toFinset ∪ h_weight_bound_14.toFinset with hS
  have h_aeval_in_set : ∀ f ∈ N, ∀ w, Real.log (h f w) ≠ 0 → w ∈ S := fun f hf w hw => by
    rw [hS, Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact Or.inr (Set.mem_biUnion hf hw)
  have h_finrank_le_s : (Function.support fun w => Real.log (L w)) ⊆ S := by
    intro w hw
    obtain ⟨f, hf, hfw⟩ := h_l_bound_2 w
    rw [Function.mem_support, hfw] at hw
    exact h_aeval_in_set f hf w hw
  have imag_lower_bound : (Function.support fun w => Real.log (c w)) ⊆ S := by
    intro w hw
    rw [Finset.mem_coe, hS, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl hw
  have log_measure_bound : ∀ w, Real.log (V w) = Real.log (c w) + Real.log (L w) := fun w => by
    rw [hV, Real.log_mul (hc w).ne' (hL w).ne']
  have h_moment_condition : (Function.support fun w => Real.log (V w)) ⊆ S := by
    intro w hw
    by_contra hn
    have h1 : Real.log (c w) = 0 := by
      by_contra h'
      exact hn (imag_lower_bound (Function.mem_support.2 h'))
    have h2 : Real.log (L w) = 0 := by
      by_contra h'
      exact hn (h_finrank_le_s (Function.mem_support.2 h'))
    exact (Function.mem_support.1 hw) (by rw [log_measure_bound, h1, h2, add_zero])
  refine ⟨S.finite_toSet.subset h_moment_condition, ?_, ?_⟩
  · rw [finsum_eq_sum_of_support_subset _ h_moment_condition, finsum_eq_sum_of_support_subset _ h_finrank_le_s]
    simp only [log_measure_bound, Finset.sum_add_distrib]
    rw [← finsum_eq_sum_of_support_subset _ imag_lower_bound, c_witness_2, zero_add]
  · rw [finsum_eq_sum_of_support_subset _ h_finrank_le_s]
    calc |∑ w ∈ S, Real.log (L w)| ≤ ∑ w ∈ S, |Real.log (L w)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ S, ∑ f ∈ N, |Real.log (h f w)| := Finset.sum_le_sum fun w _ => by
          obtain ⟨f, hf, hfw⟩ := h_l_bound_2 w
          rw [hfw]
          exact Finset.single_le_sum (f := fun f => |Real.log (h f w)|) (fun _ _ => abs_nonneg _) hf
      _ = ∑ f ∈ N, ∑ w ∈ S, |Real.log (h f w)| := Finset.sum_comm
      _ ≤ ∑ f ∈ N, H f := Finset.sum_le_sum fun f hf => by
          rw [← finsum_eq_sum_of_support_subset (fun w => |Real.log (h f w)|) fun w hw =>
            h_aeval_in_set f hf w (abs_ne_zero.1 (Function.mem_support.1 hw))]
          exact h_extra_81 f hf

theorem bounded_seq_ultrafilter_converges {U : Ultrafilter ℕ} {φ : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ i in U, |φ i| ≤ B) :
    ∃ x, Tendsto φ U (nhds x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds (Ultrafilter.map φ U) (by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    filter_upwards [h] with i hi
    exact abs_le.1 hi)
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.valuation_dimension_and_covering_bounds

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open valuation_dimension_and_covering_bounds

theorem main_implication_chain_1_holds_derivation_approximation_main : main_implication_chain_1_derivation_approximation_main := by
  intro values nonempty_extension_existence_valuation_ideal_multiplicative_properties expansion 𝒮 X Φ κ _ _ u r v hΦ hu frame_derivative_formula h_deformation
  classical
  obtain ⟨e, G, hG, surj_witness⟩ := exists_admissible_extension X hu.2 frame_derivative_formula.2 h_deformation
  obtain ⟨σ, hσ⟩ := exists_nonsingular_sigma expansion X frame_derivative_formula
  obtain ⟨-, -, hinv, kernel_nonzero, -, -, -, h_det_ne_zero_7⟩ := values _ _ _ 𝒮.𝔸
  have weighted_finsupp_sum_def : ∀ᶠ i in 𝒮.U, ∀ f : κ → Φ, (Matrix.of fun b a => 𝒮.𝔸.val i (X.ι (u a (f b) / f b))).det =
      𝒮.𝔸.val i (X.ι G.det) * 𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f (e.symm k))) := by
    refine Filter.eventually_all.2 fun f => ?_
    have h3 := surj_witness fun b => (f b : X.K)
    beta_reduce at h3
    filter_upwards [h_det_ne_zero_7 κ (X.ι.mapMatrix (Matrix.of fun b a => u a (f b) / f b)),
      𝒮.𝔸.val_mul (X.ι G.det) (X.ι (scaled_submatrix X v fun k => f (e.symm k)))] with i h1 h2
    rw [← h2, ← map_mul, ← h3, RingHom.map_det, h1]
    rfl
  have E2 : ∀ᶠ i in 𝒮.U, ∀ f : Fin r → Φ, scaled_submatrix X v (fun k => (f k : X.K)) ≠ 0 →
      𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k)) ≠ 0 := by
    refine Filter.eventually_all.2 fun f => ?_
    by_cases h : scaled_submatrix X v (fun k => (f k : X.K)) = 0
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [kernel_nonzero _ ((map_ne_zero X.ι).2 h)] with i hi _ using hi
  have lie_adjugation_intertwining : ∀ᶠ i in 𝒮.U, ∀ j, 𝒮.𝔸.val i (1 + X.ι (X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)) ∧
      𝒮.𝔸.val i (1 + (X.ι (X.T j))⁻¹) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹ := by
    refine Filter.eventually_all.2 fun j => ?_
    filter_upwards [𝒮.𝔸.val_one, 𝒮.𝔸.val_add 1 (X.ι (X.T j)), 𝒮.𝔸.val_add 1 (X.ι (X.T j))⁻¹,
      hinv (X.ι (X.T j))] with i h1 h2 h3 h4
    exact ⟨by rw [h2, h1], by rw [h3, h1, h4]⟩
  choose C hC using fun f : Fin r → Φ => 𝒮.𝔸.bounded (X.ι (scaled_submatrix X v fun k => f k))
  have weight_decomposition_proximity : ∀ᶠ i in 𝒮.U, ∀ f : Fin r → Φ,
      ht (𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k))) ≤ C f * 𝒮.J i := Filter.eventually_all.2 hC
  have key : ∀ᶠ i in 𝒮.U, ((∀ w, 0 < height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X u) i w)) ∧
      (Function.support fun w => Real.log (height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X u) i w))).Finite) ∧
      log_sum_over_places X Φ u i = ∑ᶠ w, Real.log (X.max_det_norm Φ (X.log_derivatives v) i w) ∧
      |∑ᶠ w, Real.log (X.max_det_norm Φ (X.log_derivatives v) i w)| ≤ (∑ f, 2 * |C f|) * 𝒮.J i := by
    filter_upwards [weighted_finsupp_sum_def, E2, lie_adjugation_intertwining, weight_decomposition_proximity, kernel_nonzero _ ((map_ne_zero X.ι).2 hG), 𝒮.tendsto.eventually_ge_atTop 1]
      with i h1 h2 h3 h4 h_min_spec left_kernel_of_one_minus_eps
    have hpos : ∀ w, ∃ f : Fin r → Φ, 𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k)) ≠ 0 ∧
        ∀ k, X.valid_row_add_condition i w (f k) := fun w => by
      choose m hm using exists_for_three_element X i w h3
      exact ⟨fun k => ⟨test_functions X (m (σ k)) (σ k), test_functions_in_set X hΦ _ _⟩,
        h2 _ (wronskian_test_functions_nonzero X hΦ hσ fun k => m (σ k)), fun k => hm _⟩
    have hloc := fun w => valuation_product_formula_wronskian_derivations nonempty_extension_existence_valuation_ideal_multiplicative_properties X Φ u v e (X.ι G.det) i w h1 (hpos w)
    let N : Finset (Fin r → Φ) :=
      Finset.univ.filter fun f => 𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k)) ≠ 0
    obtain ⟨hfin, hsum, hbound⟩ := log_sum_bound_via_decomposition N
      (fun w => height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X u) i w)) (fun w => weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι G.det)))
      (fun w => X.max_det_norm Φ (X.log_derivatives v) i w) (fun f w => weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k))))
      (fun f => 2 * ht (𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k))))
      (fun w => (hloc w).1) (fun w => abs_val_pos_of_ne_zero nonempty_extension_existence_valuation_ideal_multiplicative_properties w h_min_spec) (fun w => (hloc w).2.1)
      (fun w => by
        obtain ⟨f, hf, hfw⟩ := (hloc w).2.2
        exact ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩, hfw⟩)
      (nonempty_extension_existence_valuation_ideal_multiplicative_properties.2.2 _ h_min_spec).1 (nonempty_extension_existence_valuation_ideal_multiplicative_properties.2.2 _ h_min_spec).2.1
      (fun f hf => (nonempty_extension_existence_valuation_ideal_multiplicative_properties.2.2 _ (Finset.mem_filter.1 hf).2).1)
      (fun f hf => (nonempty_extension_existence_valuation_ideal_multiplicative_properties.2.2 _ (Finset.mem_filter.1 hf).2).2.2)
    refine ⟨⟨fun w => ?_, hfin⟩, hsum, hbound.trans ?_⟩
    · rw [(hloc w).1]
      exact mul_pos (abs_val_pos_of_ne_zero nonempty_extension_existence_valuation_ideal_multiplicative_properties w h_min_spec) (hloc w).2.1
    · calc ∑ f ∈ N, 2 * ht (𝒮.𝔸.val i (X.ι (scaled_submatrix X v fun k => f k)))
          ≤ ∑ f ∈ N, 2 * |C f| * 𝒮.J i := Finset.sum_le_sum fun f _ => by
            have := mul_le_mul_of_nonneg_right (le_abs_self (C f)) (by linarith : (0 : ℝ) ≤ 𝒮.J i)
            linarith [h4 f]
        _ ≤ ∑ f, 2 * |C f| * 𝒮.J i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun f _ _ => mul_nonneg (by positivity) (by linarith)
        _ = (∑ f, 2 * |C f|) * 𝒮.J i := by rw [Finset.sum_mul]
  have hbdd : ∀ᶠ i in 𝒮.U, |(∑ᶠ w, Real.log (X.max_det_norm Φ (X.log_derivatives v) i w)) / 𝒮.J i| ≤ ∑ f, 2 * |C f| := by
    filter_upwards [key, 𝒮.tendsto.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 𝒮.J i), div_le_iff₀ (by linarith)]
    exact hi.2.2
  obtain ⟨x, hx⟩ := bounded_seq_ultrafilter_converges hbdd
  have hvol : X.atom_2 Φ (X.log_derivatives v) = x := hx.limsup_eq
  refine ⟨key.mono fun i hi => hi.1, ?_⟩
  rw [hvol]
  refine hx.congr' ?_
  filter_upwards [key] with i hi
  rw [hi.2.1]

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
