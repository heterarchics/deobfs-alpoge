module
public import Proofs.roth_height_derivations
public import Proofs.recurrence_cost_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.valuation_derivation_germ_bounds
open Matrix Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem germ_bound_monotone_decreasing {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ} {V : Matrix κ ι ℚ}
    {U : Matrix β ι ℚ} {G G' : ℝ} (h : witt_vector_bound x V U G) (hG : G' ≤ G) : witt_vector_bound x V U G' := by
  obtain ⟨o, ho, hG₀, hw⟩ := h
  exact ⟨o, ho, hG.trans hG₀, hw⟩

namespace derivation_matrix_independence

theorem valuation_sum_product {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {σ : Type} [Fintype σ] (p q : σ → K)
    (hp : ∀ i, p i ∈ z.A) (hq : ∀ i, q i ∈ z.A) :
    z.val (∑ i, p i * q i) = ∑ i, z.val (p i) * z.val (q i) := by
  have hmem : ∑ i, p i * q i ∈ z.A := z.A.sum_mem fun i _ => z.A.mul_mem (hp i) (hq i)
  have e : (⟨∑ i, p i * q i, hmem⟩ : z.A) = ∑ i, ⟨p i, hp i⟩ * ⟨q i, hq i⟩ := by
    ext
    simp
  have key : ∀ (y : K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => by simp [pointed_stalk_hom.val, h]
  rw [key _ hmem, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, key _ (hp i), key _ (hq i)]

theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {K : Type} [Field K] [CharZero K] {σ : Type} (t : Finset σ) (d : σ → Derivation ℚ K K) (y : K) :
    (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) d t) y
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
  exact this

theorem derivations_on_generators_linear_independent (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
    {w : κ → Derivation ℚ 𝒢.K 𝒢.K} (hw : LinearIndependent 𝒢.K w) :
    LinearIndependent 𝒢.K (Matrix.of fun c i => w c (𝒢.T i)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 hw g (recurrence_cost_and_monotonicity.derivation_zero_on_pair hr_applied 𝒢 _ fun j => ?_)
  have := congrFun hg j
  simpa [sum_derivations_apply_pointwise_growth_derivations_and_transcendence, Derivation.smul_apply, Finset.sum_apply] using this

omit [Fintype ι] in
theorem weight_transfer_via_matrix (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) {𝒢 : Germ ℚ} {a X L : ℕ} (hX : 2 ≤ X) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) {κ : Type}
    [Fintype κ] {f : ι → 𝒢.K} (hf : ∀ l, 𝒢.is_wth_power_form X L (f l)) {w : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (hw : ∀ c i, 𝒢.is_wth_power_form X L (w c (𝒢.T i))) :
    𝒢.row_at_label w f = (Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val * 𝒢.row_at_label 𝒢.D f := by
  ext c l
  have hDf : ∀ i, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i =>
    ((hr_applied ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) fun j => (recurrence_cost_and_monotonicity.germ_derivation_independent_embedding hr_applied 𝒢 hX).2 i j).1
  have h1 : w c (f l) = ∑ i, w c (𝒢.T i) * 𝒢.D i (f l) := by
    conv_lhs => rw [(hr_applied ℚ 𝒢 a X L).2.2.1 (w c)]
    rw [sum_derivations_apply_pointwise_growth_derivations_and_transcendence]
    simp [Derivation.smul_apply]
  simp only [Germ.row_at_label, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h1]
  exact valuation_sum_product _ _ _ (fun i => (hw c i).1) hDf

theorem derivation_generator_matrix_det_is_unit (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (h_reg_cond : wit_jacobian_composition) {𝒢 : Germ ℚ} {a X L : ℕ} (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2)
    {w : Fin 𝒢.s → Derivation ℚ 𝒢.K 𝒢.K} (hw : 𝒢.independent_pair_structure X L w) :
    IsUnit ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).det := by
  have hN := derivations_on_generators_linear_independent hr_applied hw.1
  have hrank := (h_reg_cond ℚ 𝒢 a X L hR).1 (Fin 𝒢.s) (Fin 𝒢.s) (Matrix.of fun c i => w c (𝒢.T i))
    (by simpa using hR.1) fun c i => hw.2 c i
  have hind : LinearIndependent ℚ ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank,
      hN.rank_matrix]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hind)

theorem polynomial_bound_on_power_of_two {n : ℕ} (hn : 2 ≤ n) : 8 * (n + 1) ^ 2 ≤ 2 ^ size n := by
  unfold size
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : n + 2 ≤ 2 ^ n := by omega
  have h4 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 2 * n + 3 ≤ 2 ^ (n + 2) := by rw [pow_add]; norm_num; omega
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ n) ^ 2 := by gcongr
    _ = 2 ^ (2 * n + 3) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.trans h4)

theorem linear_bound_via_derivation_matrix_independence {a L : ℕ} (hL : 0 < L) : L + threshold_power a 2 ≤ threshold_power a 9 * L := by
  have h_exp_lower_bound_2 : threshold_power a 9 = threshold_power a 2 * threshold_power a 7 := recurrence_cost_and_monotonicity.tower_add_split a 2 7
  have h7 : 7 ≤ threshold_power a 7 := recurrence_cost_and_monotonicity.le_self_pow_recurrence_cost_and_monotonicity a 7
  have h2 : 1 ≤ threshold_power a 2 := recurrence_cost_and_monotonicity.opaque_fn_positive a 2
  rw [h_exp_lower_bound_2]
  generalize threshold_power a 2 = c2 at h2 ⊢
  generalize threshold_power a 7 = main_classification_result at h7 ⊢
  nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left c2 h7), Nat.mul_le_mul_left c2 hL,
    Nat.mul_le_mul_right L h2]

omit [Fintype ι] in
theorem preserved_under_row_extension (bound_result_2 : submatrix_bound_and_trivial_cases) {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {W : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : witt_vector_bound x W U G) :
    witt_vector_bound x (Matrix.fromRows (empty_index_matrix ι) W) U G := by
  classical
  exact bound_result_2.1 ι ι κ (Empty ⊕ κ) β β x id W U (Matrix.fromRows (empty_index_matrix ι) W) U (Matrix.fromRows 0 1) 0 1
    (Equiv.refl β) G G le_rfl (by simp [Matrix.fromRows_mul, empty_index_matrix]) (by simp) (by simp) h

end derivation_matrix_independence

open derivation_matrix_independence in
theorem negation_of_under_germ_conditions (h_quadratic_bound_4 : matrix_word_data) (h_ga_le_as : matrix_factorization) (bound_result_2 : submatrix_bound_and_trivial_cases) (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (h_reg_cond : wit_jacobian_composition)
    {𝒢 : Germ ℚ} {a X L : ℕ} {J G : ℝ} {β : Type} [Fintype β] [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K}
    {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (ha : 0 < a)
    (hD : 𝒢.commutator_square_condition a X L (threshold_power a 9 * L) J) (hF : 𝒢.germ_base_hypothesis a X L J f v u) (hG : 0 ≤ G)
    (hQ : 𝒢.germ_height_bound f v u G) : ¬ witt_vector_bound (𝒢.z.val ∘ f) (empty_index_matrix ι) (𝒢.row_at_label v f) (2 * J) := by
  classical
  intro cl_plus_aj_bound
  obtain ⟨frobenius_twist_evaluation, b_witness_2, h_phi_3, -⟩ := hF
  obtain ⟨hs, h_a_le_l, l_pos, hX, -⟩ := id hD
  have hsr : r + card β = 𝒢.s := by simpa using h_phi_3.2
  have h_result_14 := (hr_applied ℚ 𝒢 a X L).2.2.2.2.2.2 (threshold_power a 9 * L) J hD
  have hL' : L ≤ threshold_power a 9 * L := Nat.le_mul_of_pos_left L (recurrence_cost_and_monotonicity.binomial_coefficient_positivity a 9)
  have h_sub_ne_zero : 9 ≤ threshold_power a 9 := recurrence_cost_and_monotonicity.le_self_pow_recurrence_cost_and_monotonicity a 9
  have hL2 : 2 ≤ threshold_power a 9 * L := by nlinarith
  have h_det_norm_lower_bound : (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ J := by
    have hN : 8 * (𝒢.s + 1) ^ 2 ≤ 2 ^ size (threshold_power a 9 * L) :=
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)).trans (polynomial_bound_on_power_of_two hL2)
    have h_reduction_bound : (8 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (threshold_power a 9 * L) : ℕ) : ℝ) := by exact_mod_cast hN
    have nonvanishing_log_representation : (1 / 2 : ℝ) < Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have := Real.log_two_gt_d9
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ size (threshold_power a 9 * L) : ℕ) : ℝ) := by positivity
    calc (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (threshold_power a 9 * L) : ℕ) : ℝ) * (1 / 2) := by linarith
      _ ≤ ((2 ^ size (threshold_power a 9 * L) : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_left nonvanishing_log_representation.le hpos
      _ ≤ J := h_result_14.1
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (by positivity) h_det_norm_lower_bound
  have hk : L + threshold_power a 2 ≤ threshold_power a 9 * L := linear_bound_via_derivation_matrix_independence l_pos
  have valuation_compat : 𝒢.valuation_compatibility_state_machine_expansion a X L 2 := (h_result_14.2 a L 0 hs h_a_le_l l_pos).2.1 2 hk
  have hcard : card (Fin 𝒢.s) = card (Fin r ⊕ β) := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr]
  let e : Fin 𝒢.s ≃ Fin r ⊕ β := Fintype.equivOfCardEq hcard
  have hw : 𝒢.independent_pair_structure X L fun c => Sum.elim v u (e c) := recurrence_cost_and_monotonicity.derivation_family_reindex h_phi_3.1 e e.injective
  have hrows := weight_transfer_via_matrix hr_applied (by omega) valuation_compat (fun l => (frobenius_twist_evaluation.1.2 l).1) hw.2
  have hunit := derivation_generator_matrix_det_is_unit hr_applied h_reg_cond valuation_compat hw
  set denominator_clearing_condition_def := (Matrix.of fun c i => Sum.elim v u (e c) (𝒢.T i)).map 𝒢.z.val with norm_times_unit
  have linear_indep_scaling : LinearIndependent ℚ (𝒢.row_at_label (fun c => Sum.elim v u (e c)) f).row := by
    rw [hrows, ← Matrix.vecMul_injective_iff]
    rw [← Matrix.vecMul_injective_iff] at b_witness_2
    have h_injective_23 : Function.Injective denominator_clearing_condition_def.vecMul :=
      Matrix.vecMul_injective_iff.2 (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hunit))
    intro y y' h
    simp only [← Matrix.vecMul_vecMul] at h
    exact h_injective_23 (b_witness_2 h)
  have hsub : (Matrix.fromRows (𝒢.row_at_label v f) (𝒢.row_at_label u f)).submatrix e id =
      𝒢.row_at_label (fun c => Sum.elim v u (e c)) f := by
    ext c l
    rcases h : e c with b | b <;> simp [Germ.row_at_label, h]
  have hx : ∀ l, (𝒢.z.val ∘ f) l ≠ 0 := fun l => (frobenius_twist_evaluation.1.2 l).2
  let σ : (Empty ⊕ Fin r) ⊕ β ≃ Fin 𝒢.s :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin r)) (Equiv.refl β)).trans e.symm
  have h_lin_indep_rows : LinearIndependent ℚ (Matrix.fromRows (Matrix.fromRows (empty_index_matrix ι) (𝒢.row_at_label v f)) (𝒢.row_at_label u f)).row := by
    convert linear_indep_scaling.comp σ σ.injective using 1
    funext k l
    rcases k with (k | k) | k
    · exact k.elim
    · simp [σ, Germ.row_at_label]
    · simp [σ, Germ.row_at_label]
  have bound_add_diophantine_approximation_bounds_7 := h_ga_le_as ι Empty (Fin r) β (𝒢.z.val ∘ f) (empty_index_matrix ι) (𝒢.row_at_label v f) (𝒢.row_at_label u f) G (2 * J) hx h_lin_indep_rows
    (preserved_under_row_extension bound_result_2 hQ) cl_plus_aj_bound
  have h_derivative_3 : 𝒢.is_t_function_of_n X L (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D := by
    refine ⟨?_, by simp⟩
    have heq : (Sum.elim (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D) = 𝒢.D ∘ Equiv.emptySum Empty (Fin 𝒢.s) := by
      funext k
      rcases k with k | k
      · exact k.elim
      · rfl
    rw [heq]
    exact recurrence_cost_and_monotonicity.derivation_family_reindex (recurrence_cost_and_monotonicity.germ_derivation_independent_embedding hr_applied 𝒢 (by omega)) _ (Equiv.injective _)
  refine h_quadratic_bound_4 𝒢 a X L J ι Empty (Fin 𝒢.s) f Empty.elim 𝒢.D ha hD frobenius_twist_evaluation h_derivative_3 (fun i => i.elim) b_witness_2 ?_
  refine bound_result_2.1 ι ι Empty Empty (Fin r ⊕ β) (Fin 𝒢.s) (𝒢.z.val ∘ f) id (empty_index_matrix ι)
    (Matrix.fromRows (𝒢.row_at_label v f) (𝒢.row_at_label u f)) (empty_index_matrix ι) (𝒢.row_at_label 𝒢.D f) 0 0 denominator_clearing_condition_def⁻¹ e _ _ ?_
    (Subsingleton.elim _ _) ?_ (Matrix.isUnit_nonsing_inv_det denominator_clearing_condition_def hunit).ne_zero bound_add_diophantine_approximation_bounds_7
  · have hc : (card Empty + card (Fin r) + card β + 1 : ℕ) = 𝒢.s + 1 := by simp; omega
    have gauss_valuation_on_polynomials : J / a ≤ J := div_le_self left_kernel_of_one_minus_eps (by exact_mod_cast ha)
    rw [hc]
    push_cast
    linarith
  · rw [hsub, Matrix.submatrix_id_id, Matrix.zero_mul, zero_add, hrows, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]

theorem existence_nonsingular_submatrix_with_height_bound (hPL : modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem) (h_alg_indep_basis : local_graded_module_axiom) (effective_transfer_property_holds : general_field_invertible_submatrix) {κ : Type} [Fintype κ]
    [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent ℚ V.row) (hS : measure_small_structure x V ε θ) (w : Option Nat.Primes) :
    ∃ I, (scaled_submatrix x V I).det ≠ 0 ∧ ∀ i, weighted_norm_adelic_transcendence_setup w (((scaled_submatrix x V I)⁻¹ *ᵥ θ) i) ≤ w.elim ε fun _ => 1 := by
  classical
  obtain ⟨I, hI, hb⟩ := effective_transfer_property_holds ℚ ι κ (modular_forms_eisenstein_galois.var_selector w) x V hx hV
  refine ⟨I, hI, fun i => ?_⟩
  have hball : witt_coefficient_filter_condition w 1 x ((scaled_submatrix x V I)⁻¹ i ᵥ* V) := by
    refine ((h_alg_indep_basis ι x hx).2 w 1 _).2 fun l => ?_
    rw [← hPL.1 w]
    exact hb i l
  exact hS w _ hball

theorem log_height_bound_for_inverse_submatrix_solution (hFH : solution_height_bound_height_bound_roth_theorem) {r a : ℕ} {J Λ : ℝ} (x : ι → ℚ) (V : Matrix (Fin r) ι ℚ)
    (θ : Fin r → ℚ) (hx : ∀ l, x l ≠ 0) (h_pos_zero_two : ∑ l, logHeight₁ (x l) ≤ a * J) (hr : ((r ^ 2 : ℕ) : ℝ) ≤ J)
    (hΛ : -J ≤ Λ) (hS : measure_small_structure x V (Real.exp (-Λ)) θ) (hng : ¬ witt_vector_bound x (empty_index_matrix ι) V (2 * J)) (I : Fin r → ι)
    (hI : (scaled_submatrix x V I).det ≠ 0) : logHeight ((scaled_submatrix x V I)⁻¹ *ᵥ θ) ≤ (2 * a + 4) * J := by
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (by positivity) hr
  have hS' : measure_small_structure x V (Real.exp (max 0 (-Λ))) θ := by
    intro w c hc
    have := hS w c hc
    cases w with
    | none => exact this.trans (Real.exp_le_exp.2 (le_max_right _ _))
    | some q => exact this
  have h := hFH ι (Fin r) x V θ (2 * J) (max 0 (-Λ)) hx (le_max_left _ _) hS' hng I hI
  have hm : max 0 (-Λ) ≤ J := max_le left_kernel_of_one_minus_eps (by linarith)
  simp only [Fintype.card_fin] at h
  push_cast at hr
  linarith

end bounded_height_framework.V.height_bound_roth_theorem.valuation_derivation_germ_bounds
