module

public import Proofs.row_ops_independence
public import Proofs.tail_sum_weighted_comb
public import Proofs.trilinear_energy_bounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
open normed_smul_metric_space probabilistic_independence_bounds Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem zmod_unit_injective : Injective (embed_zmod_to_algebraic_closure (p := p)) := by
  intro a b h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def onepoint_image_finset_probabilistic_independence_bounds (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨embed_zmod_to_algebraic_closure, zmod_unit_injective⟩

def pullback_via_inverse_embedding {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun embed_zmod_to_algebraic_closure v)

omit [NeZero p] in
@[simp] theorem embedding_eval_simp {X : Type*} (z : ZMod p → X) (s : ZMod p) : pullback_via_inverse_embedding z (embed_zmod_to_algebraic_closure s) = z s := by
  rw [pullback_via_inverse_embedding, Function.leftInverse_invFun (zmod_unit_injective (p := p)) s]

omit [NeZero p] in
theorem sum_over_equals_indexed_sum {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ onepoint_image_finset_probabilistic_independence_bounds T, f v (pullback_via_inverse_embedding z v) = ∑ t ∈ T, f (embed_zmod_to_algebraic_closure t) (z t) := by
  simp only [onepoint_image_finset_probabilistic_independence_bounds, Finset.sum_map, Function.Embedding.coeFn_mk, embedding_eval_simp]

variable {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p}

def canonical_cone_element (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := limit_of_frobenius_twists p (onepoint_image_finset_probabilistic_independence_bounds T) (pullback_via_inverse_embedding z) (embed_zmod_to_algebraic_closure s)

omit [NeZero p] in
theorem norm_of_sum_le_sum_norm (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    normed_smul_metric_space.p_adic_norm_formula (canonical_cone_element T z s) ≤ ∑ t ∈ T, normed_smul_metric_space.p_adic_norm_formula (z t) := by
  unfold canonical_cone_element
  exact (norm_sum_le_sum_norm_probabilistic_independence_bounds p _ _ _).trans (sum_over_equals_indexed_sum T z fun _ x => normed_smul_metric_space.p_adic_norm_formula x).le

omit [NeZero p] in
theorem inner_product_sum_bound_row_ops_weighted_comb (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, normed_smul_metric_space.fin_sum_inclusion (z t) u ≤ normed_smul_metric_space.fin_sum_inclusion (canonical_cone_element T z s) u := by
  have hg := limit_satisfies_property p (onepoint_image_finset_probabilistic_independence_bounds T) (pullback_via_inverse_embedding z)
  have c := hg.le (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ u) (by unfold matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.martingale_integrable; rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_norm_zero]; simp)
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.energy_of_embedded] at c
  have f := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ u) (omega_comap p (onepoint_image_finset_probabilistic_independence_bounds T) (pullback_via_inverse_embedding z)) (embed_zmod_to_algebraic_closure s)
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_projection_identity, limit_component_identity] at f
  have e : ∑ v ∈ onepoint_image_finset_probabilistic_independence_bounds T, normed_smul_metric_space.fin_sum_inclusion (pullback_via_inverse_embedding z v) u = ∑ t ∈ T, normed_smul_metric_space.fin_sum_inclusion (z t) u :=
    sum_over_equals_indexed_sum T z fun _ x => normed_smul_metric_space.fin_sum_inclusion x u
  have comm : normed_smul_metric_space.fin_sum_inclusion u (canonical_cone_element T z s) = normed_smul_metric_space.fin_sum_inclusion (canonical_cone_element T z s) u := by
    unfold normed_smul_metric_space.fin_sum_inclusion; rw [dist_comm]; ring
  unfold canonical_cone_element at comm ⊢
  linarith

omit [NeZero p] in
theorem sum_equiv_under_embedding {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v)) (fun v => z (N v)) (embed_zmod_to_algebraic_closure s) = canonical_cone_element (Finset.univ.map ⟨N, hN⟩) z s := by
  classical
  unfold mackey_prime_characteristic canonical_cone_element
  refine (sum_congr_probabilistic_independence_bounds p _ _ (pullback_via_inverse_embedding z) _ fun v boolean_component_weight => ?_).trans ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
    rw [embedding_eval_simp]
    exact (zmod_unit_injective.comp hN).extend_apply _ _ k
  · congr 1
    ext x
    simp [onepoint_image_finset_probabilistic_independence_bounds]

omit [NeZero p] in
theorem complex_sum_inequality_row_ops_weighted_comb {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).step_mean = 0 ∧ (r v).step_mean = 0 ∧ (q v).step_mean = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (normed_smul_metric_space.p_adic_norm_formula (canonical_cone_element T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • canonical_cone_element T' q v) * normed_smul_metric_space.p_adic_norm_formula (canonical_cone_element T' q s) +
        ∑ t ∈ T', normed_smul_metric_space.fin_sum_inclusion (q t) (r v)) -
      normed_smul_metric_space.p_adic_norm_formula (canonical_cone_element T' q s) * (∑ t ∈ T', normed_smul_metric_space.p_adic_norm_formula (q t) - normed_smul_metric_space.p_adic_norm_formula (canonical_cone_element T' q s)) ≤
    normed_smul_metric_space.fin_sum_inclusion (canonical_cone_element T (fun v => a v ⊞₂ r v) s) (canonical_cone_element T' q s) := by
  have key := energy_decomposition_inequality_measure_minkowski_constructions p (M := W.M) W.2
    (onepoint_image_finset_probabilistic_independence_bounds T) (onepoint_image_finset_probabilistic_independence_bounds T') ((Finset.disjoint_map _).2 hd) (by rwa [onepoint_image_finset_probabilistic_independence_bounds, Finset.card_map])
    (pullback_via_inverse_embedding a) (pullback_via_inverse_embedding r) (pullback_via_inverse_embedding q) (fun v => h0 (invFun embed_zmod_to_algebraic_closure v)) ξ (by rwa [onepoint_image_finset_probabilistic_independence_bounds, Finset.card_map]) (embed_zmod_to_algebraic_closure s)
  simp only [canonical_cone_element, onepoint_image_finset_probabilistic_independence_bounds, Finset.sum_map, Function.Embedding.coeFn_mk, embedding_eval_simp] at key ⊢
  exact key

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω δ => E δ ω) (kernel_nonzero : α ≠ γ)
include hE

theorem distance_to_expansion (w w' : σ × Λ × Fin n → ℝ≥0) : normed_smul_metric_space.fin_sum_inclusion (𝒥.comb E w) (𝒥.comb E w') = four_point_cayley_matrix η w w' := by
  exact 𝒥.gram E w w' hE

theorem combined_vector_norm_squared_formula (w : σ × Λ × Fin n → ℝ≥0) : normed_smul_metric_space.p_adic_norm_formula (𝒥.comb E w) ^ 2 = four_point_cayley_matrix η w w := by
  rw [← distance_to_expansion 𝒥 hE w w]
  unfold normed_smul_metric_space.fin_sum_inclusion
  simp

theorem comb_norm_upper_bound_row_ops_weighted_comb_2 (h0 : 0 ≤ log_ratio_expr η) (h1 : log_ratio_expr η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    normed_smul_metric_space.p_adic_norm_formula (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) := by
  have hf := seven_arg_bound_le_E2 h0 h1 w
  rw [← combined_vector_norm_squared_formula 𝒥 hE w] at hf
  have hB : 0 ≤ (n : ℝ) * ∑ q, (w q : ℝ) := by positivity
  nlinarith

include kernel_nonzero

theorem jacobi_expansion_alpha_gamma (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.epsilon_lift l j (E α) (E γ) s = 𝒥.comb (row_update_single E α γ s) (jac_times_prod α γ l j) := by
  let i : Fin 2 ↪ σ := ⟨![α, γ], fun a b h => by
    fin_cases a <;> fin_cases b <;> simp_all [kernel_nonzero.symm]⟩
  have i0 : i 0 = α := rfl
  have i_two_ge_one : i 1 = γ := rfl
  have hz : ∀ q : σ × Λ × Fin n, q.1 ∉ Set.range i → jac_times_prod α γ l j q = 0 := by
    rintro ⟨δ, l', k⟩ hq
    exact swap_pair_eval_other_zero (fun h => hq ⟨0, i0.trans h.symm⟩) (fun h => hq ⟨1, i_two_ge_one.trans h.symm⟩) l l' j k
  rw [𝒥.sub (row_update_single E α γ s) i (jac_times_prod α γ l j) (single_update_comb_eq hE kernel_nonzero s) hz]
  dsimp only [combinatorial_structure_probabilistic_independence_bounds_3.epsilon_lift]
  congr 1
  · funext k ω
    fin_cases k
    · simp [i0, row_update_single, row_add_scaled]
    · simp [i_two_ge_one, row_update_single, update_of_ne kernel_nonzero.symm]
  · funext q
    obtain ⟨k, l', m⟩ := q
    fin_cases k
    · change _ = jac_times_prod α γ l j (α, l', m)
      rw [alpha_component_row_ops_weighted_comb kernel_nonzero]
      simp only [distribution_concentration_property, add_zero, Nat.add_right_cancel_iff, Fin.val_inj]
      split_ifs <;> simp_all
    · change _ = jac_times_prod α γ l j (γ, l', m)
      rw [gamma_component kernel_nonzero]
      simp only [distribution_concentration_property]
      split_ifs <;> simp_all

theorem jacobi_triple_bound (hK : 𝒥.variance_bound_property) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (row_update_single E α γ t) (jac_times_prod α γ l j)
    normed_smul_metric_space.p_adic_norm_formula (canonical_cone_element T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * log_ratio_expr η -
      2 * T.card * lo η l * (hi_expand η l - lo η l) + (hi_expand η l ^ 2 - lo η l ^ 2) ∧
    dist (canonical_cone_element T q s) ((T.card : ℝ≥0) • q s) ^ 2 = hi_expand η l ^ 2 - lo η l ^ 2 := by
  intro q
  set N : Finset (OnePoint (ZMod p)) :=
    T.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩
    with hN
  have hc : N.card = T.card := Finset.card_map _
  have H := hK l j (E α) (E γ) N (s : OnePoint (ZMod p)) (equidistributed_pair_iff hE kernel_nonzero) (by rw [hc]; exact h3)
  simp only at H
  obtain ⟨h1, h2⟩ := H
  have is_unit_preserved_under_ring_map : N.map (proportional_entries_from p) = onepoint_image_finset_probabilistic_independence_bounds T := by
    rw [hN, Finset.map_map]
    rfl
  have key : limit_of_frobenius_twists p (N.map (proportional_entries_from p))
      (fun v => (lo η l).toNNReal • 𝒥.epsilon_lift l j (E α) (E γ) (Function.invFun (proportional_entries_from p) v))
      (proportional_entries_from p (s : OnePoint (ZMod p))) = canonical_cone_element T q s := by
    rw [is_unit_preserved_under_ring_map]
    refine sum_congr_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    have ht : Function.invFun (proportional_entries_from p) (embed_zmod_to_algebraic_closure t) = (t : OnePoint (ZMod p)) :=
      Function.leftInverse_invFun (proportional_entries_from p).injective (t : OnePoint (ZMod p))
    simp only [Function.Embedding.coeFn_mk, embedding_eval_simp, ht, jacobi_expansion_alpha_gamma 𝒥 hE kernel_nonzero, q]
  rw [key, hc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [mul_smul, jacobi_expansion_alpha_gamma 𝒥 hE kernel_nonzero] at h2
  exact h2

theorem comb_orthogonality_vanishing_row_ops_weighted_comb_3 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ val_power_bound α γ R l m)
    (r_nonneg : val_power_bound α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    normed_smul_metric_space.fin_sum_inclusion (𝒥.comb (row_update_single E α γ t) (jac_times_prod α γ l j)) (𝒥.comb (row_update_single E α γ v) R) = four_point_cayley_matrix η (jac_times_prod α γ l j) R := by
  have hP : ∀ (l' : Λ) (m : ℕ),
      tag_of (fun i => jac_times_prod α γ l j (γ, l', i)) m ≤ tag_of (fun i => jac_times_prod α γ l j (α, l', i)) m := by
    intro l' m
    rw [← difference_operator_nonneg_iff, evaluation_row_ops_weighted_comb kernel_nonzero]
    split_ifs <;> norm_num
  rw [double_update_swap_symmetry hE kernel_nonzero 𝒥 h hP, frobenius_swap_01_10,
    double_update_eq_single_under_reversed_weight hE kernel_nonzero 𝒥 h fun l' m => difference_operator_nonneg_iff.1 (hR l' m)]
  have key : normed_smul_metric_space.fin_sum_inclusion (𝒥.comb (row_update_pair E α γ v t) (jac_times_prod γ α l j)) (𝒥.comb (row_update_pair E α γ v t) R) =
      four_point_cayley_matrix η (jac_times_prod γ α l j) R := 𝒥.gram _ _ _ (double_update_comb_eq hE kernel_nonzero h)
  rw [key, bilinear_form_swap_decomposition, r_nonneg, zero_mul, sub_zero]

theorem jacobi_polynomial_bound (hK : 𝒥.variance_bound_property) (hη : 0 < η) (eta_bound : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ hi_expand η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ val_power_bound α γ R l m)
    (r_nonneg : val_power_bound α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • jac_times_prod α γ l j
    let h := canonical_cone_element T (fun v => 𝒥.comb (row_update_single E α γ v) (c • P + R)) s
    T.card * four_point_cayley_matrix η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * log_ratio_expr η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.p_adic_norm_formula h * L) / p ≤ normed_smul_metric_space.fin_sum_inclusion h (𝒥.comb (row_update_single E α γ s) (c • P)) := by
  dsimp only
  classical
  have hlo : 0 < lo η l := lo_pos_and_le_upper eta_bound hl.1
  have h_bound_66 : lo η l ≤ hi_expand η l := lo_upper_bound_by_embedding hη hl.1
  have h_nonneg_val_2 : 0 ≤ log_ratio_expr η := nonneg_on_zero_three hη eta_bound
  have h_w_c_inv_g : log_ratio_expr η ≤ 1 := le_one_row_ops_weighted_comb_3 hη eta_bound
  have sieve_nonzero_cond : hi_expand η l - lo η l ≤ (1 + η) * lo η l * log_ratio_expr η := minus_lo_bound hη eta_bound hl.1
  have hL : hi_expand η l ≤ L := hl.2
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hu : ∀ v : ZMod p, proper_analytic_action_data fun ω δ => row_update_single E α γ v δ ω := fun v => single_update_comb_eq hE kernel_nonzero v
  set lo' : ℝ≥0 := (lo η l).toNNReal with h_log_ratio
  have hlor : (lo' : ℝ) = lo η l := Real.coe_toNNReal _ hlo.le
  set hC := canonical_cone_element T (fun v => 𝒥.comb (row_update_single E α γ v) (c • lo' • jac_times_prod α γ l j + R)) s with h_upper_bound_2
  have hH : 0 ≤ normed_smul_metric_space.p_adic_norm_formula hC := norm_nonneg_normed_cone_structure_3 _
  have h_field_surj_2 : four_point_cayley_matrix η (jac_times_prod α γ l j) (jac_times_prod α γ l j) = (2 * j + 1) * log_ratio_expr η := bilinear_form_self_swap kernel_nonzero l j
  have group_convolution_form : four_point_cayley_matrix η (c • lo' • jac_times_prod α γ l j) (c • lo' • jac_times_prod α γ l j + R) =
      c * lo η l * (c * lo η l * ((2 * j + 1) * log_ratio_expr η) + four_point_cayley_matrix η (jac_times_prod α γ l j) R) := by
    rw [bilinear_form_smul_left_row_ops_weighted_comb, bilinear_form_smul_left_row_ops_weighted_comb, bilinear_form_symm_row_ops_weighted_comb, additive_row_ops_weighted_comb_5, bilinear_form_smul_left_row_ops_weighted_comb, bilinear_form_smul_left_row_ops_weighted_comb,
      bilinear_form_symm_row_ops_weighted_comb R, h_field_surj_2, hlor]
    ring
  rw [group_convolution_form]
  rcases eq_or_ne c 0 with hc0 | h_tensor_nonzero
  · subst hc0
    rw [𝒥.transform_smul_linear _ _ _ (hu s), inner_smul_right_normed_cone_structure]
    have : 0 ≤ 2 * (T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.p_adic_norm_formula hC * L) / p := by
      have : 0 < L := hlo.trans_le (h_bound_66.trans hL)
      positivity
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_zero, zero_sub]
    linarith
  set T' : Finset (ZMod p) := Finset.univ \ T with hT'
  have hd : Disjoint T T' := Finset.disjoint_sdiff
  have hN : T'.card = p - T.card := by rw [hT', Finset.card_univ_sdiff, ZMod.card]
  have h3 : 3 ≤ T'.card := by omega
  have cn := jacobi_triple_bound 𝒥 hE kernel_nonzero hK l j h3 s
  dsimp only at cn
  set q : ZMod p → W.M.F := fun t => lo' • 𝒥.comb (row_update_single E α γ t) (jac_times_prod α γ l j) with hq
  have neg_j_tau_product : ∀ t, q t = 𝒥.comb (row_update_single E α γ t) (lo' • jac_times_prod α γ l j) := fun t =>
    (𝒥.transform_smul_linear (row_update_single E α γ t) lo' (jac_times_prod α γ l j) (hu t)).symm
  set N : ℝ := (T'.card : ℝ) with card_def_2
  have n_def_eq : (8 : ℝ) ≤ N := by
    have : 8 ≤ T'.card := by omega
    rw [card_def_2]
    exact_mod_cast this
  have h_divisibility_4 : (p : ℝ) ≤ 2 * N := by
    have : p ≤ 2 * T'.card := by omega
    rw [card_def_2]
    exact_mod_cast this
  have hcpos : 0 < c := pos_iff_ne_zero.2 h_tensor_nonzero
  have h_basis_ext : (0 : ℝ) < c := hcpos
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have n_ne_zero_2 : (T'.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ξ : ℝ≥0 := (T'.card : ℝ≥0) / c with h_xi_def
  have h_in_base_range : (ξ : ℝ) = N / c := by rw [h_xi_def, NNReal.coe_div, NNReal.coe_natCast]
  have hξ : (T'.card : ℝ) - 2 ≤ ξ := by
    rw [h_in_base_range, le_div_iff₀ h_basis_ext]
    nlinarith
  set a : ZMod p → W.M.F := fun v => 𝒥.comb (row_update_single E α γ v) (c • lo' • jac_times_prod α γ l j) with ha
  set r : ZMod p → W.M.F := fun v => 𝒥.comb (row_update_single E α γ v) R with hr
  have h0 : ∀ v, (a v).step_mean = 0 ∧ (r v).step_mean = 0 ∧ (q v).step_mean = 0 := fun v =>
    ⟨𝒥.mean _ _ (hu v), 𝒥.mean _ _ (hu v), by rw [neg_j_tau_product]; exact 𝒥.mean _ _ (hu v)⟩
  have test := complex_sum_inequality_row_ops_weighted_comb hd h3 a r q h0 ξ hξ s
  have hh : hC = canonical_cone_element T (fun v => a v ⊞₂ r v) s := by
    rw [h_upper_bound_2]
    congr 1
    funext v
    exact 𝒥.additive_cone_pairing_decomposition _ _ _ (hu v)
  rw [← hh] at test
  set G := normed_smul_metric_space.p_adic_norm_formula (canonical_cone_element T' q s) with h_zero_2
  set D := dist (canonical_cone_element T' q s) ((T'.card : ℝ≥0) • q s) with hd_def
  have h_etale_chart : ∀ v, dist (canonical_cone_element T' q v) ((T'.card : ℝ≥0) • q v) = D := fun v => by
    have e := (jacobi_triple_bound 𝒥 hE kernel_nonzero hK l j h3 v).2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (e.trans cn.2.symm)
  have hav : ∀ v, a v = c • q v := fun v => by
    rw [neg_j_tau_product]
    exact 𝒥.transform_smul_linear _ _ _ (hu v)
  have h_forall_k_j : ∀ v, dist (a v) (ξ⁻¹ • canonical_cone_element T' q v) = c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) := fun v => by
    rw [hav, h_xi_def, inv_div, div_eq_mul_inv, ← smul_smul, normed_smul_metric_space.dist_smul_nnreal, ← h_etale_chart v]
    congr 1
    conv_lhs => rw [← inv_smul_smul₀ n_ne_zero_2 (q v)]
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]
  have hip : ∀ v ∈ T, ∑ t ∈ T', normed_smul_metric_space.fin_sum_inclusion (q t) (r v) = N * (lo η l * four_point_cayley_matrix η (jac_times_prod α γ l j) R) := by
    intro v boolean_component_weight
    rw [Finset.sum_congr rfl (g := fun _ => lo η l * four_point_cayley_matrix η (jac_times_prod α γ l j) R), Finset.sum_const,
      nsmul_eq_mul]
    intro t ht
    have hvt : v ≠ t := fun e => Finset.disjoint_left.1 hd boolean_component_weight (e ▸ ht)
    simp only [hq, hr]
    rw [hermitian_trace_form_symmetric, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric, comb_orthogonality_vanishing_row_ops_weighted_comb_3 𝒥 hE kernel_nonzero l j hR r_nonneg hvt, hlor]
  have hnq : ∀ t, normed_smul_metric_space.p_adic_norm_formula (q t) ^ 2 = lo η l ^ 2 * ((2 * j + 1) * log_ratio_expr η) := fun t => by
    rw [neg_j_tau_product, combined_vector_norm_squared_formula 𝒥 (hu t), bilinear_form_smul_left_row_ops_weighted_comb, bilinear_form_symm_row_ops_weighted_comb, bilinear_form_smul_left_row_ops_weighted_comb, h_field_surj_2, hlor]
    ring
  have norm_eq_5 : ∀ t, normed_smul_metric_space.p_adic_norm_formula (q t) = normed_smul_metric_space.p_adic_norm_formula (q s) := fun t =>
    (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 ((hnq t).trans (hnq s).symm)
  have hsum : ∑ v ∈ T, (G ^ 2 / ξ - dist (a v) (ξ⁻¹ • canonical_cone_element T' q v) * G +
      ∑ t ∈ T', normed_smul_metric_space.fin_sum_inclusion (q t) (r v)) =
      T.card * (G ^ 2 / ξ - c * (((T'.card : ℝ≥0)⁻¹ : ℝ≥0) * D) * G +
        N * (lo η l * four_point_cayley_matrix η (jac_times_prod α γ l j) R)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun v boolean_component_weight => by rw [h_forall_k_j v, hip v boolean_component_weight]
  have hsq : ∑ t ∈ T', normed_smul_metric_space.p_adic_norm_formula (q t) = N * normed_smul_metric_space.p_adic_norm_formula (q s) := by
    rw [Finset.sum_congr rfl fun t _ => norm_eq_5 t, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hsq, h_in_base_range, NNReal.coe_inv, NNReal.coe_natCast] at test
  rw [𝒥.transform_smul_linear _ _ _ (hu s), inner_smul_right_normed_cone_structure, ← neg_j_tau_product s]
  have hB := cross_inner_product_approx hC (canonical_cone_element T' q s) ((T'.card : ℝ≥0) • q s)
  rw [inner_smul_right_normed_cone_structure, NNReal.coe_natCast] at hB
  have hB' := (abs_le.1 hB).2
  rw [← hd_def] at hB'
  simp only [← card_def_2] at test hB'
  set H := normed_smul_metric_space.p_adic_norm_formula hC
  set J := normed_smul_metric_space.fin_sum_inclusion hC (q s)
  set I := normed_smul_metric_space.fin_sum_inclusion hC (canonical_cone_element T' q s)
  set evaluation_norm_bound := normed_smul_metric_space.p_adic_norm_formula (q s)
  set F := four_point_cayley_matrix η (jac_times_prod α γ l j) R
  have h_min_spec : 0 ≤ G := norm_nonneg_normed_cone_structure_3 _
  have hD0 : 0 ≤ D := dist_nonneg
  have eval_norm_nonneg : 0 ≤ evaluation_norm_bound := norm_nonneg_normed_cone_structure_3 _
  have term_vzvylp := cn.1
  have local_cont_diff_congruence := cn.2
  have h_eval_sq : evaluation_norm_bound ^ 2 = lo η l ^ 2 * ((2 * j + 1) * log_ratio_expr η) := hnq s
  have h_pos_n : (0 : ℝ) < N := by linarith
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j := by positivity
  set w := log_ratio_expr η
  set x := lo η l
  set y := hi_expand η l
  have hinv : N * N⁻¹ = 1 := mul_inv_cancel₀ h_pos_n.ne'
  have sigma_zero_result : 0 < N⁻¹ := inv_pos.2 h_pos_n
  have h_diag_product : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_eventually_homog : G ^ 2 / (N / c) = c * G ^ 2 * N⁻¹ := by field_simp
  rw [h_eventually_homog] at test
  clear_value G D H J I evaluation_norm_bound F w x y N
  have e1 : G * (N * evaluation_norm_bound - G) ≤ N * ((1 + η) * (x ^ 2 * w)) := by
    have matrix_right_inverse : N * x * (y - x) ≤ N * x * ((1 + η) * x * w) :=
      mul_le_mul_of_nonneg_left sieve_nonzero_cond (mul_nonneg h_pos_n.le hlo.le)
    have matrix_left_inverse : (N * evaluation_norm_bound) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, h_eval_sq]
    linarith [sq_nonneg (N * evaluation_norm_bound - G), sq_nonneg D, cn.1, cn.2]
  have l_pos : 0 ≤ L := hlo.le.trans (h_bound_66.trans hL)
  have hxL : x ≤ L := h_bound_66.trans hL
  have hyL : y * y ≤ L * L := mul_le_mul hL hL (by linarith) l_pos
  have d_sq_le_l_sq : D ^ 2 ≤ L ^ 2 := by linarith only [hyL, cn.2, sq_nonneg x]
  have hDL : D ≤ L := (pow_le_pow_iff_left₀ hD0 l_pos two_ne_zero).1 d_sq_le_l_sq
  have eval_norm_bound : evaluation_norm_bound ≤ n * L := by
    have a1 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlo.le hxL 2
    have a0 := mul_le_mul_of_nonneg_left h_w_c_inv_g (by linarith : (0 : ℝ) ≤ 2 * j + 1)
    have a2 : (2 * j + 1) * w ≤ (n : ℝ) ^ 2 := by
      linarith only [a0, hj, sq_nonneg ((n : ℝ) - 1)]
    have a3 := mul_le_mul a1 a2 (by positivity) (sq_nonneg L)
    have : evaluation_norm_bound ^ 2 ≤ (n * L) ^ 2 := by rw [h_eval_sq]; linarith only [a3]
    exact (pow_le_pow_iff_left₀ eval_norm_nonneg (mul_nonneg (Nat.cast_nonneg n) l_pos) two_ne_zero).1 this
  have matrix_right_inverse : 0 ≤ N * x * (y - x) := mul_nonneg (mul_nonneg h_pos_n.le hlo.le) (sub_nonneg.2 h_bound_66)
  have matrix_left_inverse : (N * evaluation_norm_bound) ^ 2 = N ^ 2 * (x ^ 2 * ((2 * j + 1) * w)) := by rw [mul_pow, h_eval_sq]
  have h_dim_bound_6 : G ≤ N * evaluation_norm_bound + D := by
    have : G ^ 2 ≤ (N * evaluation_norm_bound + D) ^ 2 := by
      linarith only [cn.1, cn.2, matrix_right_inverse, matrix_left_inverse, mul_nonneg (mul_nonneg h_pos_n.le eval_norm_nonneg) hD0]
    exact (pow_le_pow_iff_left₀ h_min_spec (by positivity) two_ne_zero).1 this
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have g_inverse_lipschitz : c ^ 2 * (2 * x * (y - x) + N⁻¹ * D * G) ≤ (2 + 2 * n) * L ^ 2 := by
    have bound_iterated : x * (y - x) ≤ L * L := mul_le_mul hxL (by linarith) (sub_nonneg.2 h_bound_66) l_pos
    have e := mul_le_mul_of_nonneg_left h_dim_bound_6 (mul_nonneg sigma_zero_result.le hD0)
    have e' : N⁻¹ * D * (N * evaluation_norm_bound + D) = D * evaluation_norm_bound + N⁻¹ * D ^ 2 := by
      linear_combination (D * evaluation_norm_bound) * hinv
    have card_le_two_pow_T : D * evaluation_norm_bound ≤ L * (n * L) := mul_le_mul hDL eval_norm_bound eval_norm_nonneg l_pos
    have block_matrix_assembly : N⁻¹ * D ^ 2 ≤ D ^ 2 := mul_le_of_le_one_left (sq_nonneg D) h_diag_product
    have le_two_pow_T : 0 ≤ 2 * x * (y - x) + N⁻¹ * D * G :=
      add_nonneg (mul_nonneg (mul_nonneg two_pos.le hlo.le) (sub_nonneg.2 h_bound_66))
        (mul_nonneg (mul_nonneg sigma_zero_result.le hD0) h_min_spec)
    have poly_struct_invariance : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ h_basis_ext.le hc1
    have p_adic_quotient_comp := mul_le_of_le_one_left le_two_pow_T poly_struct_invariance
    linarith only [p_adic_quotient_comp, bound_iterated, e, e', card_le_two_pow_T, block_matrix_assembly, d_sq_le_l_sq, mul_nonneg (sub_nonneg.2 hn1) (sq_nonneg L)]
  set Q := 2 * (T.card * (2 + 2 * n) * L ^ 2 + H * L) / p with hQ
  have modular_e4 : T.card * (2 + 2 * n) * L ^ 2 + H * L ≤ N * Q := by
    have schwarz_form_and_metric_smoothness : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + H * L :=
      add_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hn1])) (sq_nonneg L))
        (mul_nonneg hH l_pos)
    rw [hQ, mul_div_assoc', le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h_divisibility_4 schwarz_form_and_metric_smoothness]
  have e2 : c * H * D ≤ H * L := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hc1 hDL hD0 zero_le_one) hH
    linarith only [this]
  have valuation_subring_integral : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have eventually_property_c_at_top := mul_le_mul_of_nonneg_left g_inverse_lipschitz valuation_subring_integral
  have bounded_height_and_index_main_implication : 0 ≤ T.card * c ^ 2 * ((y ^ 2 - x ^ 2) * N⁻¹) := by
    rw [← cn.2]
    exact mul_nonneg (mul_nonneg valuation_subring_integral (sq_nonneg _)) (mul_nonneg (sq_nonneg D) sigma_zero_result.le)
  have g2_bound : T.card * (c ^ 2 * G ^ 2 * N⁻¹) = T.card * (c ^ 2 * (N * (x ^ 2 * ((2 * j + 1) * w)) -
      2 * x * (y - x) + (y ^ 2 - x ^ 2) * N⁻¹)) := by
    linear_combination (T.card * c ^ 2 * N⁻¹) * cn.1 +
      (T.card * c ^ 2 * (N * x ^ 2 * ((2 * j + 1) * w) - 2 * x * (y - x))) * hinv
  have poly_q := mul_le_mul_of_nonneg_left e1 h_basis_ext.le
  have lie_adjoint_and_bilinear_forms := mul_le_mul_of_nonneg_left hB' h_basis_ext.le
  have gaussian_sum_period_domain := mul_le_mul_of_nonneg_left test h_basis_ext.le
  have key : N * (T.card * (c * x * (c * x * ((2 * j + 1) * w) + F)) - c * ((1 + η) * (x ^ 2 * w)) -
      Q) ≤ N * (c * J) := by
    linarith only [poly_q, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, g2_bound, eventually_property_c_at_top, bounded_height_and_index_main_implication, modular_e4, e2]
  exact le_of_mul_le_mul_left key h_pos_n

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
