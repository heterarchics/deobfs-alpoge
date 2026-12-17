module

public import Proofs.row_ops_mod_pn
public import Proofs.prefix_sum_vector_identities
public import Proofs.energy_interpolation_inequality

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
open normed_smul_metric_space probabilistic_independence_bounds Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem zmod_to_algebraic_closure_injective : Injective (embed_zmod_to_algebraic_closure (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def sl3_generators (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨embed_zmod_to_algebraic_closure, zmod_to_algebraic_closure_injective⟩

def pullback_via_inverse_embedding {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun embed_zmod_to_algebraic_closure v)

omit [NeZero p] in
@[simp] theorem pullback_of_embedding_is_identity {X : Type*} (z : ZMod p → X) (s : ZMod p) : pullback_via_inverse_embedding z (embed_zmod_to_algebraic_closure s) = z s :=
  congrArg z (leftInverse_invFun zmod_to_algebraic_closure_injective s)

omit [NeZero p] in
theorem sum_constant_over_one_points {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ sl3_generators T, f v (pullback_via_inverse_embedding z v) = ∑ t ∈ T, f (embed_zmod_to_algebraic_closure t) (z t) := by
  rw [sl3_generators, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (pullback_of_embedding_is_identity z t)

variable {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p}

def canonical_cone_element (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := limit_of_frobenius_twists p (sl3_generators T) (pullback_via_inverse_embedding z) (embed_zmod_to_algebraic_closure s)

omit [NeZero p] in
theorem norm_of_weighted_mean_bounded_by_sum (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    normed_smul_metric_space.norm_from_origin (canonical_cone_element T z s) ≤ ∑ t ∈ T, normed_smul_metric_space.norm_from_origin (z t) :=
  (norm_agg_le_sum_norm p _ _ _).trans_eq (sum_constant_over_one_points T z fun _ => normed_smul_metric_space.norm_from_origin)

omit [NeZero p] in
theorem inner_product_weighted_mean_lower_bound (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, normed_smul_metric_space.inner_product_form (z t) u ≤ normed_smul_metric_space.inner_product_form (canonical_cone_element T z s) u :=
  (sum_constant_over_one_points T z fun _ x => normed_smul_metric_space.inner_product_form x u).ge.trans (sum_eval_le_agg_eval p _ _ _ u)

omit [NeZero p] in
theorem weighted_mean_commutes_with_injective_reindexing {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v)) (fun v => z (N v)) (embed_zmod_to_algebraic_closure s) = canonical_cone_element (Finset.univ.map ⟨N, hN⟩) z s := by
  have T_r_determine_point : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => embed_zmod_to_algebraic_closure (N v)) = sl3_generators (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [sl3_generators]
  rw [mackey_prime_characteristic, T_r_determine_point _, canonical_cone_element]
  refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((zmod_to_algebraic_closure_injective.comp hN).extend_apply _ _ t).trans (pullback_of_embedding_is_identity z _).symm

omit [NeZero p] in
theorem bilinear_inequality_disjoint_finsets {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).step_mean = 0 ∧ (r v).step_mean = 0 ∧ (q v).step_mean = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (normed_smul_metric_space.norm_from_origin (canonical_cone_element T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • canonical_cone_element T' q v) * normed_smul_metric_space.norm_from_origin (canonical_cone_element T' q s) +
        ∑ t ∈ T', normed_smul_metric_space.inner_product_form (q t) (r v)) -
      normed_smul_metric_space.norm_from_origin (canonical_cone_element T' q s) * (∑ t ∈ T', normed_smul_metric_space.norm_from_origin (q t) - normed_smul_metric_space.norm_from_origin (canonical_cone_element T' q s)) ≤
    normed_smul_metric_space.inner_product_form (canonical_cone_element T (fun v => a v ⊞₂ r v) s) (canonical_cone_element T' q s) := by
  have := energy_inequality_with_auxiliary p W.mass (sl3_generators T) (sl3_generators T') ((Finset.disjoint_map _).2 hd) (by rwa [sl3_generators, Finset.card_map])
    (pullback_via_inverse_embedding a) (pullback_via_inverse_embedding r) (pullback_via_inverse_embedding q) (fun v => h0 _) ξ (by rwa [sl3_generators, Finset.card_map]) (embed_zmod_to_algebraic_closure s)
  simp only [sl3_generators, Finset.sum_map, Embedding.coeFn_mk, pullback_of_embedding_is_identity] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω δ => E δ ω) (kernel_nonzero_3 : α ≠ γ)
include hE

theorem weighted_sum_bilinear_form (w w' : σ × Λ × Fin n → ℝ≥0) : normed_smul_metric_space.inner_product_form (𝒥.comb E w) (𝒥.comb E w') = submodule_x η w w' :=
  𝒥.gram E w w' hE

theorem norm_squared_of_comb_equals_diagonal_bilinear (w : σ × Λ × Fin n → ℝ≥0) : normed_smul_metric_space.norm_from_origin (𝒥.comb E w) ^ 2 = submodule_x η w w := by
  rw [← dist_self_eq_norm_sq, weighted_sum_bilinear_form 𝒥 hE]

theorem comb_weighted_sum_bound (h0 : 0 ≤ eval_option_pl_u η) (h1 : eval_option_pl_u η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    normed_smul_metric_space.norm_from_origin (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (norm_squared_of_comb_equals_diagonal_bilinear 𝒥 hE w ▸ valuation_bound_squared_product h0 h1 w) (by positivity)

include kernel_nonzero_3

theorem comb_eval_decomposition (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.product_over_j l j (E α) (E γ) s = 𝒥.comb (span_single E α γ s) (jac_times_prod α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (span_single E α γ s) ⟨_, inj⟩ (jac_times_prod α γ l j) (single_row_update_preserves_independence hE kernel_nonzero_3 s) fun q hq =>
    swap_pair_eval_other_zero (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![row_add_scaled E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [span_single]
    · simp [span_single, update_of_ne kernel_nonzero_3.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [swap_pair_eval_at_alpha kernel_nonzero_3, zmod_digit_extraction, ite_and]
    · simp [swap_pair_eval_at_gamma kernel_nonzero_3, zmod_digit_extraction, ite_and]

theorem comb_triple_bound (hK : 𝒥.variance_and_distance_property) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (span_single E α γ t) (jac_times_prod α γ l j)
    normed_smul_metric_space.norm_from_origin (canonical_cone_element T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * eval_option_pl_u η -
      2 * T.card * lo η l * (hi_embedding η l - lo η l) + (hi_embedding η l ^ 2 - lo η l ^ 2) ∧
    dist (canonical_cone_element T q s) ((T.card : ℝ≥0) • q s) ^ 2 = hi_embedding η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (pair_independent hE kernel_nonzero_3) (by rwa [Finset.card_map])
  have T_r_determine_point : limit_of_frobenius_twists p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (onepoint_embedding_zmodp_to_k p))
      (fun v => (lo η l).toNNReal • 𝒥.product_over_j l j (E α) (E γ) (invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s) = canonical_cone_element T q s := by
    rw [Finset.map_map]
    refine congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    refine Eq.trans ?_ (pullback_of_embedding_is_identity q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective]
    exact congrArg _ (comb_eval_decomposition 𝒥 hE kernel_nonzero_3 l j t)
  simp only [T_r_determine_point, Finset.card_map, comb_eval_decomposition 𝒥 hE kernel_nonzero_3, mul_smul] at this
  exact this

theorem comb_orthogonality_vanishing_row_ops_weighted_comb_2 (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ distance_p1X_2L α γ R l m)
    (r_nonneg : distance_p1X_2L α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    normed_smul_metric_space.inner_product_form (𝒥.comb (span_single E α γ t) (jac_times_prod α γ l j)) (𝒥.comb (span_single E α γ v) R) = submodule_x η (jac_times_prod α γ l j) R := by
  rw [comb_invariant_under_swap hE kernel_nonzero_3 𝒥 h fun l m => difference_operator_nonneg_iff.1 (hR l m),
    comb_swap_symmetry hE kernel_nonzero_3 𝒥 h fun l' m => difference_operator_nonneg_iff.1 (by rw [difference_operator_on_swap_pair kernel_nonzero_3]; positivity),
    weighted_sum_bilinear_form 𝒥 (swap_pairing_independence hE kernel_nonzero_3 h), swap_pair_symmetry, bilinear_form_swap_difference, r_nonneg, zero_mul, sub_zero]

omit hE kernel_nonzero_3 in
private theorem algebraic_inequality_chain_row_ops_weighted_comb {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (h_g_bound : G ≤ k' * q)
    (term_ssveny : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left h_g_bound hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem comb_disjoint_sets_bound (hK : 𝒥.variance_and_distance_property) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ hi_embedding η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ distance_p1X_2L α γ R l m)
    (r_nonneg : distance_p1X_2L α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • jac_times_prod α γ l j
    let h := canonical_cone_element T (fun v => 𝒥.comb (span_single E α γ v) (c • P + R)) s
    T.card * submodule_x η (c • P) (c • P + R) - c * (lo η l * (hi_embedding η l - lo η l)) -
      (T.card * (2 * (lo η l * (hi_embedding η l - lo η l)) + √(hi_embedding η l ^ 2 - lo η l ^ 2) * √(submodule_x η P P)) +
        normed_smul_metric_space.norm_from_origin h * √(hi_embedding η l ^ 2 - lo η l ^ 2)) / T'.card ≤ normed_smul_metric_space.inner_product_form h (𝒥.comb (span_single E α γ s) (c • P)) := by
  intro P h
  have hL := single_row_update_preserves_independence hE kernel_nonzero_3
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (span_single E α γ t) P with hq
  have combinatorial_variance_and_discrepancy := fun t => comb_triple_bound 𝒥 hE kernel_nonzero_3 hK l j h3 t
  simp only [← 𝒥.construction_scalar_mul _ _ _ (hL _)] at combinatorial_variance_and_discrepancy
  simp only [𝒥.construction_scalar_mul _ (T'.card : ℝ≥0) _ (hL _)] at combinatorial_variance_and_discrepancy
  have of_target : ∀ t, dist (canonical_cone_element T' q t) ((T'.card : ℝ≥0) • q t) = √(hi_embedding η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (combinatorial_variance_and_discrepancy t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, normed_smul_metric_space.norm_from_origin (q t) = √(submodule_x η P P) := fun t => by
    rw [← norm_squared_of_comb_equals_diagonal_bilinear 𝒥 (hL t), Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
  have h_closed_ball_prop : √(submodule_x η P P) ^ 2 = submodule_x η P P := by rw [← size s, norm_squared_of_comb_equals_diagonal_bilinear 𝒥 (hL s)]
  have val : submodule_x η P P = lo η l ^ 2 * (2 * j + 1) * eval_option_pl_u η := by
    rw [bilinear_form_homogeneous_left, bilinear_form_symmetric_row_ops_weighted_comb, bilinear_form_homogeneous_left, bilinear_form_swap_self_value kernel_nonzero_3, hlo]
    ring
  have test := bilinear_inequality_disjoint_finsets hd h3 (fun v => c • q v) (fun v => 𝒥.comb (span_single E α γ v) R) q
    (fun v => ⟨𝒥.construction_scalar_mul _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have pair_from_finset : (fun v => c • q v ⊞₂ 𝒥.comb (span_single E α γ v) R) = fun v => 𝒥.comb (span_single E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.construction_additive _ _ _ (hL v), 𝒥.construction_scalar_mul _ _ _ (hL v)]
  have local_contribution : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • canonical_cone_element T' q v) =
      c / T'.card * √(hi_embedding η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, dist_comm, of_target]
    rfl
  have lower_step_map : ∀ v ∈ T, ∑ t ∈ T', normed_smul_metric_space.inner_product_form (q t) (𝒥.comb (span_single E α γ v) R) = T'.card * submodule_x η P R := by
    intro v boolean_component_weight
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, bilinear_form_homogeneous_left, ← comb_orthogonality_vanishing_row_ops_weighted_comb_2 𝒥 hE kernel_nonzero_3 l j hR r_nonneg (hd.forall_ne_finset boolean_component_weight ht), ← bregman_smul_left,
      ← 𝒥.construction_scalar_mul _ _ _ (hL t)]
  have back : normed_smul_metric_space.inner_product_form h (canonical_cone_element T' q s) ≤
      T'.card * normed_smul_metric_space.inner_product_form h (q s) + normed_smul_metric_space.norm_from_origin h * √(hi_embedding η l ^ 2 - lo η l ^ 2) := by
    have := bregman_one_sided_lipschitz h (canonical_cone_element T' q s) ((T'.card : ℝ≥0) • q s)
    rw [of_target, bregman_smul_right, NNReal.coe_natCast] at this
    linarith
  rw [pair_from_finset, Finset.sum_congr rfl fun v boolean_component_weight => by rw [local_contribution v, lower_step_map v boolean_component_weight]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : normed_smul_metric_space.norm_from_origin (canonical_cone_element T' q s) ≤ T'.card * √(submodule_x η P P) := by simpa [size] using norm_of_weighted_mean_bounded_by_sum T' q s
  have := algebraic_inequality_chain_row_ops_weighted_comb (A := lo η l * (hi_embedding η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 h) bound
    (by rw [(combinatorial_variance_and_discrepancy s).1, h_closed_ball_prop, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.construction_scalar_mul _ _ _ (hL s), bregman_smul_right, bilinear_form_homogeneous_left, bilinear_form_symmetric_row_ops_weighted_comb, bilinear_form_additive_left, bilinear_form_homogeneous_left,
    bilinear_form_symmetric_row_ops_weighted_comb R]
  rwa [h_closed_ball_prop] at this

theorem comb_main_bound (hK : 𝒥.variance_and_distance_property) (hη : 0 < η) (eta_bound : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ hi_embedding η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ distance_p1X_2L α γ R l m)
    (r_nonneg : distance_p1X_2L α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • jac_times_prod α γ l j
    let h := canonical_cone_element T (fun v => 𝒥.comb (span_single E α γ v) (c • P + R)) s
    T.card * submodule_x η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * eval_option_pl_u η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.norm_from_origin h * L) / p ≤ normed_smul_metric_space.inner_product_form h (𝒥.comb (span_single E α γ s) (c • P)) := by
  intro P h
  have h0 := lo_positive_row_ops_weighted_comb eta_bound hl.1
  have h1 := lo_le_upper_bound hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := norm_nonneg_normed_cone_structure_2 h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.construction_scalar_mul _ _ _ (single_row_update_preserves_independence hE kernel_nonzero_3 s), bregman_smul_right, bilinear_form_homogeneous_left]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have sup_icIci_family : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (comb_disjoint_sets_bound 𝒥 hE kernel_nonzero_3 hK l j h0 h1 hc0 hc hR r_nonneg disjoint_compl_right (by omega) s)
  have deg : lo η l * (hi_embedding η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * eval_option_pl_u η) :=
    (mul_le_mul_of_nonneg_left (gap_bounded_by_product hη eta_bound hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (hi_embedding η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(hi_embedding η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(submodule_x η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (valuation_bound_squared_product (sqrt_two_pow_j_inv_nonneg hη eta_bound) (le_one_row_ops_weighted_comb_2 hη eta_bound) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (swap_vector_total_mass_bound l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (hi_embedding η l - lo η l)) + √(hi_embedding η l ^ 2 - lo η l ^ 2) * √(submodule_x η P P)) +
      normed_smul_metric_space.norm_from_origin h * √(hi_embedding η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.norm_from_origin h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + normed_smul_metric_space.norm_from_origin h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.norm_from_origin h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.norm_from_origin h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + normed_smul_metric_space.norm_from_origin h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left sup_icIci_family num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
