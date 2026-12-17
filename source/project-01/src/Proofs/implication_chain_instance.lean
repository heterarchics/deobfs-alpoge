module
public import Proofs.mv_poly_norm_bound
public import Proofs.derivation_bilinear_map

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open bounded_height_framework_2.V.adelic_transcendence_setup bounded_height_framework_2.V.height_bound_roth_theorem.norm_boundedness_and_linear_algebra bounded_height_framework_2.V.height_bound_roth_theorem.recurrence_cost_and_monotonicity Submodule
open Fintype (card)

theorem implication_chain_two_instance : norm_boundedness_and_linear_algebra := by
  intro log_height_bound_10 hCS hR hL 𝒢 a X L κ μ _ _ f g v
  dsimp only
  intro h_val_compat_3 hU hg ratio_le_sum_cross hinv hg1 hsurj hinj
  classical
  set W := Submodule.span 𝒢.K (Set.range v) with h_span_2
  have hsa : 𝒢.s ≤ a := h_val_compat_3.1
  have h_a_le_l : a ≤ L := h_val_compat_3.2.1
  have hX : 2 ≤ X := h_val_compat_3.2.2.1
  have hX1 : 1 ≤ X := by omega
  obtain ⟨i₀, hi₀⟩ := hg1
  have imaginary_part_inequality : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨i₀⟩
    have := hU.1
    omega
  have h_pow_le_pow_11 : 20 ≤ threshold_power a 2 := by
    unfold threshold_power
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 1000 ≤ 1000 * (a + 1)) 2)
  have h_c_sq_bound : 20 * threshold_power a 2 ≤ threshold_power a 4 := by
    rw [show 4 = 2 + 2 from rfl, tower_add_split]
    exact Nat.mul_le_mul_right _ h_pow_le_pow_11
  have h_cost_bound_4 : threshold_power a 1 ≤ threshold_power a 2 := function_monotone_in_k a (by norm_num)
  have h_cost_monotone : threshold_power a 0 ≤ threshold_power a 2 := function_monotone_in_k a (by norm_num)
  have mono : ∀ {L₁ L₂ : ℕ} {x : 𝒢.K}, L₁ ≤ L₂ → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ x → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₂ x :=
    fun h hx => germ_monotone_in_L hX1 le_rfl h hx
  have hmul : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ x → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ y →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L₁ + threshold_power a 1) (x * y) := fun h => size_bound_mul hR hsa h hX imaginary_part_inequality
  have hsub : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ x → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ y →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L₁ + threshold_power a 1) (x - y) := fun h => size_bound_sub hR hsa h hX imaginary_part_inequality
  have hsum : ∀ {L₁ : ℕ} (t : κ → 𝒢.K), a ≤ L₁ → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L₁ (t i)) →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L₁ + threshold_power a 1) (∑ i, t i) := fun t h ht => germ_sum_extension hR hsa h hX hU.1 t ht
  have fderiv_of_smooth_map_differentiable : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) {x : 𝒢.K}, (∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (d (𝒢.T j))) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L x →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (d x) := fun d x hd hx =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 x d (germ_monotone h_val_compat_3 le_rfl (by omega)) hx hd
  have valuation_subring_cond : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 1) (f i)⁻¹ := fun i =>
    ((hR ℚ 𝒢 a X L).2.2.2.2.1 (f i) (germ_monotone h_val_compat_3 le_rfl (by omega)) (hU.2 i).1).2
  have expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ j, d (𝒢.T j) • 𝒢.D j := (hR ℚ 𝒢 a X L).2.2.1
  have h_indep_embedding : 𝒢.independent_pair_structure X L 𝒢.D := germ_derivation_independent_embedding hR 𝒢 hX
  have hq : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (d (f i)) →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 2 * threshold_power a 2) (d (f i) / f i) := fun d i h => by
    rw [div_eq_mul_inv]
    exact mono (by omega) (hmul (by omega) h (mono (by omega) (valuation_subring_cond i)))
  have h_derivation_valuation_2 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (d (f i))) →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 4 * threshold_power a 2) (log_deriv_pairing f g d) := fun d h =>
    mono (by omega) (hsum (L₁ := L + 3 * threshold_power a 2) _ (by omega) fun i =>
      mono (by omega) (hmul (L₁ := L + 2 * threshold_power a 2) (by omega) (mono (by omega) (hg i)) (hq d i (h i))))
  have h_deriv_bound_3 : ∀ d d' : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (d (f i))) →
      (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (d (g i))) → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (d' (f i))) →
      (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (d' (g i))) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 5 * threshold_power a 2) (commutator_pairing f g d d') :=
    fun d d' bilinear_form_action_on_basis main_theorem_assembly_3 h_diff_at_8 h_c_bound_4 =>
    mono (by omega) (hsum (L₁ := L + 4 * threshold_power a 2) _ (by omega) fun i =>
      mono (by omega) (hsub (L₁ := L + 3 * threshold_power a 2) (by omega)
        (mono (by omega) (hmul (L₁ := L + 2 * threshold_power a 2) (by omega) (mono (by omega) (h_c_bound_4 i)) (hq d i (bilinear_form_action_on_basis i))))
        (mono (by omega) (hmul (L₁ := L + 2 * threshold_power a 2) (by omega) (mono (by omega) (main_theorem_assembly_3 i)) (hq d' i (h_diff_at_8 i))))))
  have hDf : ∀ j i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (𝒢.D j (f i)) := fun j i => fderiv_of_smooth_map_differentiable _ (h_indep_embedding.2 j) (hU.2 i).1
  have h_valuation_bound_5 : ∀ j i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (𝒢.D j (g i)) := fun j i => fderiv_of_smooth_map_differentiable _ (h_indep_embedding.2 j) (hg i)
  have hvf : ∀ b i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (v b (f i)) := fun b i => fderiv_of_smooth_map_differentiable _ (ratio_le_sum_cross.2 b) (hU.2 i).1
  have injective_power_product : ∀ b i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (v b (g i)) := fun b i => fderiv_of_smooth_map_differentiable _ (ratio_le_sum_cross.2 b) (hg i)
  obtain ⟨nu, u, component_weight_2, h_weight_bound_18⟩ := ((hL ℚ 𝒢 a X L (germ_monotone h_val_compat_3 le_rfl (by omega))).2.2 μ v ratio_le_sum_cross).2.2 Empty
    (fun m => m.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with h_eval_3
  have h_eval_in_a_3 : ∀ j, 𝒢.D j ∈ Submodule.span 𝒢.K (Set.range V) := fun j => (h_weight_bound_18 (𝒢.D j)).2 fun m => m.elim
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (h_eval_in_a_3 j)
  have h_valuation_conditions_4 : ∀ j x, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 2 * threshold_power a 2) (cf j x) := fun j x => by
    have h := ((hL ℚ 𝒢 a X (L + threshold_power a 2) (germ_monotone h_val_compat_3 (by omega) (by omega))).2.2 _ V component_weight_2).2.1 (cf j)
      (fun i => by rw [hcf j]; exact mono (by omega) (h_indep_embedding.2 j i)) x
    exact mono (by omega) h
  obtain ⟨orbit_boundedness, hBD⟩ : ∃ orbit_boundedness : Fin 𝒢.s → μ → 𝒢.K, ∀ j b, orbit_boundedness j b = commutator_pairing f g (𝒢.D j) (v b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_submodule_expr, h_fin_map_exists⟩ : ∃ h_submodule_expr : Fin nu → Fin 𝒢.s → 𝒢.K, ∀ k j, h_submodule_expr k j = cf j (.inr k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨log_deriv_fn, log_deriv_witness⟩ : ∃ log_deriv_fn : Fin 𝒢.s → 𝒢.K, ∀ j, log_deriv_fn j = log_deriv_pairing f g (𝒢.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨coeff_map_3, h_witness_127⟩ : ∃ coeff_map_3 : μ × μ → Fin 𝒢.s → 𝒢.K, ∀ p j,
      coeff_map_3 p j = orbit_boundedness j p.1 * log_deriv_pairing f g (v p.2) - orbit_boundedness j p.2 * log_deriv_pairing f g (v p.1) := ⟨_, fun _ _ => rfl⟩
  have h_w_bound_4 : ∀ k j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 7 * threshold_power a 2) (h_submodule_expr k j) := fun k j => by
    rw [h_fin_map_exists]; exact mono (by omega) (h_valuation_conditions_4 j _)
  have valuation_geometric_cond : ∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 7 * threshold_power a 2) (log_deriv_fn j) := fun j => by
    rw [log_deriv_witness]; exact mono (by omega) (h_derivation_valuation_2 _ (hDf j))
  have h_twenty_over_r_lt_a : ∀ p j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 7 * threshold_power a 2) (coeff_map_3 p j) := fun p j => by
    have hB : ∀ b, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 5 * threshold_power a 2) (orbit_boundedness j b) := fun b => by
      rw [hBD]; exact h_deriv_bound_3 _ _ (hDf j) (h_valuation_bound_5 j) (hvf b) (injective_power_product b)
    rw [h_witness_127]
    exact mono (by omega) (hsub (L₁ := L + 6 * threshold_power a 2) (by omega)
      (mono (by omega) (hmul (L₁ := L + 5 * threshold_power a 2) (by omega) (hB _) (mono (by omega) (h_derivation_valuation_2 _ (hvf p.2)))))
      (mono (by omega) (hmul (L₁ := L + 5 * threshold_power a 2) (by omega) (hB _) (mono (by omega) (h_derivation_valuation_2 _ (hvf p.1))))))
  have h_derivation_expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ x, (∑ j, cf j x * d (𝒢.T j)) • V x := fun d => by
    conv_lhs => rw [expand d]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have replace_form_fixed : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ W ↔ ∀ k, ∑ j, h_submodule_expr k j * d (𝒢.T j) = 0 := by
    intro d
    simp only [h_fin_map_exists]
    constructor
    · intro hW k
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (𝒢.T j)) - Sum.elim e 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← h_derivation_expand d, Fintype.sum_sum_type]
        simp [h_eval_3, he]
      have := Fintype.linearIndependent_iff.1 component_weight_2.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [h_derivation_expand d, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) ?_
      simp [h]
  have h_log_deriv_3 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, log_deriv_pairing f g d = ∑ j, log_deriv_fn j * d (𝒢.T j) := by
    intro d
    conv_lhs => rw [expand d]
    rw [← derivation_bilinear_unfold, map_sum]
    simp only [map_smul, derivation_bilinear_unfold, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [log_deriv_witness, mul_comm]
  have wronskian_derivation_2 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) b, derivation_bilinear_map f g d (v b) = ∑ j, orbit_boundedness j b * d (𝒢.T j) := by
    intro d b
    conv_lhs => rw [expand d]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, symm_lie_bracket_wronskian, hBD, mul_comm]
  have log_deriv_linear : ∀ e : μ → 𝒢.K, log_deriv_pairing f g (∑ b, e b • v b) = ∑ b, e b * log_deriv_pairing f g (v b) := fun e => by
    rw [← derivation_bilinear_unfold, map_sum]
    simp only [map_smul, derivation_bilinear_unfold, smul_eq_mul]
  obtain ⟨w₀, h_surj_preimage, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have h_log_deriv_eq_one : log_deriv_pairing f g w₀ = 1 := by
    simp only [log_deriv_pairing, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ b, log_deriv_pairing f g (v b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 h_surj_preimage
    rw [← he, log_deriv_linear] at h_log_deriv_eq_one
    simp [hcon] at h_log_deriv_eq_one
  have ha₀' : composed_pairing_map f g (v a₀) ≠ 0 := by rwa [derivation_bilinear_unfold]
  obtain ⟨H, hH⟩ : ∃ H, H = W ⊓ LinearMap.ker (composed_pairing_map f g) := ⟨_, rfl⟩
  have aeval_vanishes_2 : H = span 𝒢.K (Set.range v) ⊓ LinearMap.ker (composed_pairing_map f g) := hH
  have h_log_deriv_zero : ∀ d ∈ H, log_deriv_pairing f g d = 0 := fun d hd => by
    rw [hH] at hd
    simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd).2
  have h_char_eq : ∀ d, d ∈ H ↔ (∀ k, ∑ j, h_submodule_expr k j * d (𝒢.T j) = 0) ∧ ∑ j, log_deriv_fn j * d (𝒢.T j) = 0 := fun d => by
    rw [hH, Submodule.mem_inf, LinearMap.mem_ker, derivation_bilinear_unfold, replace_form_fixed, h_log_deriv_3]
  have sum_g_t_eq : ∀ d b b', ∑ j, coeff_map_3 (b, b') j * d (𝒢.T j) =
      derivation_bilinear_map f g d (v b) * log_deriv_pairing f g (v b') - derivation_bilinear_map f g d (v b') * log_deriv_pairing f g (v b) := by
    intro d b b'
    rw [wronskian_derivation_2 d b, wronskian_derivation_2 d b', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h_witness_127]; ring
  have valuation_ring_char : ∀ d, (d ∈ H ∧ ∀ x ∈ H, derivation_bilinear_map f g d x = 0) ↔
      ((∀ k, ∑ j, h_submodule_expr k j * d (𝒢.T j) = 0) ∧ ∑ j, log_deriv_fn j * d (𝒢.T j) = 0) ∧
        ∀ p, ∑ j, coeff_map_3 p j * d (𝒢.T j) = 0 := by
    intro d
    have hk := ker_orthogonality_pairwise (derivation_bilinear_map f g) (composed_pairing_map f g) v ha₀' d
    rw [← aeval_vanishes_2] at hk
    simp only [derivation_bilinear_unfold] at hk
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨(h_char_eq d).1 hd, fun p => by rw [sum_g_t_eq]; exact hk.1 h p.1 p.2⟩
    · rintro ⟨hd, h⟩
      exact ⟨(h_char_eq d).2 hd, hk.2 fun b b' => by rw [← sum_g_t_eq]; exact h (b, b')⟩
  obtain ⟨nR, constant_times_variable, h_bound_exists, span_eq_2⟩ := ((hL ℚ 𝒢 a X (L + 7 * threshold_power a 2)
    (germ_monotone h_val_compat_3 (by omega) (by omega))).2.2 (Fin 0) (fun x => x.elim0)
    ⟨linearIndependent_empty_type, fun x => x.elim0⟩).2.2 ((Fin nu ⊕ Unit) ⊕ (μ × μ))
    (Sum.elim (Sum.elim h_submodule_expr fun _ => log_deriv_fn) coeff_map_3)
    (by rintro ((k | _) | p) i; exacts [h_w_bound_4 k i, valuation_geometric_cond i, h_twenty_over_r_lt_a p i]) (fun _ x => x.elim0)
  have support_subset_2 : ∀ d, d ∈ span 𝒢.K (Set.range constant_times_variable) ↔ d ∈ H ∧ ∀ x ∈ H, derivation_bilinear_map f g d x = 0 := by
    have hr : Set.range (Sum.elim (fun x : Fin 0 => x.elim0) constant_times_variable) = Set.range constant_times_variable := by
      rw [Set.Sum.elim_range]
      simp
    intro d
    rw [← hr, span_eq_2, valuation_ring_char]
    constructor
    · intro h
      exact ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ((k | _) | p)
      exacts [h1 k, h2, h3 p]
  have h_u_in_r : 𝒢.independent_pair_structure X (L + 8 * threshold_power a 2) constant_times_variable := by
    have := derivation_family_reindex h_bound_exists Sum.inr Sum.inr_injective
    exact ⟨this.1, fun x i => mono (by omega) (this.2 x i)⟩
  have h_mem_span_6 : ∀ x, constant_times_variable x ∈ H := fun x => ((support_subset_2 _).1 (subset_span ⟨x, rfl⟩)).1
  obtain ⟨indexed_case, w, h_case_bound, h_cost⟩ := ((hL ℚ 𝒢 a X (L + 8 * threshold_power a 2)
    (germ_monotone h_val_compat_3 (by omega) (by omega))).2.2 _ constant_times_variable h_u_in_r).2.2 (Fin nu ⊕ Unit) (Sum.elim h_submodule_expr fun _ => log_deriv_fn)
    (by rintro (k | _) i; exacts [mono (by omega) (h_w_bound_4 k i), mono (by omega) (valuation_geometric_cond i)])
    (by
      intro m x
      have := (h_char_eq (constant_times_variable x)).1 (h_mem_span_6 x)
      rcases m with k | _
      exacts [this.1 k, this.2])
  have span_range_eq_h : span 𝒢.K (Set.range (Sum.elim constant_times_variable w)) = H := by
    ext d
    rw [h_cost, h_char_eq]
    constructor
    · intro hm
      exact ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · rintro ⟨h1, h2⟩ (k | _)
      exacts [h1 k, h2]
  have h_mem_span_8 : ∀ x, Sum.elim constant_times_variable w x ∈ H := fun x => span_range_eq_h ▸ subset_span ⟨x, rfl⟩
  have existence_of_differentiable_determinant_function : ∀ x, composed_pairing_map f g (Sum.elim constant_times_variable w x) = 0 := fun x => by
    rw [derivation_bilinear_unfold]; exact h_log_deriv_zero _ (h_mem_span_8 x)
  have lin_indep_witness := linear_independent_extend (composed_pairing_map f g) (Sum.elim (Sum.elim constant_times_variable w) fun _ : Unit => v a₀)
    h_case_bound.1 existence_of_differentiable_determinant_function ha₀'
  have h_li := span_full_eq_submodule (composed_pairing_map f g) W (Sum.elim (Sum.elim constant_times_variable w) fun _ : Unit => v a₀)
    (span_range_eq_h.trans hH) (subset_span ⟨a₀, rfl⟩ : v a₀ ∈ span 𝒢.K (Set.range v)) ha₀'
  obtain ⟨r₀, c₀, b₀, hr₀, hc₀, h_bound_59, h_condition, coefficient_bound, tower_degree_bound, h_bound_57, h_last_cond_4, last_component_2⟩ :=
    hCS 𝒢.K κ W f g hinv ⟨i₀, hi₀⟩ hsurj hinj
  have h_mem_ideal : span 𝒢.K (Set.range (b₀ ∘ Sum.inl)) = H := by
    rw [span_inl_eq_span_inter_ker (composed_pairing_map f g) b₀ (fun x => by rw [derivation_bilinear_unfold]; exact tower_degree_bound x)
      (by rwa [derivation_bilinear_unfold]), h_condition, hH]
  have pairing_eq_wronskian : ∀ x y, x ∈ H → y ∈ H → log_deriv_pairing f g ⁅x, y⁆ = derivation_bilinear_map f g x y := fun x y hx hy => by
    rw [symm_lie_bracket_wronskian]
    exact log_height_bound_10 𝒢.K κ f g x y (h_log_deriv_zero x hx) (h_log_deriv_zero y hy)
  have inl_mem_span : ∀ y, b₀ (.inl y) ∈ H := fun y => h_mem_ideal ▸ subset_span ⟨y, rfl⟩
  have wronskian_zero : ∀ x y, derivation_bilinear_map f g (b₀ (.inl (.inl x))) (b₀ (.inl y)) = 0 := fun x y =>
    (pairing_eq_wronskian _ _ (inl_mem_span _) (inl_mem_span _)).symm.trans (h_last_cond_4 x y)
  have h_det_eq_9 : (Matrix.of fun c c' => derivation_bilinear_map f g (b₀ (.inl (.inr c))) (b₀ (.inl (.inr c')))).det ≠ 0 := by
    convert last_component_2 using 2
    ext c c'
    exact (pairing_eq_wronskian _ _ (inl_mem_span _) (inl_mem_span _)).symm
  have h_span_eq_4 : span 𝒢.K (Set.range constant_times_variable) = span 𝒢.K (Set.range ((b₀ ∘ Sum.inl) ∘ Sum.inl)) := by
    ext d
    rw [span_inl_orthogonal_complement (derivation_bilinear_map f g) (b₀ ∘ Sum.inl) wronskian_zero h_det_eq_9 d, h_mem_ideal, support_subset_2]
  have lin_indep_inl : LinearIndependent 𝒢.K (b₀ ∘ Sum.inl) := h_bound_59.comp _ Sum.inl_injective
  have linear_indep_comp : LinearIndependent 𝒢.K ((b₀ ∘ Sum.inl) ∘ Sum.inl) := lin_indep_inl.comp _ Sum.inl_injective
  have hnR : nR = r₀ := by
    have h1 := finrank_span_eq_card h_u_in_r.1
    rw [h_span_eq_4, finrank_span_eq_card linear_indep_comp] at h1
    simpa using h1.symm
  have cost_bound_scaled : nR + indexed_case = r₀ + c₀ := by
    have h1 := finrank_span_eq_card h_case_bound.1
    rw [span_range_eq_h, ← h_mem_ideal, finrank_span_eq_card lin_indep_inl] at h1
    simpa using h1.symm
  refine ⟨nR, indexed_case, Sum.elim (Sum.elim constant_times_variable w) fun _ => v a₀, ⟨lin_indep_witness, ?_⟩, h_li,
    ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ha₀, ?_, ?_⟩⟩
  · rintro ((x | x) | _) i
    · exact mono (by omega) (h_case_bound.2 (.inl x) i)
    · exact mono (by omega) (h_case_bound.2 (.inr x) i)
    · exact mono (by omega) (ratio_le_sum_cross.2 a₀ i)
  · rw [h_li]
    exact hinv
  · show lie_subalgebra_adelic_transcendence_setup (span 𝒢.K (Set.range constant_times_variable))
    rw [h_span_eq_4]
    exact coefficient_bound
  · intro x
    exact h_log_deriv_zero _ (h_mem_span_8 x)
  · intro x y
    show log_deriv_pairing f g ⁅constant_times_variable x, Sum.elim constant_times_variable w y⁆ = 0
    rw [pairing_eq_wronskian _ _ (h_mem_span_6 x) (h_mem_span_8 y)]
    exact ((support_subset_2 _).1 (subset_span ⟨x, rfl⟩)).2 _ (h_mem_span_8 y)
  · have key := complement_det_nonzero (derivation_bilinear_map f g) (Sum.elim constant_times_variable w) h_case_bound.1
      (fun d => by rw [Sum.elim_comp_inl, span_range_eq_h, support_subset_2]) fun x _ y _ => antisymm_lie_bracket_wronskian f g x y
    convert key using 2
    ext c c'
    exact pairing_eq_wronskian _ _ (h_mem_span_8 (.inr c)) (h_mem_span_8 (.inr c'))

end bounded_height_framework_2.V.height_bound_roth_theorem
