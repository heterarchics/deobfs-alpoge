module

public import Proofs.liouville_embedding_trichotomy
public import Proofs.liouville_valuation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → euclidean_plane} {e : augmented_label → Λ}

open Classical in
noncomputable def valid_edge_pairs_finset (e : augmented_label → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ non_diagonal_pair_condition e z.1 z.2}

theorem mem_relation_iff {p q : Λ} : (p, q) ∈ valid_edge_pairs_finset e ↔ p ≠ q ∧ non_diagonal_pair_condition e p q := by
  simp [valid_edge_pairs_finset]

theorem relation_nonempty (he : ∀ l, pos (e l) = four_point_embedding l) : (valid_edge_pairs_finset e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_relation_iff.2 ⟨fun h => ?_, edge_relation_preserved_under_embedding he true true⟩⟩
  have := four_point_embedding_injective_liouville_approximation_embedding ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp at this

theorem liouville_transfer_main (he : ∀ l, pos (e l) = four_point_embedding l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (homogeneous_scaling_identity : ∀ f : valuation_class_entropy_decomposition_determinant_3 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ valid_edge_pairs_finset e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (mk_problem_instance (ℓ i) id) + ρ i * s ≤ f.val (mk_problem_instance b id))
    (h : ∀ f : valuation_class_entropy_decomposition_determinant_3 Λ, f.universal_approximation_implies_ordering → (∀ p q, non_diagonal_pair_condition e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (mk_problem_instance (ℓ i) id) + ρ i ≤ f.val (mk_problem_instance b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (mk_problem_instance x id) +
          f.val (mk_problem_instance b id)) :
    sign_type_approximation_property growth_class_entropy_decomposition_determinant_3.growth_class_universal_entropy_decomposition_determinant_3 (push e (tensor_balance_indicator Q)) (of_product x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine sign_type_approximation_property.val_inequality_implies_integral (hx.1.of_product hb.1) (mul_ne_zero_2 hx.2 hb.2) fun f hf => ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (valuation_bound_by_edge_sum_times_log f e Q).trans ?_
  obtain ⟨s, hs, hd, boolean_component_weight⟩ := homogeneous_scaling_identity f
  have hd' : ∀ p q, non_diagonal_pair_condition e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    rcases eq_or_ne p q with rfl | kernel_nonzero_2
    · simp [f.distance_self_zero_cone_color_count]
    · exact hd (p, q) (mem_relation_iff.2 ⟨kernel_nonzero_2, hpq⟩)
  have hL : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [sum_of_edge_distances_bounded he f le_rfl hd', f.s_nonneg (mk_problem_instance x id), f.s_nonneg (mk_problem_instance b id)]
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs
  have key := h _ (hf.scaling _ hsi)
    (fun p q hpq => by rw [valuation_class_entropy_decomposition_determinant_3.smul_d_apply, inv_mul_le_iff₀ hs0]; exact hd' p q hpq)
    fun i hi => by
      simp only [valuation_class_entropy_decomposition_determinant_3.smul_val_apply]
      linarith [mul_le_mul_of_nonneg_left (boolean_component_weight i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [valuation_class_entropy_decomposition_determinant_3.smul_d_apply, valuation_class_entropy_decomposition_determinant_3.smul_val_apply, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

theorem log_integer_approximation_liouville_approximation_embedding {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 :=
    by
  have h1 : 1 < Real.exp y := by simpa using Real.exp_lt_exp.2 hy
  have hc := Nat.le_ceil (Real.exp y)
  have hc' : (⌈Real.exp y⌉₊ : ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos y).le
  have hw : 0 < (⌈Real.exp y⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp y⌉₊, ?_, (Real.le_log_iff_exp_le hw).2 hc, ?_⟩
  · have : (1 : ℝ) < ⌈Real.exp y⌉₊ := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · rw [Real.log_le_iff_le_exp hw, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]

theorem exists_small_kappa_prime {ι : Type} [Fintype ι] (l : ι → valuation_data_entropy_decomposition_determinant_3 euclidean_plane) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 <
    κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).log_cardinality) ≤ δ := by
  have hn : ∀ i, 0 ≤ (l i).log_cardinality := fun i => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).log_cardinality + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hn i]
  obtain ⟨m, hm0, hm1, exponential_inverse_for_level_two⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ κ / 4 ∧ m * (4 * (∑ i, (l i).log_cardinality + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  refine ⟨m, hm0, by linarith, fun i => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) hm0.le]

theorem flat_lower_bound_construction (F : Flat) (hF : F.universal_approximation_implies_ordering) (hF' : F.diophantine_approximation_main_4) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (l : ι → valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l
        i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) (π : euclidean_plane → Λ) (ϱ :
        ℕ) (B : ℝ),
      (∀ l, pos (e l) = four_point_embedding l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.log_cardinality ≤ N
          →
        (∀ G : Flat, G.universal_approximation_implies_ordering → G.diophantine_approximation_main_4 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          sign_type_approximation_property growth_class_entropy_decomposition_determinant_3.growth_class_universal_entropy_decomposition_determinant_3 (push e (tensor_balance_indicator (Fin w))) (of_product (power_2 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (mk_problem_instance b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', small_scaling_factor, scaling_factor_prop⟩ := exists_small_kappa_prime l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := liouville_trichotomy F l hl hκ' scaling_factor_prop
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := liouville_embedding_existence hκ'
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, integral_step, nonneg_l, h_split_eval_ne_zero⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : valuation_class_entropy_decomposition_determinant_3 Λ) i, G.val (mk_problem_instance (ℓ i) id) = G.val (mk_problem_instance (l i).T (π ∘ (l i).y)) := by
    choose q hq h_q_exists_3 using fun i => exists_positive_scalar_integral (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
    refine ⟨fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i => (h_q_exists_3 i).push _,
      fun i hi => push_nonzero_2 (smul_ne_zero (hq' i) hi) _, fun G i => ?_⟩
    rw [G.push', Function.id_comp, G.smul (hq' i)]
  have h_reindex_val_eq : ∀ i, (F.preimage_2 pos).val (mk_problem_instance (ℓ i) id) = F.val (mk_problem_instance (l i).T (pos ∘ π ∘ (l i).y)) :=
    fun i => h_split_eval_ne_zero _ i
  obtain ⟨c, hc, h_approx_18⟩ := liouville_main_existence_liouville_approximation_embedding_3 (F.preimage_2 pos)
    (relation_nonempty he) (len := fun z => dist (pos z.1) (pos z.2))
    (fun z hz => dist_pos.2 (hpos.ne (mem_relation_iff.1 hz).1))
    (fun z _ => by rw [valuation_class_entropy_decomposition_determinant_3.pullback_distance_simp, F.dist_eq_3])
    integral_step (nonneg_l i₀ h₀)
  obtain ⟨ϱ, h_kernel_cond⟩ := exists_nat_gt (2 * c / κ)
  have rho_pos_3 : (0 : ℝ) < ϱ := (div_nonneg (by linarith) hκ.le).trans_lt h_kernel_cond
  have h_two_c_lt_rho_kappa : 2 * c < ϱ * κ := (div_lt_iff₀ hκ).1 h_kernel_cond
  obtain ⟨M, adjoin_le_sup⟩ := Finite.exists_le fun i => F.val (mk_problem_instance (l i).T (pos ∘ π ∘ (l i).y))
  have omega1_relation : 0 ≤ M := (F.s_nonneg _).trans (adjoin_le_sup i₀)
  set α : ℝ := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have h_ratio_nonneg_2 : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have height_of_finite_family_nonneg : 0 < t := by rw [ht]; linarith [mul_nonneg hα0 omega1_relation]
  have h_alg_map_in_e : 0 ≤ c * (32 * (t + 1) + α + 1) := mul_nonneg hc (by linarith)
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ,
    ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1), he,
    fun p hp => (hπ p hp).1.trans (by linarith), by exact_mod_cast rho_pos_3, by linarith, ?_⟩
  intro x N v hxI hx0 hxy hN h_alpha_coord_eq boolean_component_weight
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_weight_cond : v ≤ N := (boolean_component_weight F hF hF' fun i => by linarith).trans <| by
    simpa using F.all_close_to_point_valuation_bound (x.has_bound.mono h_alpha_coord_eq) 0 zero_le_one fun u => by
      rw [F.dist_eq_3, dist_zero_left]; exact hxy u
  obtain ⟨w, exists_lift_with_decomposition, hwl, hwu⟩ := log_integer_approximation_liouville_approximation_embedding (mul_pos height_of_finite_family_nonneg (by linarith : 0 < N))
  have applied_result : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]; ring
  have h_sq_norm_le : (ϱ : ℝ) * N ≤ γ * Real.log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ Real.log w := by
      linarith [mul_nonneg (mul_nonneg hα0 omega1_relation) valuation_bound_submodule_2, mul_nonneg rho_pos_3.le valuation_bound_submodule_2]
    linarith [(div_le_iff₀ hγ).1 h1]
  set u := max 0 (v - 2 * κ' * N) with hu
  have hu1 : v - 2 * κ' * N ≤ u := hu ▸ le_max_right _ _
  have rho_u_le_rho_n : (ϱ : ℝ) * u ≤ ϱ * N :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le valuation_bound_submodule_2 (by linarith [mul_nonneg hκ'.le valuation_bound_submodule_2])) rho_pos_3.le
  obtain ⟨a, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hδ).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hα]; ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * Real.log w - ϱ * u with hΓ
  obtain ⟨Y, _, b, h_b_in_ideal, corollary_Q, h_abs_le_2, hbz, hbF, hbs⟩ := h_approx_18 a Γ fun i => by
    rw [h_reindex_val_eq]
    linarith [mul_le_mul main_implication_one_holds_number_theoretic_transfer (adjoin_le_sup i) (F.s_nonneg _) (mul_nonneg hα0 valuation_bound_submodule_2),
      div_nonneg (mul_nonneg rho_pos_3.le valuation_bound_submodule_2) hγ.le,
      mul_nonneg (mul_nonneg hα0 omega1_relation) valuation_bound_submodule_2, mul_nonneg rho_pos_3.le valuation_bound_submodule_2]
  have hB : c * (Γ + a + 1) ≤ (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg rho_pos_3.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) height_of_finite_family_nonneg.le) valuation_bound_submodule_2]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  refine ⟨w, Y, inferInstance, b, exists_lift_with_decomposition, h_b_in_ideal, liouville_transfer_main he (Fin w)
    ⟨(hxI.push _).power_2 _, tensor_power_nonzero (push_nonzero_2 hx0 _) _⟩ ⟨h_b_in_ideal, corollary_Q⟩ ℓ a
    _ hbs fun f hf hd h_bound_trans => ?_, h_abs_le_2.trans hB, fun z => (hbz z).trans (Real.exp_le_exp.2 hB),
    by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) valuation_bound_submodule_2,
      mul_nonneg h_alg_map_in_e valuation_bound_submodule_2], ?_⟩
  · rw [Fintype.card_fin, f.pow, f.push', Function.id_comp]
    have hax := sum_of_edge_distances_bounded he f zero_le_one (by simpa using hd)
    have hb := h_bound_trans i₀ (nonneg_l i₀ h₀)
    rw [h_reindex_val_eq, F.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u v => by rw [Subsingleton.elim u v]] at hb
    have hx := mul_nonneg rho_pos_3.le (f.s_nonneg (mk_problem_instance x.T (π ∘ x.y)))
    have h_entropy_bound_4 : Γ ≤ f.val (mk_problem_instance b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.s_nonneg (mk_problem_instance (ℓ i₀) id))]
    rcases hcases Λ pos e π he hπ x N v hxy h_alpha_coord_eq boolean_component_weight f hf hd with h1 | ⟨i, hi⟩ | h3
    · linarith [mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg w)]
    · have hTi : (l i).T ≠ 0 := fun h => by rw [h, f.zero, F.zero] at hi; linarith
      have hi' := h_bound_trans i (nonneg_l i hTi)
      rw [h_split_eval_ne_zero, h_reindex_val_eq] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
    · linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.s_nonneg _) h3 : u ≤ _) rho_pos_3.le,
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
  · rw [valuation_class_entropy_decomposition_determinant_3.map_val_valuation, Function.comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 rho_pos_3.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : κ' ≤ κ / 4) rho_pos_3.le) valuation_bound_submodule_2,
      le_mul_of_one_le_right (mul_nonneg rho_pos_3.le hκ.le) hN]

end Liouville

end entropy_decomposition_determinant
