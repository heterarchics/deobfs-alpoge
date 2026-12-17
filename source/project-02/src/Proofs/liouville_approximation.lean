module

public import Proofs.liouville_approximation_embedding
public import Proofs.liouville_rational_map_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → euclidean_plane} {e : augmented_label → Λ}

open Classical in
noncomputable def valid_edge_pairs_finset (e : augmented_label → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ non_diagonal_pair_condition e z.1 z.2}

theorem liouville_separated_pairs_mem_iff {p q : Λ} : (p, q) ∈ valid_edge_pairs_finset e ↔ p ≠ q ∧ non_diagonal_pair_condition e p q := by simp [valid_edge_pairs_finset]

theorem edge_pairs_nonempty (he : ∀ l, pos (e l) = four_point_embedding l) : (valid_edge_pairs_finset e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), liouville_separated_pairs_mem_iff.2 ⟨fun h => ?_, encoded_pairs_satisfy_non_diagonal he _ _⟩⟩
  simpa using encoding_map_injective_liouville_approximation_embedding ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem liouville_main_theorem (he : ∀ l, pos (e l) = four_point_embedding l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (homogeneous_scaling_identity : ∀ f : valuation_class_entropy_decomposition_determinant_2 Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ valid_edge_pairs_finset e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id) + ρ i * s ≤ f.val (mk_valuation_data_entropy_decomposition_determinant b id))
    (h : ∀ f : valuation_class_entropy_decomposition_determinant_2 Λ, f.universal_approximation_implies_ordering → (∀ p q, non_diagonal_pair_condition e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id) + ρ i ≤ f.val (mk_valuation_data_entropy_decomposition_determinant b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (mk_valuation_data_entropy_decomposition_determinant x id) + f.val (mk_valuation_data_entropy_decomposition_determinant b id)) :
    subexponential_approximation growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2 (push e (tensor_balance_indicator Q)) (add_params x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine subexponential_approximation.subspace_approximation_bound (hx.1.add_params hb.1) (mul_ne_zero_2 hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (valuation_bounded_by_log_card_times_sum f e Q).trans ?_
  obtain ⟨s, hs, hd, complex_sign_to_zmod2⟩ := homogeneous_scaling_identity f
  have hd' : ∀ p q, non_diagonal_pair_condition e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.d_self_eq_zero, dist_self, mul_zero]
    · exact hd (p, q) (liouville_separated_pairs_mem_iff.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (sum_of_distances_bounded_by_32s he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.nonneg_order_subring (mk_valuation_data_entropy_decomposition_determinant x id), f.nonneg_order_subring (mk_valuation_data_entropy_decomposition_determinant b id)]
  have h1 := h (f.loc_scale s⁻¹ (inv_nonneg.2 hs.le)) (valuation_class_entropy_decomposition_determinant_2.cell_lifting_data.loc_scale hf _ _)
    (fun p q hpq => by rw [valuation_class_entropy_decomposition_determinant_2.scaling_d, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [valuation_class_entropy_decomposition_determinant_2.scaling_val, valuation_class_entropy_decomposition_determinant_2.scaling_val, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (complex_sign_to_zmod2 i hi)
      field_simp
  simp only [valuation_class_entropy_decomposition_determinant_2.scaling_val, valuation_class_entropy_decomposition_determinant_2.scaling_d, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem exists_integer_near_log {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem beta_re_strictly_interior {ι : Type} [Fintype ι] (l : ι → valuation_data_entropy_decomposition_determinant_3 euclidean_plane) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).log_card_sum) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).log_card_sum := fun i => (l i).has_bound.nonneg_order_subring
  have hS : 0 ≤ ∑ i, (l i).log_card_sum := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).log_card_sum + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).log_card_sum + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).log_card_sum + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem liouville_approximation_main (F : Flat) (hF : F.universal_approximation_implies_ordering) (hF' : F.diophantine_approximation_main_4) {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → euclidean_plane) (e : augmented_label → Λ) (π : euclidean_plane → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = four_point_embedding l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : valuation_data_entropy_decomposition_determinant_3 euclidean_plane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.log_card_sum ≤ N →
        (∀ G : Flat, G.universal_approximation_implies_ordering → G.diophantine_approximation_main_4 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          subexponential_approximation growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2 (push e (tensor_balance_indicator (Fin w))) (add_params (power_2 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (mk_valuation_data_entropy_decomposition_determinant b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', small_scaling_factor, scaling_factor_prop⟩ := beta_re_strictly_interior l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := liouville_main_trichotomy F l hl hκ' scaling_factor_prop
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := liouville_existence_of_approximate_embedding hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => integral_scalar_existence (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : valuation_class_entropy_decomposition_determinant_2 Λ) i, f.val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id) = f.val (mk_valuation_data_entropy_decomposition_determinant (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have ell_i0_ne_zero : ℓ i₀ ≠ 0 := push_nonzero (smul_ne_zero (hq' i₀) h₀) _
  have val_is_zero : ∀ f : valuation_class_entropy_decomposition_determinant_2 Λ, f.val (mk_valuation_data_entropy_decomposition_determinant (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.main_conclusion_from_eleven_hypotheses_integral_section_main _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, h_approx_13⟩ := liouville_main_existence_liouville_approximation_embedding_2 (A := fun i _ => ∀ v, (l i).X v) (E := valid_edge_pairs_finset e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.reindex_T pos) (edge_pairs_nonempty he)
    (fun z hz => dist_pos.2 (hpos.ne (liouville_separated_pairs_mem_iff.1 hz).1)) (fun z _ => by rw [valuation_class_entropy_decomposition_determinant_2.map_d_valuation, F.dist_eq_2])
    (fun i => (hint i).push _) ell_i0_ne_zero
  obtain ⟨ϱ, h_kernel_cond⟩ := exists_nat_gt (2 * c / κ)
  have rho_pos_3 : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) h_kernel_cond
  rw [div_lt_iff₀ hκ] at h_kernel_cond
  set M := ∑ i, (F.reindex_T pos).val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id)
  have hM : ∀ i, (F.reindex_T pos).val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.reindex_T pos).val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id)) (fun i _ => valuation_class_entropy_decomposition_determinant_2.nonneg_order_subring _ _) (mem_univ i)
  have omega1_relation : 0 ≤ M := (valuation_class_entropy_decomposition_determinant_2.nonneg_order_subring _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 rho_pos_3, by linarith,
    fun x N v hx hx0 hy hN h_alpha_coord_eq frame_derivative_formula => ?_⟩
  have valuation_bound_submodule_2 : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_integer_near_log (mul_pos height_of_finite_family_nonneg valuation_bound_submodule_2)
  have h_nonneg_product_4 : 0 ≤ 2 * κ' * N := by positivity
  have h_weight_cond_2 : v ≤ N := by
    have := F.val_bound_by_distance_to_point (x.has_bound.mono h_alpha_coord_eq) 0 zero_le_one fun u => by simpa [F.dist_eq_2] using hy u
    linarith [frame_derivative_formula F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, h_is_unit_7, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le valuation_bound_submodule_2.le (by linarith), fun _ => max_le⟩
  have rho_u_le_rho_n : ϱ * u ≤ ϱ * N := by gcongr
  have h_nonneg_product_11 : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have h_sq_norm_le : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le omega1_relation]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.reindex_T pos).val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (valuation_class_entropy_decomposition_determinant_2.nonneg_order_subring _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, corollary_Q, hY, hbz, h_norm_bound_3, homogeneous_scaling_identity⟩ := h_approx_13 a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine liouville_main_theorem he _ ⟨(hx.push _).power_2 _, tensor_power_nonzero_in_good_family (push_nonzero hx0 _) _⟩ ⟨hb, corollary_Q⟩ ℓ a _ homogeneous_scaling_identity
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (mk_valuation_data_entropy_decomposition_determinant x.T (π ∘ x.y)) := f.nonneg_order_subring _
    have h_nonneg_val : 0 ≤ ϱ * f.val (mk_valuation_data_entropy_decomposition_determinant x.T (π ∘ x.y)) := by positivity
    have nonvanishing_log_representation := Real.log_natCast_nonneg w
    have h_sum_bounded := mul_le_mul_of_nonneg_right (sum_of_distances_bounded_by_32s (s := 1) he f zero_le_one (by simpa using hd)) nonvanishing_log_representation
    have hgauge := hfb i₀ ell_i0_ne_zero
    rw [val_is_zero, val_is_zero] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy h_alpha_coord_eq frame_derivative_formula f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h nonvanishing_log_representation]
    ·
      have h' : (F.reindex_T pos).val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id) + δ / 4 ≤ f.val (mk_valuation_data_entropy_decomposition_determinant (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, valuation_class_entropy_decomposition_determinant_2.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) rho_pos_3.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv rho_pos_3.le
    have h3 := mul_le_mul_of_nonneg_left small_scaling_factor (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (mk_valuation_data_entropy_decomposition_determinant b pos) ≤ 32 * Real.log w - ϱ * u + c := h_norm_bound_3
    linarith

end Liouville

end entropy_decomposition_determinant
