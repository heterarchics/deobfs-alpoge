module

public import Proofs.iterated_sequence_build
public import Proofs.galois_field_decomposition
public import Proofs.exponential_threshold_sequence_2
public import Proofs.index_restriction_decomposition
public import Proofs.busemann_geodesic_convexity
public import Proofs.projection_contraction_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : main_structure_spectral_character_approximation L)

theorem eigenvalue_sum_reindexing {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → quotient_valid_sections L} {n m F : ℕ} {Λ : ℝ}
    (h : E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ) (g : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℕ → ℝ) :
    ∑ a, ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, ∑ l ∈ Finset.range (f a τ j), g (E.galois_action_shift (τ, j)) (E.reverse_step_index j) l =
      ∑ V ∈ E.product_of_G, ∑ k ∈ Finset.range (E.step_count V), ∑ l ∈ Finset.range (E.eval_iterated (sum_family f) V k), g V k l := by
  classical
  have h_sum_pow_bound : ∀ x : (L ≃ₐ[ℚ] L) × ℕ,
      ∑ a, ∑ l ∈ Finset.range (f a x.1 x.2), g (E.galois_action_shift x) (E.reverse_step_index x.2) l =
        ∑ l ∈ Finset.range (sum_family f x.1 x.2), g (E.galois_action_shift x) (E.reverse_step_index x.2) l := by
    intro x
    by_cases h0 : ∀ a, f a x.1 x.2 = 0
    · simp [sum_family, h0]
    · push_neg at h0
      obtain ⟨a₀, ha₀⟩ := h0
      have hz : ∀ b, b ≠ a₀ → f b x.1 x.2 = 0 := fun b hb => (h.disjoint b a₀ hb x.1 x.2).resolve_right ha₀
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [hz b hb]; simp) (by simp)]
      have hs : sum_family f x.1 x.2 = f a₀ x.1 x.2 :=
        Finset.sum_eq_single a₀ (fun b _ hb => hz b hb) (by simp)
      rw [hs]
  have e1 : ∑ a, ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, ∑ l ∈ Finset.range (f a τ j), g (E.galois_action_shift (τ, j)) (E.reverse_step_index j) l =
      ∑ x ∈ Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
        ∑ l ∈ Finset.range (sum_family f x.1 x.2), g (E.galois_action_shift x) (E.reverse_step_index x.2) l := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => h_sum_pow_bound (τ, j)
  rw [e1]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (L ≃ₐ[ℚ] L) × ℕ => (⟨E.galois_action_shift x, E.reverse_step_index x.2⟩ : Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ))
    (fun p : (Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ) => E.iterate_pair p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx2 : x.2 < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    exact ⟨Finset.mem_image_of_mem _ hx, (E.roundtrip_second_and_index_bound x hx2).2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact (E.roundtrip_first_and_second_lt hp.1 hp.2).2
  · intro x hx
    have hx2 : x.2 < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    exact (E.roundtrip_second_and_index_bound x hx2).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨V, k⟩ := p
    obtain ⟨hT, hlt⟩ := E.roundtrip_first_and_second_lt hp.1 hp.2
    have h2 := E.roundtrip_second_and_index_bound (E.iterate_pair V k) hlt
    rw [hT] at h2
    obtain ⟨h_abs_bound_3, h2b⟩ := h2
    have from_membership : k * E.m₁ ≤ V.2 := (Nat.le_div_iff_mul_le (by linarith [E.m_one_ge_one])).1
      (Nat.lt_succ_iff.1 hp.2)
    have transfer_prop_a : E.reverse_step_index (E.iterate_pair V k).2 * E.m₁ ≤ V.2 :=
      (Nat.le_div_iff_mul_le (by linarith [E.m_one_ge_one])).1 (Nat.lt_succ_iff.1 h2b)
    have hsnd := congrArg Prod.snd h_abs_bound_3
    simp only [iterate_pair] at hsnd transfer_prop_a
    have hmul : E.reverse_step_index (V.2 - k * E.m₁) * E.m₁ = k * E.m₁ := by omega
    have hk : E.reverse_step_index (V.2 - k * E.m₁) = k :=
      Nat.eq_of_mul_eq_mul_right (by linarith [E.m_one_ge_one]) hmul
    simp only [iterate_pair, Sigma.mk.injEq, heq_eq_eq]
    exact ⟨hT, hk⟩
  · intro x hx
    have hx2 : x.2 < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    obtain ⟨h1, h2⟩ := E.roundtrip_second_and_index_bound x hx2
    simp only [eval_iterated, if_pos h2, h1]

theorem bounded_multiplicity_implies_counting (g : quotient_valid_sections L) {m q : ℕ} (hg : ∀ τ j, g τ j ≤ m) (h1 : 1 ≤ m) (h2 : m ≤ E.sc.n)
    (h3 : (m : ℝ) ≤ E.Z) (hq : is_admissible_packing E.w E.sc m q) : E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word g) q := ⟨h1, h2, h3, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hg, hq⟩

theorem double_F_counting_implies_F_counting {m F q : ℕ} (h : E.size_condition_diophantine_approximation_main_10_3 m (2 * F) q) : E.good_norm_condition m F q := by
  obtain ⟨h1, h2, h3⟩ := h
  have lo_sq_bound : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_sc_lo_sq : (1 : ℝ) ≤ E.Υ := by exact_mod_cast lo_sq_bound
  have hP : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨?_, ?_, h3⟩
  · have hu : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := pow_le_pow_right₀ h_sc_lo_sq (by norm_num)
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hu hy) h1
    · have : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hy (by positivity)
      linarith
  · calc E.P ^ F * E.Υ ^ 2 ≤ E.P ^ (2 * F) * E.Υ ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hP (by omega)) (Nat.pow_le_pow_right lo_sq_bound (by norm_num))
      _ ≤ q := h2

theorem eigenvalue_count_monotone_in_multiplicity {g g' : quotient_valid_sections L} (h : ∀ τ j, g τ j ≤ g' τ j) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.fiber_sum g V ≤ E.fiber_sum g' V := by
  unfold fiber_sum
  exact Finset.sum_le_sum fun x _ => h x.1 x.2

theorem regulator_vanishing_at_trivial (τ : L ≃ₐ[ℚ] L) (j q : ℕ) [NeZero q] (X : product_finite_type → vec_mod_q E.w.D q) :
    E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ j 0)) q X = 0 := by
  have h0 : E.mk_word (single_embedding_indicator τ j 0) = 0 := by
    funext τ' k μ
    simp [mk_word, single_embedding_indicator]
  rw [h0]
  exact E.ℛ.zero q X

theorem map_zero_is_zero_diophantine_approximation_main_10 : norm_from_origin (0 : E.w.W.M.F) = 0 := dist_self _

theorem bilinear_form_zero_at_zero_diophantine_approximation_main_10 (x : E.S.X) : E.S.b 0 x = 0 := by
  simp only [dense_embedding_data.b, dense_embedding_data.pair_equiv_fin_mul, theory_with_continuous_lub.b, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  exact entropy_decomposition_determinant.katet_metric_space.busemann_constant_path_zero_convex_geometry_busemann_3 _ _

theorem cardinality_bounds_diophantine_approximation_main_10 {ι : Type} [Fintype ι] (κ : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup ≤ E.Z ^ (κ + 2) ∧
      (E.product_of_G.card : ℝ) ≤ E.Z ^ 2 ∧ 0 ≤ E.eta_times_n1_minus_one ∧ E.eta_times_n1_minus_one ≤ 1 := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_extra_35 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    have hc : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
      rw [E.w.card_D_eq_finrank, ← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [hc]
    have hP2 : (2 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (le_trans (by norm_num) E.lower_bound_on_M)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    calc ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := h2
      _ ≤ (E.P : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have h_eta_2 : (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) ≤ E.Z := by
    have hK : (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) ≤ E.g.K := by
      rw [E.frame_K_transformation]
      push_cast
      have : (1 : ℝ) ≤ E.N₁ := by exact_mod_cast (le_trans (by norm_num) E.h_n1_lower_bound)
      nlinarith [(Nat.cast_nonneg E.alg_closure_zmod_p_unitary_approximation_setup : (0 : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup)]
    exact hK.trans E.lower_monotone_in_level
  have hη := E.g.h_eta_pos_4
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Fintype.card ι : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * E.alg_closure_zmod_p_unitary_approximation_setup ≤ E.Z ^ κ * E.Z * E.Z := by
          gcongr
      _ = E.Z ^ (κ + 2) := by ring
  · classical
    calc (E.product_of_G.card : ℝ) ≤ ((Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup : Finset ((L ≃ₐ[ℚ] L) × ℕ)).card : ℝ) := by
          unfold product_of_G
          exact_mod_cast Finset.card_image_le
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup := by
          rw [Finset.card_product, Finset.card_univ, Finset.card_range]; push_cast; ring
      _ ≤ E.Z * E.Z := by gcongr
      _ = E.Z ^ 2 := by ring
  · unfold eta_times_n1_minus_one
    nlinarith
  · unfold eta_times_n1_minus_one
    nlinarith [E.eta_lower_bound]

end spectral_character_approximation.main_structure_spectral_character_approximation

end
