module

public import Proofs.box_lift_integral_sums
public import Proofs.modular_approximation_bounds
public import Proofs.entropy_density_lifting_bounds
public import Proofs.cone_algebra_closure
public import Proofs.error_bound_adjustment

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.measure_shift_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.matrix_word_data

private theorem outer_measure_monotone_outer_measure_and_shift_bounds {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem outer_measure_subadditive_outer_measure_and_shift_bounds (A B : product_finite_type → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B := by
  unfold probability_x
  exact measureReal_union_le _ _

private theorem independent_projection_outer_measure_and_shift_bounds {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : product_finite_type → ∀ α, ZMod (q α)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (α : τ) : uniform_random_variable fun o => Z o α := by
  have hb : uniform_fiber_cardinality (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    surjective_add_hom_is_measurable _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact one_point_weighted_sum_probabilistic_independence_bounds.comp hb

private theorem outer_measure_finite_set_bound {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : gl_index_type.probability_x P ≤ (s.card : ℝ) / n := by
  classical
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem decay_bound_inequality {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    sqrt_three_tau_power_plus_tau_h (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have omega1_relation : 0 < M := by linarith
  unfold sqrt_three_tau_power_plus_tau_h
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul omega1_relation.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have eval_rename_sum_inr_eq_aeval_map : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one omega1_relation]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have bounded_rational_projection_from_linear_map : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [bounded_rational_projection_from_linear_map]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem shift_collision_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Pl h_pl_type : Type} (e : root_continuity_and_factorization Pl h_pl_type σ) (π : Pl) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo π) ≤ Q (e.up π)) {B : product_finite_type → Box Q} (hB : uniform_random_variable B) :
    probability_x (fun o => ((e.rel_update u (B o) (e.up π)).val : ℤ) ≠
      ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) ≤ K⁻¹ := by
  classical
  have h_det_is_unit_2 : uniform_random_variable fun o => B o (e.up π) := independent_projection_outer_measure_and_shift_bounds hB _
  have q_le_u : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) ≤ K⁻¹ := by
    push_cast
    have log_bound_8 : (u.natAbs : ℝ) * Q (e.lo π) * K ≤ Q (e.up π) := by
      calc (u.natAbs : ℝ) * Q (e.lo π) * K ≤ H * Q (e.lo π) * K := by gcongr
        _ = H * K * Q (e.lo π) := by ring
        _ ≤ Q (e.up π) := hQ
    rw [div_le_iff₀ q_le_u]
    have := mul_le_mul_of_nonneg_right log_bound_8 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up π) ≤ (Z (e.up π)).val + m * Q (e.lo π)) →
        ((e.rel_update (m : ℤ) Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by
      intro Z one_point_weighted_sum_probabilistic_independence_bounds
      rw [not_le] at one_point_weighted_sum_probabilistic_independence_bounds
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have h_deriv_on_ratfunc : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up π)).val + m * (Z (e.lo π)).val < Q (e.up π) := by linarith
      rw [e.box_translation_upper_bound_shift]
      have hc : Z (e.up π) + ((((m : ℤ) * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val + m * (Z (e.lo π)).val : ℕ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ probability_x (fun o => Q (e.up π) ≤ (B o (e.up π)).val + m * Q (e.lo π)) :=
          outer_measure_monotone_outer_measure_and_shift_bounds (fun o h => by by_contra h'; exact h (key _ h'))
      _ = gl_index_type.probability_x (fun y : ZMod (Q (e.up π)) => Q (e.up π) ≤ y.val + m * Q (e.lo π)) :=
          independent_family_measure.probability_of_preimage h_det_is_unit_2 (fun y => Q (e.up π) ≤ y.val + m * Q (e.lo π))
      _ ≤ ((Finset.Ico (Q (e.up π) - m * Q (e.lo π)) (Q (e.up π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          outer_measure_finite_set_bound _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up π)).val < m * Q (e.lo π)) →
        ((e.rel_update u Z (e.up π)).val : ℤ) = ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
      intro Z one_point_weighted_sum_probabilistic_independence_bounds
      rw [not_lt] at one_point_weighted_sum_probabilistic_independence_bounds
      have hxl : (Z (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
      have h_deriv_on_ratfunc : m * (Z (e.lo π)).val ≤ m * Q (e.lo π) := Nat.mul_le_mul_left _ hxl.le
      have fr_implies_property : (Z (e.up π)).val < Q (e.up π) := ZMod.val_lt _
      rw [e.box_translation_upper_bound_shift]
      have hc : Z (e.up π) + (((u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) =
          (((((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) : ℤ)) : ZMod (Q (e.up π))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo π)).val : ℕ) : ℤ) ≤ ((Z (e.up π)).val : ℤ) := by exact_mod_cast h_deriv_on_ratfunc.trans one_point_weighted_sum_probabilistic_independence_bounds
        push_cast at this
        linarith
      have hhi : ((Z (e.up π)).val : ℤ) + u * ((Z (e.lo π)).val : ℤ) < (Q (e.up π) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo π)).val : ℤ) := by positivity
        have h2 : ((Z (e.up π)).val : ℤ) < (Q (e.up π) : ℤ) := by exact_mod_cast fr_implies_property
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have h_mu_bound_2 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ probability_x (fun o => (B o (e.up π)).val < m * Q (e.lo π)) :=
          outer_measure_monotone_outer_measure_and_shift_bounds (fun o h => by by_contra h'; exact h (key _ h'))
      _ = gl_index_type.probability_x (fun y : ZMod (Q (e.up π)) => y.val < m * Q (e.lo π)) :=
          independent_family_measure.probability_of_preimage h_det_is_unit_2 (fun y => y.val < m * Q (e.lo π))
      _ ≤ ((Finset.range (m * Q (e.lo π))).card : ℝ) / (Q (e.up π) : ℕ) :=
          outer_measure_finite_set_bound _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo π) : ℕ) : ℝ) / (Q (e.up π) : ℕ) := by
          rw [Finset.card_range, h_mu_bound_2]
      _ ≤ K⁻¹ := hfin

theorem componentwise_measurable_measure_shift_bounds {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : product_finite_type → ∀ α, ZMod (q α)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (α : τ) : uniform_random_variable fun o => Z o α :=
  independent_projection_outer_measure_and_shift_bounds one_point_weighted_sum_probabilistic_independence_bounds α

variable {Pl h_pl_type σ : Type}

theorem shifted_box_measurable [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (u : ℤ) {B : product_finite_type → Box Q} (hB : uniform_random_variable B) (α : σ) : uniform_random_variable fun o => e.rel_update u (B o) α :=
  independent_projection_outer_measure_and_shift_bounds (matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) B hB) α

theorem not_witness_lo (e : root_continuity_and_factorization Pl h_pl_type σ) (π : Pl) : ¬ e.is_up (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem not_witness_inr (e : root_continuity_and_factorization Pl h_pl_type σ) (j : h_pl_type) : ¬ e.is_up (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem shift_zmod_formula {m : ℕ} [NeZero m] (e : root_continuity_and_factorization Pl h_pl_type σ) (u : ℤ) (X : σ → ZMod m) (π : Pl) :
    e.rel_update (q := fun _ => m) u X (e.up π) = X (e.up π) + (u : ZMod m) * X (e.lo π) := by
  rw [e.box_translation_upper_bound_shift]
  push_cast
  simp

theorem shift_approximation_and_measurable [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (hu : (|u| : ℝ) ≤ H)
    (hQ : ∀ π, H * K * Q (e.lo π) ≤ Q (e.up π)) {B : product_finite_type → Box Q} (hB : uniform_random_variable B) {E : σ → product_finite_type → ZMod m}
    (hE : valid_modular_assignment τ E (fun α => lift_vec_to_O fun o => B o α)) :
    uniform_random_variable (fun o α => e.rel_update (q := fun _ => m) u (fun β => E β o) α) ∧
      ∀ α, probability_x (fun o => e.rel_update (q := fun _ => m) u (fun β => E β o) α ≠
        slice_by_fixed_q m (lift_vec_to_O fun o => e.rel_update u (B o) α) o) ≤ 2 * τ + K⁻¹ := by
  classical
  refine ⟨matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality (q := fun _ => m) u) (fun o β => E β o) hE.1,
    fun α => ?_⟩
  have hK' : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
  by_cases bound_monotone_exponent : e.is_up α
  · obtain ⟨π, rfl⟩ := bound_monotone_exponent
    calc _ ≤ probability_x (fun o => (E (e.up π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.up π)) o ∨
              E (e.lo π) o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => B o (e.lo π)) o) ∨
              ((e.rel_update u (B o) (e.up π)).val : ℤ) ≠
                ((B o (e.up π)).val : ℤ) + u * ((B o (e.lo π)).val : ℤ)) := by
          refine outer_measure_monotone_outer_measure_and_shift_bounds fun o h => ?_
          by_contra hn
          simp only [not_or, not_not] at hn
          obtain ⟨⟨h1, h2⟩, h3⟩ := hn
          apply h
          rw [shift_zmod_formula]
          simp only [slice_by_fixed_q, lift_vec_to_O] at h1 h2 ⊢
          rw [h1, h2, h3]
          push_cast
          ring
      _ ≤ (τ + τ) + K⁻¹ :=
          (outer_measure_subadditive_outer_measure_and_shift_bounds _ _).trans (add_le_add ((outer_measure_subadditive_outer_measure_and_shift_bounds _ _).trans (add_le_add (hE.2 _) (hE.2 _)))
            (shift_collision_bound e π hK hu (hQ π) hB))
      _ = 2 * τ + K⁻¹ := by ring
  · have h1 : ∀ o, e.rel_update (q := fun _ => m) u (fun β => E β o) α = E α o := fun o =>
      e.box_translation_fixes_unconstrained u _ α bound_monotone_exponent
    have h2 : (fun o => e.rel_update u (B o) α) = fun o => B o α :=
      funext fun o => e.box_translation_fixes_unconstrained u _ α bound_monotone_exponent
    simp only [h1, h2]
    linarith [hE.2 α]

theorem finset_sum_distance_triangle_inequality {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

section Flat

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {𝒦 : Set W.M.F}

theorem measure_sum_type_decomp (h : convex_hull_like_set 𝒦) {A C : Type} [Fintype A] [Fintype C] (g : A ⊕ C → W.M.F)
    (hg : ∀ x, g x ∈ 𝒦) :
    span_of_finset_pairwise Finset.univ g = span_of_finset_pairwise Finset.univ (fun a => g (Sum.inl a)) ⊞₂ span_of_finset_pairwise Finset.univ (fun c => g (Sum.inr c)) := by
  classical
  have hU : (Finset.univ : Finset (A ⊕ C)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : A ↪ A ⊕ C))
      (Finset.univ.map (Function.Embedding.inr : C ↪ A ⊕ C)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, hc⟩ := hx'
    exact Sum.inr_ne_inl hc
  rw [hU, additive_combinatorics_sieve.Cone.sub_4.cone_finset_sum_union h hd (fun x _ => hg x),
    convex_finset_sum_and_digit_independence.sum_embedding_map h _ (fun x _ => hg _), convex_finset_sum_and_digit_independence.sum_embedding_map h _ (fun x _ => hg _)]
  rfl

theorem measure_fin2_convolution (h : convex_hull_like_set 𝒦) (u : Fin 2 → W.M.F) (hu : ∀ i, u i ∈ 𝒦) :
    span_of_finset_pairwise Finset.univ u = u 0 ⊞₂ u 1 := by
  have hU : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [hU, additive_combinatorics_sieve.Cone.sub_4.cone_finset_sum_insert h (by decide) (fun i _ => hu i)]
  congr 1
  unfold span_of_finset_pairwise
  simp

theorem measure_sigma_type_decomp (h : convex_hull_like_set 𝒦) {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) (f : σ → W.M.F) (hf : ∀ α, f α ∈ 𝒦) :
    span_of_finset_pairwise Finset.univ f =
      span_of_finset_pairwise Finset.univ (Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i)))) := by
  classical
  have h1 : span_of_finset_pairwise Finset.univ f = span_of_finset_pairwise Finset.univ (fun x => f (e x)) := by
    rw [← Finset.map_univ_equiv e, convex_finset_sum_and_digit_independence.sum_embedding_map h e.toEmbedding (fun i _ => hf _)]
    rfl
  have hmem : ∀ x, Sum.elim (fun π => f (e.up π) ⊞₂ f (e.lo π)) (fun i => f (e (Sum.inr i))) x ∈ 𝒦 := by
    intro x
    cases x with
    | inl π => exact h.box _ (hf _) _ (hf _)
    | inr i => exact hf _
  rw [h1, measure_sum_type_decomp h _ (fun x => hf _), measure_sum_type_decomp h _ hmem]
  congr 1
  rw [← Finset.univ_product_univ, additive_combinatorics_sieve.Cone.sub_4.cone_finset_sum_product h _ _ (fun q => hf _)]
  refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun π _ => ?_
  rw [measure_fin2_convolution h _ (fun i => hf _)]
  rfl

end Flat

end spectral_character_approximation.global_zeta_properties.measure_shift_bounds
