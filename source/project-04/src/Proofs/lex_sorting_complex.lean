import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology Equiv

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {d : ℕ}

private def lex_pair_of_complex (y : complex_vector_main_multivariable_approximation d) (i : Fin d) : ℝ ×ₗ ℝ := toLex ((y i).re, (y i).im)

private def objective_function (y : complex_vector_main_multivariable_approximation d) : Perm (Fin d) := (Tuple.sort (lex_pair_of_complex y))⁻¹

private theorem lex_lt_iff_re_im (y y' : complex_vector_main_multivariable_approximation d) (i j : Fin d) :
    lex_pair_of_complex y i < lex_pair_of_complex y' j ↔ (y i).re < (y' j).re ∨ (y i).re = (y' j).re ∧ (y i).im < (y' j).im :=
  Prod.Lex.toLex_lt_toLex

private theorem lex_pair_injective {y : complex_vector_main_multivariable_approximation d} (hy : Function.Injective y) :
    Function.Injective (lex_pair_of_complex y) := by
  intro i j h
  apply hy
  simp only [lex_pair_of_complex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private theorem sorting_perm_preserves_order {y : complex_vector_main_multivariable_approximation d} (hy : Function.Injective y) (i j : Fin d) :
    objective_function y i < objective_function y j ↔ lex_pair_of_complex y i < lex_pair_of_complex y j := by
  have hm : StrictMono (lex_pair_of_complex y ∘ Tuple.sort (lex_pair_of_complex y)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((lex_pair_injective hy).comp (Tuple.sort _).injective)
  have h := hm.lt_iff_lt (a := objective_function y i) (b := objective_function y j)
  simp only [Function.comp_apply, objective_function, Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private def approximates_shimura_valuation_approximation (y y' : complex_vector_main_multivariable_approximation d) : Prop :=
  ∀ i j, ((y i).re < (y j).re → (y' i).re < (y' j).re) ∧ ((y i).im < (y j).im → (y' i).im < (y' j).im)

private theorem order_preserving_nearby (y : complex_vector_main_multivariable_approximation d) : ∀ᶠ y' in 𝓝 y, approximates_shimura_valuation_approximation y y' := by
  unfold approximates_shimura_valuation_approximation
  simp only [eventually_all]
  intro i j
  have hasFDeriv_re_of_hasDerivAt : ∀ k, Continuous fun y' : complex_vector_main_multivariable_approximation d => (y' k).re := fun k =>
    Complex.continuous_re.comp (continuous_apply k)
  have hasFDeriv_im_of_hasDerivAt : ∀ k, Continuous fun y' : complex_vector_main_multivariable_approximation d => (y' k).im := fun k =>
    Complex.continuous_im.comp (continuous_apply k)
  refine Eventually.and ?_ ?_
  · by_cases h : (y i).re < (y j).re
    · filter_upwards [(hasFDeriv_re_of_hasDerivAt i).continuousAt.eventually_lt (hasFDeriv_re_of_hasDerivAt j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (y i).im < (y j).im
    · filter_upwards [(hasFDeriv_im_of_hasDerivAt i).continuousAt.eventually_lt (hasFDeriv_im_of_hasDerivAt j).continuousAt h] with y' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem rotated_complex_real_part (φ : ℝ) (w : ℂ) :
    (Complex.exp (-φ * Complex.I) * w).re = w.re * Real.cos φ + w.im * Real.sin φ := by
  rw [show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
  ring

private theorem separating_hyperplane_strict {S : Finset (Fin d)} {y : complex_vector_main_multivariable_approximation d} {φ : ℝ} (h : separates_points_by_algebra_maps S y φ) {i j : Fin d}
    (hi : i ∈ S) (hj : j ∉ S) : 0 < (y j - y i).re * Real.cos φ + (y j - y i).im * Real.sin φ := by
  have := h i hi j hj
  rwa [rotated_complex_real_part] at this

private theorem sin_sign_by_floor_parity (φ : ℝ) :
    (Even ⌊φ / Real.pi⌋ → 0 ≤ Real.sin φ) ∧ (¬Even ⌊φ / Real.pi⌋ → Real.sin φ ≤ 0) := by
  set k := ⌊φ / Real.pi⌋
  have hk : (k : ℝ) * Real.pi ≤ φ := by
    have := Int.floor_le (φ / Real.pi)
    rwa [le_div_iff₀ Real.pi_pos] at this
  have hk' : φ < (k + 1) * Real.pi := by
    have := Int.lt_floor_add_one (φ / Real.pi)
    rwa [div_lt_iff₀ Real.pi_pos] at this
  have s_in_open_unit_ball : Real.sin φ = (-1) ^ k * Real.sin (φ - k * Real.pi) := by
    rw [← Real.sin_add_int_mul_pi, sub_add_cancel]
  have ht : 0 ≤ Real.sin (φ - k * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [s_in_open_unit_ball, he.neg_one_zpow, one_mul]
    exact ht
  · rw [s_in_open_unit_ball, (Int.not_even_iff_odd.mp ho).neg_one_zpow]
    linarith

private theorem real_part_order_at_pi_angle {S : Finset (Fin d)} {y : complex_vector_main_multivariable_approximation d} {k : ℤ} (h : separates_points_by_algebra_maps S y (k * Real.pi))
    {i j : Fin d} (hi : i ∈ S) (hj : j ∉ S) :
    (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re) := by
  have := separating_hyperplane_strict h hi hj
  rw [Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero, Complex.sub_re] at this
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [he.neg_one_zpow] at this
    linarith
  · rw [(Int.not_even_iff_odd.mp ho).neg_one_zpow] at this
    linarith

private theorem lift_one_is_one (B : cohomological_data d) : B.lift 1 = 1 := by
  have h := B.lift_mul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

private theorem lift_composition_coherent {x x' x'' : complex_vector_main_multivariable_approximation d} (hx : Function.Injective x)
    (hx' : Function.Injective x') (hx'' : Function.Injective x'') (h₁ : approximates_shimura_valuation_approximation x x')
    (h₂ : approximates_shimura_valuation_approximation x' x'') : order_reversing_compatible (objective_function x' * (objective_function x)⁻¹) (objective_function x'' * (objective_function x')⁻¹) := by
  intro p q hpq hqp
  obtain ⟨i, rfl⟩ := (objective_function x).surjective p
  obtain ⟨j, rfl⟩ := (objective_function x).surjective q
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply] at hqp ⊢
  rw [sorting_perm_preserves_order hx, lex_lt_iff_re_im] at hpq
  rw [sorting_perm_preserves_order hx', lex_lt_iff_re_im] at hqp
  rw [sorting_perm_preserves_order hx'', lex_lt_iff_re_im]
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ i j).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have hasFDeriv_im_of_hasDerivAt := (h₁ i j).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ j i).1 h')
    · linarith

private def cocycle_lift (B : cohomological_data d) (y y' : {y : complex_vector_main_multivariable_approximation d // Function.Injective y}) : B.G :=
  B.lift (objective_function y'.1 * (objective_function y.1)⁻¹)

private theorem cocycle_is_cocycle (B : cohomological_data d) : cone_ring_condition (cocycle_lift B) := by
  refine ⟨fun x => by simp [cocycle_lift, lift_one_is_one], fun x => ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (order_preserving_nearby x.1)] with x' h₁
  filter_upwards [(continuous_subtype_val.tendsto x').eventually (order_preserving_nearby x'.1)] with x'' h₂
  simp only [cocycle_lift]
  rw [← B.lift_mul _ _ (lift_composition_coherent x.2 x'.2 x''.2 h₁ h₂)]
  congr 1
  group

private def cochain_from_subset (B : cohomological_data d) (P : Finset (Fin d)) (k : ℤ) : B.T :=
  (B.z ^ (k / 2)) (if Even k then B.low P else B.high P)

private theorem z_pow_commutes_with_group_action (B : cohomological_data d) (g : B.G) (n : ℤ) (t : B.T) :
    g • (B.z ^ n) t = (B.z ^ n) (g • t) := by
  have hc : Commute B.z (MulAction.toPerm g) := Equiv.ext fun t => by
    simp [Perm.mul_apply, B.ev_smul_eq_mul_derivations_and_valuations]
  have := congrArg (fun f : Perm B.T => f t) (hc.zpow_left n).eq
  simpa [Perm.mul_apply] using this.symm

private theorem lift_succ_two_eq_z_apply (B : cohomological_data d) (P : Finset (Fin d)) (k : ℤ) :
    cochain_from_subset B P (k + 2) = B.z (cochain_from_subset B P k) := by
  have h₁ : (k + 2) / 2 = 1 + k / 2 := by omega
  have h₂ : Even (k + 2) ↔ Even k := by simp [parity_simps]
  simp only [cochain_from_subset, h₁, h₂, zpow_add, zpow_one, Perm.mul_apply]

private theorem map_embedding_preserves_nonempty_proper {S : Finset (Fin d)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (y : complex_vector_main_multivariable_approximation d) :
    (S.map (objective_function y).toEmbedding).Nonempty ∧ S.map (objective_function y).toEmbedding ≠ Finset.univ := by
  refine ⟨hS.map, fun h => hS' ?_⟩
  ext i
  have := h ▸ Finset.mem_univ (objective_function y i)
  simpa [Finset.mem_map_equiv] using this

private theorem double_map_embedding_collapse (y y' : complex_vector_main_multivariable_approximation d) (S : Finset (Fin d)) :
    (S.map (objective_function y).toEmbedding).map (objective_function y' * (objective_function y)⁻¹).toEmbedding = S.map (objective_function y').toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext i
  simp

private theorem lift_transforms_under_embedding_change (B : cohomological_data d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y y' : complex_vector_main_multivariable_approximation d} (hy : Function.Injective y) (hy' : Function.Injective y')
    (hn : approximates_shimura_valuation_approximation y y') {φ : ℝ} (hsep : separates_points_by_algebra_maps S y φ) :
    cochain_from_subset B (S.map (objective_function y').toEmbedding) ⌊φ / Real.pi⌋ =
      B.lift (objective_function y' * (objective_function y)⁻¹) • cochain_from_subset B (S.map (objective_function y).toEmbedding) ⌊φ / Real.pi⌋ := by
  obtain ⟨hP, hP'⟩ := map_embedding_preserves_nonempty_proper hS hS' y
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := B.cohomological_vanishing _ hP hP'
  simp only [cochain_from_subset, z_pow_commutes_with_group_action]
  congr 1
  split_ifs with he
  · rw [(nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1 _ ?_), double_map_embedding_collapse]
    intro p hp q hq hqp
    obtain ⟨i, rfl⟩ := (objective_function y).surjective p
    obtain ⟨j, rfl⟩ := (objective_function y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [sorting_perm_preserves_order hy, lex_lt_iff_re_im] at hqp
    rw [sorting_perm_preserves_order hy', lex_lt_iff_re_im]
    rcases hqp with h | ⟨h, h'⟩
    · exact Or.inl ((hn j i).1 h)
    · have := separating_hyperplane_strict hsep hp hq
      have hs := (sin_sign_by_floor_parity φ).1 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith
  · rw [(nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.1 _ ?_), double_map_embedding_collapse]
    intro p hp q hq hpq
    obtain ⟨i, rfl⟩ := (objective_function y).surjective p
    obtain ⟨j, rfl⟩ := (objective_function y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [sorting_perm_preserves_order hy, lex_lt_iff_re_im] at hpq
    rw [sorting_perm_preserves_order hy', lex_lt_iff_re_im]
    rcases hpq with h | ⟨h, h'⟩
    · exact Or.inl ((hn i j).1 h)
    · have := separating_hyperplane_strict hsep hp hq
      have hs := (sin_sign_by_floor_parity φ).2 he
      rw [Complex.sub_re, h, sub_self, zero_mul, zero_add, Complex.sub_im] at this
      nlinarith

private theorem lift_ordering_condition_equality (B : cohomological_data d) {S : Finset (Fin d)} (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) {y : complex_vector_main_multivariable_approximation d} (hy : Function.Injective y) {k : ℤ}
    (h : ∀ i ∈ S, ∀ j ∉ S, (Even k → (y i).re < (y j).re) ∧ (¬Even k → (y j).re < (y i).re)) :
    cochain_from_subset B (S.map (objective_function y).toEmbedding) (k - 1) = cochain_from_subset B (S.map (objective_function y).toEmbedding) k := by
  obtain ⟨hP, hP'⟩ := map_embedding_preserves_nonempty_proper hS hS' y
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := B.cohomological_vanishing _ hP hP'
  simp only [cochain_from_subset]
  by_cases he : Even k
  · have ho : ¬Even (k - 1) := by simp [he]
    have hq : (k - 1) / 2 = k / 2 - 1 := by obtain ⟨m, rfl⟩ := he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2.2 ?_, zpow_sub_one, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (objective_function y).surjective p
    obtain ⟨j, rfl⟩ := (objective_function y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [sorting_perm_preserves_order hy, lex_lt_iff_re_im]
    exact Or.inl ((h i hp j hq).1 he)
  · have ho : Even (k - 1) := by simpa [Int.even_sub] using he
    have hq : (k - 1) / 2 = k / 2 := by
      obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.mp he; omega
    simp only [ho, he, ↓reduceIte]
    rw [hq, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2.1 ?_]
    intro p hp q hq
    obtain ⟨i, rfl⟩ := (objective_function y).surjective p
    obtain ⟨j, rfl⟩ := (objective_function y).surjective q
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hp hq
    rw [sorting_perm_preserves_order hy, lex_lt_iff_re_im]
    exact Or.inl ((h i hp j hq).2 he)

private theorem floor_div_pi_locally_constant (φ : ℝ) : ∀ᶠ φ' in 𝓝 φ, ⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
    (⌊φ' / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) := by
  set k := ⌊φ / Real.pi⌋
  have hc : Tendsto (fun φ' : ℝ => φ' / Real.pi) (𝓝 φ) (𝓝 (φ / Real.pi)) :=
    (continuous_id.div_const _).tendsto φ
  have hlo := Int.floor_le (φ / Real.pi)
  have hhi := Int.lt_floor_add_one (φ / Real.pi)
  have h₁ : ∀ᶠ φ' in 𝓝 φ, (k : ℝ) - 1 < φ' / Real.pi := hc.eventually (lt_mem_nhds (by linarith))
  have h₂ : ∀ᶠ φ' in 𝓝 φ, φ' / Real.pi < k + 1 := hc.eventually (gt_mem_nhds hhi)
  by_cases hk : (k : ℝ) < φ / Real.pi
  · filter_upwards [h₂, hc.eventually (lt_mem_nhds hk)] with φ' a b
    left
    rw [Int.floor_eq_iff]
    exact ⟨b.le, a⟩
  · have hr : φ / Real.pi = k := le_antisymm (not_lt.mp hk) hlo
    filter_upwards [h₁, h₂] with φ' a b
    by_cases hk' : (k : ℝ) ≤ φ' / Real.pi
    · left
      rw [Int.floor_eq_iff]
      exact ⟨hk', b⟩
    · right
      refine ⟨?_, ?_⟩
      · rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · rw [div_eq_iff Real.pi_ne_zero] at hr
        exact hr

private theorem floor_div_pi_shift_by_two_pi (φ : ℝ) :
    ⌊(φ + 2 * Real.pi) / Real.pi⌋ = ⌊φ / Real.pi⌋ + 2 := by
  rw [add_div, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, Int.floor_add_ofNat]

theorem kernel_existence_with_equivariance_periodicity : main_existence_statement_order_weight_and_properties := by
  intro d B
  refine ⟨cocycle_lift B, cocycle_is_cocycle B, fun S hS hS' =>
    ⟨fun x => cochain_from_subset B (S.map (objective_function x.1.1).toEmbedding) ⌊x.2 / Real.pi⌋, fun x hx => ?_,
      fun y φ => ?_⟩⟩
  · obtain ⟨⟨y, hy⟩, φ⟩ := x
    have box_extension_bound : ∀ᶠ x' : {y : complex_vector_main_multivariable_approximation d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        approximates_shimura_valuation_approximation y x'.1.1 :=
      ((continuous_subtype_val.comp continuous_fst).tendsto _).eventually (order_preserving_nearby y)
    have hangle : ∀ᶠ x' : {y : complex_vector_main_multivariable_approximation d // Function.Injective y} × ℝ in 𝓝 (⟨y, hy⟩, φ),
        ⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ ∨
          (⌊x'.2 / Real.pi⌋ = ⌊φ / Real.pi⌋ - 1 ∧ φ = ⌊φ / Real.pi⌋ * Real.pi) :=
      Tendsto.eventually (continuous_snd.tendsto ((⟨y, hy⟩, φ) : {y : complex_vector_main_multivariable_approximation d // Function.Injective y} × ℝ))
        (floor_div_pi_locally_constant φ)
    filter_upwards [box_extension_bound, hangle] with x' h₁ h₂
    simp only [cocycle_lift]
    rw [← lift_transforms_under_embedding_change B hS hS' hy x'.1.2 h₁ hx]
    rcases h₂ with h | ⟨h, hφ⟩
    · rw [h]
    · rw [h]
      refine lift_ordering_condition_equality B hS hS' x'.1.2 fun i hi j hj => ?_
      have hs := real_part_order_at_pi_angle (hφ ▸ hx : separates_points_by_algebra_maps S y (⌊φ / Real.pi⌋ * Real.pi)) hi hj
      exact ⟨fun he => (h₁ i j).1 (hs.1 he), fun ho => (h₁ j i).1 (hs.2 ho)⟩
  · simp only
    rw [floor_div_pi_shift_by_two_pi]
    exact lift_succ_two_eq_z_apply B _ _

end bounded_height_framework.height_bound_conjectures_2.Order
