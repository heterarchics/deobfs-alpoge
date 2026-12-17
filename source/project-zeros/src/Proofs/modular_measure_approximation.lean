module

public import Proofs.zmod_gauss_measure_bounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds mixed_radix_combining_and_crt

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem div_mod_unique_2 {D a b x y : ℕ} (hD : 0 < D) (hx : x < D) (hy : y < D)
    (h : a * D + x = b * D + y) : a = b ∧ x = y := by
  have h1 : (a * D + x) / D = (b * D + y) / D := by rw [h]
  have h2 : (a * D + x) % D = (b * D + y) % D := by rw [h]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * D), Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * D), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

theorem mul_add_lt {D m a x : ℕ} (ha : a < m) (hx : x < D) : a * D + x < D * m := by
  have h1 : (a + 1) * D ≤ m * D := Nat.mul_le_mul_right D ha
  nlinarith

theorem zmod_inj_of_lt_modular_arithmetic_and_measure_bounds {n a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem chinese_remainder_lift_congruence {h : ℕ} {D exponent_bound : σ → ℕ} [NeZero h] [∀ α, NeZero (D α)] [∀ α, NeZero (exponent_bound α)]
    [∀ α, NeZero (D α * h ^ 2)] {U : product_finite_type → ∀ α, ZMod (exponent_bound α)} {V₀ : product_finite_type → ∀ _ : σ, ZMod (h ^ 2)}
    {gauge_maps_and_lattice_decompositions : product_finite_type → ∀ _ : σ, ZMod h} {L : product_finite_type → ∀ α, ZMod (D α)} (hG : uniform_random_variable (shifted_pair U (shifted_pair V₀ (shifted_pair gauge_maps_and_lattice_decompositions L)))) :
    uniform_random_variable fun ω α => (((V₀ ω α + (((gauge_maps_and_lattice_decompositions ω α).val : ℕ) : ZMod (h ^ 2))).val * D α + (L ω α).val : ℕ) :
      ZMod (D α * h ^ 2)) := by
  let f : ((∀ α, ZMod (exponent_bound α)) × ((∀ _ : σ, ZMod (h ^ 2)) × ((∀ _ : σ, ZMod h) × (∀ α, ZMod (D α))))) →
      (∀ α, ZMod (D α * h ^ 2)) × ((∀ α, ZMod (exponent_bound α)) × (∀ _ : σ, ZMod h)) := fun p =>
    (fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (h ^ 2))).val * D α + (p.2.2.2 α).val : ℕ) :
      ZMod (D α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, h_shifted_eval⟩ := he
      subst hu h_shifted_eval
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have := zmod_inj_of_lt_modular_arithmetic_and_measure_bounds (mul_add_lt (ZMod.val_lt _) (l α).val_lt)
          (mul_add_lt (ZMod.val_lt _) (l' α).val_lt) e1
        obtain ⟨h1, h2⟩ := div_mod_unique_2 hD (l α).val_lt (l' α).val_lt this
        exact ⟨add_right_cancel (ZMod.val_injective _ h1), ZMod.val_injective _ h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => (key α).1, trivial, funext fun α => (key α).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have := independent_family_measure.indep_fst (independent_family_measure.indep_equiv_map hG (Equiv.ofBijective f hf))
  exact this

theorem val_lt_bound {n : ℕ} [NeZero n] {E : product_finite_type → ZMod n} (hE : uniform_random_variable E) (c : ℕ) :
    probability_x (fun ω => (E ω).val < c) ≤ (c : ℝ) / n := by
  classical
  rw [independent_family_measure.probability_of_preimage hE (fun u => u.val < c), gl_index_type.probability_x, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => u.val < c).card ≤ (Finset.range c).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simpa using hu
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Finset.card_range] at hcard
  have h' : ((Finset.univ.filter fun u : ZMod n => u.val < c).card : ℝ) ≤ c := by exact_mod_cast hcard
  convert h'

theorem measure_large_value_bound {n : ℕ} [NeZero n] {E : product_finite_type → ZMod n} (hE : uniform_random_variable E) (c : ℕ) :
    probability_x (fun ω => n ≤ (E ω).val + c) ≤ (c : ℝ) / n := by
  classical
  rw [independent_family_measure.probability_of_preimage hE (fun u => n ≤ u.val + c), gl_index_type.probability_x, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : (Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card ≤ (Finset.Ico (n - c) n).card := by
    apply Finset.card_le_card_of_injOn (fun u : ZMod n => u.val)
    · intro u hu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨by omega, u.val_lt⟩
    · intro a _ b _ hab
      exact ZMod.val_injective n hab
  rw [Nat.card_Ico] at hcard
  have : n - (n - c) ≤ c := by omega
  have h' : ((Finset.univ.filter fun u : ZMod n => n ≤ u.val + c).card : ℝ) ≤ c := by
    exact_mod_cast hcard.trans this
  convert h'

theorem approximation_error_bound_modular_arithmetic_and_measure_bounds {q exponent_bound N : ℕ} [NeZero q] [NeZero exponent_bound] [NeZero N] {P : ℕ} {τ₁ τ₂ : ℝ}
    {Z X : product_finite_type → ZMod q} {U : product_finite_type → ZMod exponent_bound} {Y : product_finite_type → ZMod N} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (hU : uniform_random_variable U)
    (hX : ∀ ω, X ω = Z ω + (((U ω).val : ℕ) : ZMod q) - ((P * (Y ω).val : ℕ) : ZMod q))
    (h1 : (P : ℝ) * N ≤ τ₁ * exponent_bound) (h2 : (exponent_bound : ℝ) ≤ τ₂ * q) :
    probability_x (fun ω => lift_vec_to_O X ω ≠ lift_vec_to_O Z ω + lift_vec_to_O (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod exponent_bound)) ω) ≤ τ₁ + τ₂ := by
  classical
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have tail_in_u : (0 : ℝ) < exponent_bound := Nat.cast_pos.mpr (NeZero.pos exponent_bound)
  have hA := val_lt_bound hU (P * N)
  have hB := measure_large_value_bound one_point_weighted_sum_probabilistic_independence_bounds exponent_bound
  have hmono : probability_x (fun ω => lift_vec_to_O X ω ≠ lift_vec_to_O Z ω + lift_vec_to_O (fun ω => U ω - ((P * (Y ω).val : ℕ) : ZMod exponent_bound)) ω) ≤
      probability_x (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + exponent_bound) := by
    unfold probability_x
    refine MeasureTheory.measureReal_mono (fun ω ht_result => ?_) (MeasureTheory.measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at ht_result ⊢
    by_contra hc
    push Not at hc
    obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hc
    apply ht_result
    have hy : P * (Y ω).val ≤ (U ω).val := le_trans (Nat.mul_le_mul_left P (Y ω).val_lt.le) hc1
    have h_bound_56 : U ω - ((P * (Y ω).val : ℕ) : ZMod exponent_bound) = (((U ω).val - P * (Y ω).val : ℕ) : ZMod exponent_bound) := by
      rw [Nat.cast_sub hy, ZMod.natCast_zmod_val]
    have h_val_lt_one_5 : (U ω).val - P * (Y ω).val < exponent_bound := lt_of_le_of_lt (Nat.sub_le _ _) (U ω).val_lt
    have h_z_nonzero : (U ω - ((P * (Y ω).val : ℕ) : ZMod exponent_bound)).val = (U ω).val - P * (Y ω).val := by
      rw [h_bound_56, ZMod.val_natCast, Nat.mod_eq_of_lt h_val_lt_one_5]
    have hX' : X ω = (((Z ω).val + ((U ω).val - P * (Y ω).val) : ℕ) : ZMod q) := by
      rw [hX ω, Nat.cast_add, Nat.cast_sub hy, ZMod.natCast_zmod_val]
      ring
    have hlt : (Z ω).val + ((U ω).val - P * (Y ω).val) < q := by omega
    show ((X ω).val : ℤ) = ((Z ω).val : ℤ) + ((U ω - ((P * (Y ω).val : ℕ) : ZMod exponent_bound)).val : ℤ)
    rw [h_z_nonzero, hX', ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have neg_low_s : probability_x (fun ω => (U ω).val < P * N ∨ q ≤ (Z ω).val + exponent_bound) ≤
      probability_x (fun ω => (U ω).val < P * N) + probability_x (fun ω => q ≤ (Z ω).val + exponent_bound) := by
    unfold probability_x
    rw [Set.ofPred_or]
    exact MeasureTheory.measureReal_union_le _ _
  have e1 : (((P * N : ℕ) : ℝ)) / exponent_bound ≤ τ₁ := by
    rw [div_le_iff₀ tail_in_u]
    push_cast
    linarith
  have e2 : (exponent_bound : ℝ) / q ≤ τ₂ := by
    rw [div_le_iff₀ hq]
    linarith
  linarith

theorem measure_mono_modular_arithmetic_and_measure_bounds {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem val_lower_bound_measure {N : ℕ} [NeZero N] {Y : product_finite_type → ZMod N} (hY : uniform_random_variable Y) (t : ℕ) :
    probability_x (fun ω => t ≤ (Y ω).val) ≤ ((N - t : ℕ) : ℝ) / N := by
  rw [independent_family_measure.probability_of_preimage hY (fun y => t ≤ y.val)]
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card ≤ (Finset.Ico t N).card := by
    apply Finset.card_le_card_of_injOn (fun y : ZMod N => y.val)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨hy, ZMod.val_lt y⟩
    · intro a _ b _ hab
      exact ZMod.val_injective N hab
  rw [Nat.card_Ico] at hc
  have hc' : ((Finset.univ.filter (fun y : ZMod N => t ≤ y.val)).card : ℝ) ≤ ((N - t : ℕ) : ℝ) := by
    exact_mod_cast hc
  convert hc'

theorem measure_zero_bound {h : ℕ} [NeZero h] {Y : product_finite_type → ZMod h} (hY : uniform_random_variable Y) :
    probability_x (fun ω => Y ω = 0) ≤ 1 / h := by
  rw [independent_family_measure.probability_of_preimage hY (fun y => y = 0)]
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter (fun y : ZMod h => y = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha, hb]
  have hc' : ((Finset.univ.filter (fun y : ZMod h => y = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  convert hc'

theorem shift_collision_bound {q N M : ℕ} [NeZero q] [NeZero N] [NeZero M] {P : ℕ} {τ : ℝ}
    {X X' : product_finite_type → ZMod q} {Y : product_finite_type → ZMod N} {W : product_finite_type → ZMod M} (hY : uniform_random_variable Y)
    (hX' : ∀ ω, X' ω = X ω + ((P * (Y ω).val : ℕ) : ZMod q) -
      ((P * (Y ω + (((W ω).val : ℕ) : ZMod N)).val : ℕ) : ZMod q))
    (hM : (M : ℝ) ≤ τ * N) :
    probability_x (fun ω => X' ω ≠ shift_label X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω) ≤ τ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have key : ∀ ω, X' ω ≠ shift_label X (fun ω => -((P * (W ω).val : ℕ) : ℤ)) ω → N - M ≤ (Y ω).val := by
    intro ω kernel_nonzero_2
    by_contra hlt'
    have hlt := not_le.mp hlt'
    apply kernel_nonzero_2
    have hW : (W ω).val < M := ZMod.val_lt _
    have hsum : (Y ω).val + (W ω).val < N := by omega
    have h_size_component_2 : (W ω).val < N := by omega
    have boolean_component_weight : (Y ω + (((W ω).val : ℕ) : ZMod N)).val = (Y ω).val + (W ω).val := by
      rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt h_size_component_2]
      exact hsum
    rw [hX' ω, boolean_component_weight]
    simp only [shift_label]
    push_cast
    ring
  have hMN : N - (N - M) ≤ M := by omega
  calc probability_x _ ≤ probability_x (fun ω => N - M ≤ (Y ω).val) := measure_mono_modular_arithmetic_and_measure_bounds key
    _ ≤ ((N - (N - M) : ℕ) : ℝ) / N := val_lower_bound_measure hY _
    _ ≤ (M : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact_mod_cast hMN
    _ ≤ τ := by rw [div_le_iff₀ hN]; exact hM

theorem crt_compatibility_error {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] [NeZero (h * D)]
    {V₀ : product_finite_type → ZMod (h ^ 2)} {gauge_maps_and_lattice_decompositions : product_finite_type → ZMod h} {L Y₀ : product_finite_type → ZMod D} (hH : uniform_random_variable gauge_maps_and_lattice_decompositions) :
    probability_x (fun ω => (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
                   (((((((gauge_maps_and_lattice_decompositions ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
                     ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((gauge_maps_and_lattice_decompositions ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2))) ≤ 1 / h := by
  have key : ∀ ω, (((V₀ ω).val * D + (Y₀ ω).val : ℕ) : ZMod (D * h ^ 2)) +
        (((((((gauge_maps_and_lattice_decompositions ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val : ℕ) :
          ZMod (D * h ^ 2))) ≠
      (((V₀ ω + (((gauge_maps_and_lattice_decompositions ω).val : ℕ) : ZMod (h ^ 2))).val * D + (L ω).val : ℕ) : ZMod (D * h ^ 2)) → gauge_maps_and_lattice_decompositions ω = 0 := by
    intro ω kernel_nonzero_2
    by_contra h0
    apply kernel_nonzero_2
    have norm_le_one_2 : 1 ≤ (gauge_maps_and_lattice_decompositions ω).val := Nat.one_le_iff_ne_zero.mpr fun e => h0 ((ZMod.val_eq_zero _).mp e)
    have h_shifted_eval : (gauge_maps_and_lattice_decompositions ω).val < h := ZMod.val_lt _
    have hy : (Y₀ ω).val < D := ZMod.val_lt _
    have hl : (L ω).val < D := ZMod.val_lt _
    have hD1 : D ≤ (gauge_maps_and_lattice_decompositions ω).val * D := Nat.le_mul_of_pos_left D norm_le_one_2
    have hle : (Y₀ ω).val ≤ (gauge_maps_and_lattice_decompositions ω).val * D + (L ω).val := by omega
    have h_not_in_bounds : ((gauge_maps_and_lattice_decompositions ω).val + 1) * D ≤ h * D := Nat.mul_le_mul_right D h_shifted_eval
    have hlt : (gauge_maps_and_lattice_decompositions ω).val * D + (L ω).val - (Y₀ ω).val < h * D := by
      have : (gauge_maps_and_lattice_decompositions ω).val * D + (L ω).val < ((gauge_maps_and_lattice_decompositions ω).val + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hW : ((((gauge_maps_and_lattice_decompositions ω).val * D + (L ω).val : ℕ) : ZMod (h * D)) - (((Y₀ ω).val : ℕ) : ZMod (h * D))).val =
        (gauge_maps_and_lattice_decompositions ω).val * D + (L ω).val - (Y₀ ω).val := by
      rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have h_infimum : (gauge_maps_and_lattice_decompositions ω).val < h ^ 2 := lt_of_lt_of_le h_shifted_eval (Nat.le_self_pow two_ne_zero h)
    have hV : (V₀ ω + (((gauge_maps_and_lattice_decompositions ω).val : ℕ) : ZMod (h ^ 2))).val = ((V₀ ω).val + (gauge_maps_and_lattice_decompositions ω).val) % h ^ 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_infimum]
    have infimum_related_value : ((((V₀ ω).val + (gauge_maps_and_lattice_decompositions ω).val) % h ^ 2 * D : ℕ) : ZMod (D * h ^ 2)) =
        ((((V₀ ω).val + (gauge_maps_and_lattice_decompositions ω).val) * D : ℕ) : ZMod (D * h ^ 2)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mul_comm D (h ^ 2), Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
        Nat.mod_mod]
    have hsum : (V₀ ω).val * D + (Y₀ ω).val + ((gauge_maps_and_lattice_decompositions ω).val * D + (L ω).val - (Y₀ ω).val) =
        ((V₀ ω).val + (gauge_maps_and_lattice_decompositions ω).val) * D + (L ω).val := by
      rw [add_assoc, Nat.add_sub_cancel' hle]
      ring
    rw [hW, hV, ← Nat.cast_add, hsum, Nat.cast_add, Nat.cast_add, infimum_related_value]
  calc probability_x _ ≤ probability_x (fun ω => gauge_maps_and_lattice_decompositions ω = 0) := measure_mono_modular_arithmetic_and_measure_bounds key
    _ ≤ 1 / h := measure_zero_bound hH

end additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds
