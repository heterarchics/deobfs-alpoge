module
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def field_combine_mod (s : ℕ) {N N₁ : ℕ} (x : uniform_ball D N) (r : uniform_ball D (N₁ / s)) : uniform_ball D N₁ :=
  fun j => (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

def field_residual_div (s : ℕ) {N N₁ : ℕ} (x : uniform_ball D N) (r : uniform_ball D (N₁ / s)) : uniform_ball D (N / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem divisor_pos_field_valuation_galois {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem quotient_nonzero {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : N₁ / s ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (divisor_pos_field_valuation_galois hs₁)).ne'

private theorem field_combine_val_eq {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : uniform_ball D N) (r : uniform_ball D (N₁ / s))
    (j : D) : (field_combine_mod s x r j).val = (x j).val % s + s * (r j).val := by
  haveI : NeZero (N₁ / s) := ⟨quotient_nonzero hs₁⟩
  have hs0 : 0 < s := divisor_pos_field_valuation_galois hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

private theorem field_residual_val_eq {s N N₁ : ℕ} [NeZero N] (hs : s ∣ N) {x : uniform_ball D N} {r : uniform_ball D (N₁ / s)} {j : D}
    (h : (r j).val ≤ (x j).val / s) : (field_residual_div s x r j).val = (x j).val / s - (r j).val := by
  have hs0 : 0 < s := divisor_pos_field_valuation_galois hs
  have hb : (x j).val / s < N / s :=
    (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (x j).val_lt)
  unfold field_residual_div
  rw [← Nat.cast_sub h]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)

private theorem field_crt_bijection {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : uniform_ball D N × uniform_ball D (N₁ / s) => (field_combine_mod s p.1 p.2, field_residual_div s p.1 p.2) := by
  have hs0 : 0 < s := divisor_pos_field_valuation_galois hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [field_combine_val_eq hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      simp only [field_combine_val_eq hs₁, em] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have h_r_le_r_prime : r = r' := funext hr
    subst h_r_le_r_prime
    have hx : ∀ j, x j = x' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [field_combine_val_eq hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have e2 := congrFun h2 j
      simp only [field_residual_div, sub_left_inj] at e2
      have hb : ∀ y : uniform_ball D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have finset_product_norm_ratio := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at finset_product_norm_ratio
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em, finset_product_norm_ratio]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [uniform_ball, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem zmod_small_measure_bound {N : ℕ} [NeZero N] (N₁ : ℕ) :
    holomorphic_function.probability_x (fun a : ZMod N => a.val < N₁) ≤ (N₁ : ℝ) / N := by
  unfold holomorphic_function.probability_x
  rw [ZMod.card]
  gcongr
  norm_cast
  calc _ ≤ (Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
        intro a ha
        simpa using ha
    _ = N₁ := Finset.card_range N₁

theorem field_combine_mod_s_eq {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : uniform_ball D N) (r : uniform_ball D (N₁ / s)) (j : D) :
    (field_combine_mod s x r j).val % s = (x j).val % s := by
  rw [field_combine_val_eq hs₁]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem field_indep_preservation {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : saturation_set → uniform_ball D N} {R₁ : saturation_set → uniform_ball D (N₁ / s)} (hL : proper_analytic_action_data L)
    (hR : proper_analytic_action_data R₁) (factorization_eq : Indep L R₁) :
    proper_analytic_action_data (pair_height_add (fun ω => field_combine_mod s (L ω) (R₁ ω)) fun ω => field_residual_div s (L ω) (R₁ ω)) := by
  have hp : proper_analytic_action_data (pair_height_add L R₁) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hL, hR, factorization_eq⟩
  exact independent_family_measure.equiv_preserves_valid_config hp (Equiv.ofBijective _ (field_crt_bijection (D := D) hs hs₁))

theorem field_indep_preservation_with_external {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : saturation_set → uniform_ball D N} {R₁ : saturation_set → uniform_ball D (N₁ / s)} (hL : proper_analytic_action_data L)
    (hR : proper_analytic_action_data R₁) (factorization_eq : Indep L R₁) {Θ : Type} {W : saturation_set → Θ} (hW : Indep (pair_height_add L R₁) W) :
    proper_analytic_action_data (pair_height_add (fun ω => field_combine_mod s (L ω) (R₁ ω)) fun ω => field_residual_div s (L ω) (R₁ ω)) ∧
      Indep (pair_height_add (fun ω => field_combine_mod s (L ω) (R₁ ω)) fun ω => field_residual_div s (L ω) (R₁ ω)) W := by
  refine ⟨field_indep_preservation hs hs₁ hL hR factorization_eq, Indep.mono hW (fun ω ω' h => ?_) (fun _ _ h => h)⟩
  simp only [Prod.mk.injEq] at h
  show (field_combine_mod s (L ω) (R₁ ω), field_residual_div s (L ω) (R₁ ω)) = (field_combine_mod s (L ω') (R₁ ω'), field_residual_div s (L ω') (R₁ ω'))
  rw [h.1, h.2]

theorem independent_pair_counting_bound (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : saturation_set → uniform_ball D N} {R₁ : saturation_set → uniform_ball D (N₁ / s)}
    (hL : proper_analytic_action_data L) (hR : proper_analytic_action_data R₁) (factorization_eq : Indep L R₁) :
    probability_x (fun ω => inv_apply_2 b (L ω) ≠ inv_apply_2 b (field_combine_mod s (L ω) (R₁ ω)) + (s : O) * inv_apply_2 b (field_residual_div s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have hsub : ∀ ω, inv_apply_2 b (L ω) ≠ inv_apply_2 b (field_combine_mod s (L ω) (R₁ ω)) + (s : O) * inv_apply_2 b (field_residual_div s (L ω) (R₁ ω)) →
      ∃ j, (L ω j).val < N₁ := by
    intro ω kernel_nonzero
    by_contra hcon
    push_neg at hcon
    refine kernel_nonzero ?_
    have hle : ∀ c, (R₁ ω c).val ≤ (L ω c).val / s := fun c =>
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [inv_apply_2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [field_combine_val_eq hs₁, field_residual_val_eq hs (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    linear_combination (b c) * key
  refine (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 hsub).trans ?_
  have hU : probabilistic_independence_bounds.probability_x (fun ω => ∃ j, (L ω j).val < N₁) ≤ ∑ j, probabilistic_independence_bounds.probability_x (fun ω => (L ω j).val < N₁) := by
    unfold probabilistic_independence_bounds.probability_x
    have : {ω | ∃ j, (L ω j).val < N₁} = ⋃ j, {ω | (L ω j).val < N₁} := by ext; simp
    rw [this]
    exact MeasureTheory.measureReal_iUnion_fintype_le _
  refine hU.trans ?_
  have hL' : proper_analytic_action_data (fun ω j => (fun j ω => L ω j) j ω) := hL
  have hypothesis_name : ∀ j, probabilistic_independence_bounds.probability_x (fun ω => (L ω j).val < N₁) ≤ (N₁ : ℝ) / N := by
    intro j
    rw [independent_family_measure.probability_of_preimage ((indep_pi_iff.mp hL').1 j) (fun a : ZMod N => a.val < N₁)]
    exact zmod_small_measure_bound N₁
  calc ∑ j, probabilistic_independence_bounds.probability_x (fun ω => (L ω j).val < N₁) ≤ ∑ _j : D, (N₁ : ℝ) / N :=
        Finset.sum_le_sum fun j _ => hypothesis_name j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end additive_combinatorics_sieve.Field
