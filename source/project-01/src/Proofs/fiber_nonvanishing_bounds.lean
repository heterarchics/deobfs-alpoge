import Proofs.dihedral_perturbation_bounds
import Proofs.roots_unity_algebraic
import Proofs.multilinear_expr_decay_bounds

namespace multivariable_power_series_bounds

open matrix_quadratic_forms_2 MvPolynomial

section Triple

variable {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ} (X : Schmidt_subspace_structure σ α β γ S k m)

private theorem mult_dihedral_nonvanishing (d : σ →₀ ℕ) (ξ : σ → ℂ) : multivariable_exponential_character d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem Schmidt_subspace_structure.base_fibre_nonzero (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.domain) :
    (∃ a, X.base s ξ a ≠ 0) ∧ ∃ b, X.fibre s ξ b ≠ 0 := by
  obtain ⟨s', index_map_x, h', c, d, hc, hd, h₁, h₂, -⟩ := X.reduce s ξ hξ
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s' index_map_x h'
  refine ⟨⟨a, ?_⟩, b, ?_⟩
  · rw [h₁]
    exact mul_ne_zero hc (norm_pos_iff.1 (one_half_pos.trans_le ha))
  · rw [h₂]
    exact mul_ne_zero hd (norm_pos_iff.1 (one_half_pos.trans_le hb))

private theorem Schmidt_subspace_structure.scaled_value_nonzero {K L : ℕ} (e : ℕ) {s : S} {ξ : σ → ℂ}
    {u : (Fin K → α) × (Fin L → β)} (h₁ : ∀ i, X.base s ξ (u.1 i) ≠ 0) (h₂ : ∀ i, X.fibre s ξ (u.2 i) ≠ 0) :
    X.dual_span_set K L e s ξ (some u) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (mult_dihedral_nonvanishing _ _))
    (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => h₁ i) (Finset.prod_ne_zero_iff.2 fun i _ => h₂ i))

private theorem Schmidt_subspace_structure.uniform_bound_exists_multivariable_power_series_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ s, ∀ ξ ∈ X.reduced,
    (∀ a, ‖X.base s ξ a‖ ≤ C) ∧ (∀ b, ‖X.fibre s ξ b‖ ≤ C) ∧ ‖X.form s ξ‖ ≤ C := by
  obtain ⟨-, C, U, hU, -, -, h⟩ := X.upper
  refine ⟨max 1 C, le_max_left _ _, fun s ξ hξ => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h s ξ (hU hξ)
  exact ⟨fun a => le_max_of_le_right (h₁ a), fun b => le_max_of_le_right (h₂ b), le_max_of_le_right h₃⟩

private theorem Schmidt_subspace_structure.fiber_norm_bound {K L : ℕ} (e : ℕ) {s : S} {ξ : σ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (u : (Fin K → α) × (Fin L → β)) (i : Fin K) :
    ‖X.dual_span_set K L e s ξ (some u)‖ ≤
      ‖multivariable_exponential_character X.denominator ξ‖ ^ L * (‖X.base s ξ (u.1 i)‖ * C ^ (K + L)) := by
  have a : ∏ j ∈ Finset.univ.erase i, ‖X.base s ξ (u.1 j)‖ ≤ C ^ K :=
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h₁ _).trans <| (Finset.prod_const C).trans_le
      (pow_le_pow_right₀ hC ((Finset.card_le_univ _).trans_eq (Fintype.card_fin K)))
  have b : ∏ j, ‖X.fibre s ξ (u.2 j)‖ ≤ C ^ L :=
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h₂ _).trans_eq (by simp)
  simp only [Schmidt_subspace_structure.dual_span_set, Option.elim_some, norm_mul, norm_pow, norm_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, pow_add]
  gcongr

end Triple

theorem Schmidt_subspace_structure.form_degree_k_nonvanishing {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype S]
    {k m : ℕ} (X : Schmidt_subspace_structure σ α β γ S k m) (hk : k ≠ 0) (hm : m ≠ 0) (s : S) :
    algebraic_dependence_over_set {d : (σ → ℂ) × ℂˣ × ℂˣ | d.1 ∈ X.domain}
      (fun d => Sum.elim (fun a => d.2.1 * X.base s d.1 a) fun b => d.2.2 * X.fibre s d.1 b)
      fun d => d.2.1 ^ k * d.2.2 ^ m * X.form s d.1 := by
  obtain ⟨e, he, hγ⟩ : ∃ e : ℕ, e ≠ 0 ∧ Fintype.card γ ≤ Fintype.card (Fin (k * e)) :=
    ⟨Fintype.card γ + 1, Nat.succ_ne_zero _, by
      rw [Fintype.card_fin]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk))⟩
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hγ
  obtain ⟨B, hB, Y, hd, hr, ratio_le_sum_cross⟩ := X.constructs_abelian_scheme_from_data e (Fintype.card ((Fin (k * e) → α) × (Fin (m * e) → β)))
  obtain ⟨s₀, poly_family, h₀, hc⟩ := X.nonzero_nonone_preserved
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.base_fibre_nonzero s₀ h₀
  obtain ⟨C, hC, mollified_bound⟩ := X.uniform_bound_exists_multivariable_power_series_bounds
  have key := Y.form_degree_k_nonvanishing (y := some) (f := none) (l := (Function.extend j X.height_bound_two_variable fun _ => a, fun _ => b))
    (C := C ^ e * 2 ^ (k * e + m * e)) hB ?_ ?_ ?_ ?_
  · refine algebraic_dependence_over_set.integral_elem_power_scaling one_ne_zero he (key.transfer
      (fun u => (∏ i, MvPolynomial.X (.inl (u.1 i))) * ∏ i, MvPolynomial.X (.inr (u.2 i))) fun ⟨ξ, c, d⟩ hξ => ?_)
    have hE := pow_ne_zero (m * e) (mult_dihedral_nonvanishing X.denominator ξ)
    refine ⟨_, ⟨s, ξ, hd ▸ hξ, _, mul_ne_zero (mul_ne_zero (pow_ne_zero (k * e) c.ne_zero)
      (pow_ne_zero (m * e) d.ne_zero)) (inv_ne_zero hE), rfl⟩, ?_, fun u => ?_⟩
    · simp only [ratio_le_sum_cross, Schmidt_subspace_structure.dual_span_set, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hE,
        Option.elim, Nat.cast_one]
      ring
    · simp only [ratio_le_sum_cross, Schmidt_subspace_structure.dual_span_set, Function.comp, Pi.smul_apply, smul_eq_mul, mul_assoc,
        inv_mul_cancel_left₀ hE, Option.elim, map_mul, map_prod, aeval_X, Sum.elim_inl, Sum.elim_inr,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
  · intro s ξ hξ c v h
    rw [ratio_le_sum_cross] at h
    exact X.symmetric_perturbation_is_zero (mul_ne_zero hk he) (mul_ne_zero hm he) e s (hr ▸ hξ) h
  · intro s δ hδ
    obtain ⟨K, hK, h_compact_covering, h⟩ := X.compact (δ / (2 ^ (k * e + m * e) * C ^ (k * e + m * e))) (by positivity)
    rw [hd, hr, ratio_le_sum_cross]
    refine ⟨K, hK, h_compact_covering, fun ξ hξ h0 => ?_, fun ξ hξ h_delta_prime_bound => h s ξ hξ fun c => ?_⟩
    · obtain ⟨⟨a, ha⟩, b, hb⟩ := X.base_fibre_nonzero s (h_compact_covering hξ)
      exact X.scaled_value_nonzero e (u := (fun _ => a, fun _ => b)) (fun _ => ha) (fun _ => hb) (congrFun h0 _)
    · have h₁ := h_delta_prime_bound.trans (X.fiber_norm_bound e hC (mollified_bound s ξ hξ).1 (mollified_bound s ξ hξ).2.1 _ (j c))
      have h₂ := mul_le_mul_of_nonneg_left (X.denominator_lower_bound_by_value (k * e) (m * e) e s hξ) hδ.le
      have hE := pow_pos (norm_pos_iff.2 (mult_dihedral_nonvanishing X.denominator ξ)) (m * e)
      simp only [j.injective.extend_apply] at h₁
      rw [div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ hE
      have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 2 ^ (k * e + m * e) by positivity)
      linarith
  · refine ⟨_, ⟨s₀, poly_family, hd ▸ h₀, 1, one_ne_zero, rfl⟩, ?_⟩
    rw [one_smul, ratio_le_sum_cross]
    refine X.scaled_value_nonzero e (fun i => ?_) fun _ => hb
    dsimp only
    by_cases h : ∃ c, j c = i
    · obtain ⟨c, rfl⟩ := h
      rw [j.injective.extend_apply]
      exact hc c
    · rw [Function.extend_apply' _ _ _ h]
      exact ha
  · intro s ξ hξ
    rw [hr] at hξ
    rw [ratio_le_sum_cross, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (X.denominator_lower_bound_by_value (k * e) (m * e) e s hξ) (by positivity))
    simp only [Schmidt_subspace_structure.dual_span_set, Option.elim_none, norm_mul, norm_pow]
    rw [mul_comm]
    gcongr
    exact (mollified_bound s ξ hξ).2.2

theorem reduction_data_structure_multivariable_power_series_bounds.form_degree_k_nonvanishing {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype S] {k : ℕ}
    (X : reduction_data_structure_multivariable_power_series_bounds σ α β S k) (hk : k ≠ 0) {χ : γ → α} {t : ℝ} (hχ : X.coeff_bounded_by_q_pow χ t) (ht : 0 < t) (s : S)
    (kernel_nonzero : ∃ ξ ∈ X.domain, ∀ c, X.null s ξ (χ c) ≠ 0) (b : β) :
    algebraic_dependence_over_set {d : (σ → ℂ) × ℂˣ | d.1 ∈ X.domain} (fun d a => d.2 * X.null s d.1 a)
      fun d => d.2 ^ k * X.form s d.1 b := by
  have one : ∀ ξ : σ → ℂ, multivariable_exponential_character 0 ξ = 1 := fun ξ => by simp [multivariable_exponential_character]
  let Y : Schmidt_subspace_structure σ α Unit γ S k 1 :=
    { domain := X.domain
      reduced := X.reduced
      base := X.null
      fibre := fun _ _ _ => 1
      form := fun s ξ => X.form s ξ b
      denominator := 0
      height_bound_two_variable := χ
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      h_reduced_subset := X.h_reduced_subset
      lattice_shift_membership := X.lattice_shift_membership
      bounded_expansion_exists := X.null_bound_property
      h_bounded_order_expansion := fun _ _ => ⟨0, by simpa [one] using bounded_order_power_series_expansion.const (IsOfFinOrder.one (G := ℂ))⟩
      scaled_bounded := fun s => by simpa [one] using X.scaled_bounded s b
      conjugate := fun s s' ξ hξ => by
        obtain ⟨index_map_x, h', c, hc, h₁, h₂⟩ := X.conjugate s s' ξ hξ
        exact ⟨index_map_x, h', c, 1, hc, one_ne_zero, h₁, (one_smul _ _).symm, by simp [h₂]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨s', index_map_x, h', c, hc, h₁, h₂⟩ := X.reduce s ξ hξ
        exact ⟨s', index_map_x, h', c, 1, hc, one_ne_zero, h₁, (one_smul _ _).symm, by simp [h₂]⟩
      upper := by
        obtain ⟨R, C, U, h₁, h₂, h₃, h₄⟩ := X.upper
        exact ⟨R, max 1 C, U, h₁, h₂, h₃, fun s ξ hξ => ⟨fun a => le_max_of_le_right ((h₄ s ξ hξ).1 a),
          fun _ => le_max_of_le_left norm_one.le, le_max_of_le_right ((h₄ s ξ hξ).2 b)⟩⟩
      lower := fun s ξ hξ => ⟨X.lower s ξ hξ, (), by norm_num⟩
      compact := fun δ hδ => by
        obtain ⟨C, hC⟩ := hχ
        obtain ⟨K, h₁, h₂, h₃⟩ := X.compact (C / δ / t)
        refine ⟨K, h₁, h₂, fun s ξ hξ h => h₃ ξ hξ ?_⟩
        obtain ⟨c, hc⟩ := hC s ξ hξ
        have h₄ := (h c).trans hc
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h₄
        rw [le_div_iff₀ ht, le_div_iff₀ hδ]
        nlinarith [Real.add_one_le_exp (t * X.size ξ)]
      nonzero_nonone_preserved := ⟨s, kernel_nonzero⟩
      reduced_bound := fun s ξ hξ c _ v h _ => X.reduced_bound s ξ hξ c v h }
  exact (Y.form_degree_k_nonvanishing hk one_ne_zero s).transfer (Sum.elim MvPolynomial.X fun _ => 1) fun d hd =>
    ⟨(d.1, d.2, 1), hd, by simp [Y], by rintro (a | a) <;> simp [Y]⟩

end multivariable_power_series_bounds
