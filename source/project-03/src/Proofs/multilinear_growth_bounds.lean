import Proofs.multilinear_expr_decay_bounds
import Proofs.power_series_bounds

namespace multivariable_power_series_bounds

section
variable {α β : Type} {k n : ℕ} {F : (α → ℂ) → (β → ℂ) → ℂ}

theorem multilinear_form_expr.pow (h : multilinear_form_expr k n F) (e : ℕ) : multilinear_form_expr k (n * e) fun x z => F x z ^ e := by
  induction e with
  | zero => simpa using multilinear_form_expr.one
  | succ e ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

theorem multilinear_form_expr.multilinear_eval_pow (a : α) (e : ℕ) : multilinear_form_expr k e fun x (_ : β → ℂ) => x a ^ e := by
  simpa only [one_mul] using (multilinear_form_expr.left (k := k) (β := β) a).pow e

theorem multilinear_form_expr.finset_prod_x {γ : Type} [Fintype γ] (χ : γ → α) :
    multilinear_form_expr k (Fintype.card γ) fun x (_ : β → ℂ) => ∏ c, x (χ c) := by
  classical
  have key (s : Finset γ) : multilinear_form_expr k s.card fun x (_ : β → ℂ) => ∏ c ∈ s, x (χ c) := by
    induction s using Finset.induction_on with
    | empty => simpa using multilinear_form_expr.one
    | insert c s hc ih =>
      simpa only [Finset.prod_insert hc, Finset.card_insert_of_notMem hc, add_comm] using (multilinear_form_expr.left (χ c)).mul ih
  exact key Finset.univ

theorem multilinear_form_expr.smul (h : multilinear_form_expr k n F) (c : ℂ) (x : α → ℂ) (z : β → ℂ) :
    F (c • x) (c ^ k • z) = c ^ n * F x z := by
  induction h with
  | one => simp
  | left a => simp
  | right b => simp
  | mul _ _ hF hG =>
    simp only [hF, hG]
    ring

theorem multilinear_form_expr.uniform_growth_bound_for_large_M (h : multilinear_form_expr k n F) (C : ℝ) :
    ∃ D : ℝ, ∀ x z, (∀ a, ‖x a‖ ≤ C) → (∀ b, ‖z b‖ ≤ C) → ‖F x z‖ ≤ D := by
  induction h with
  | one => exact ⟨1, fun _ _ _ _ => norm_one.le⟩
  | left a => exact ⟨C, fun _ _ hx _ => hx a⟩
  | right b => exact ⟨C, fun _ _ _ hz => hz b⟩
  | mul _ _ hF hG =>
    obtain ⟨D, hD⟩ := hF
    obtain ⟨E, hE⟩ := hG
    exact ⟨D * E, fun x z hx hz => norm_mul_le_of_le (hD x z hx hz) (hE x z hx hz)⟩

end

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype S] {k : ℕ} (X : reduction_data_structure_multivariable_power_series_bounds σ α β S k)

omit [Fintype S] in
theorem reduction_data_structure_multivariable_power_series_bounds.bounded_by_system_construction {n : ℕ} {F : (α → ℂ) → (β → ℂ) → ℂ} (h : multilinear_form_expr k n F) (s : S) :
    ∃ B, bounded_order_power_series_expansion X.domain B fun ξ => F (X.null s ξ) (X.form s ξ) := by
  induction h with
  | one => exact ⟨0, bounded_order_power_series_expansion.const IsOfFinOrder.one⟩
  | left a => exact X.null_bound_property s a
  | right b => exact X.scaled_bounded s b
  | mul _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨_, hA.mul hB⟩

theorem reduction_data_structure_multivariable_power_series_bounds.system_extension_with_prescribed_values {ι : Type} [Fintype ι] {n : ℕ} {F : ι → (α → ℂ) → (β → ℂ) → ℂ}
    (hF : ∀ i, multilinear_form_expr k n (F i)) (pure : ∀ a, ∃ i, ∀ x z, F i x z = x a ^ n) (A : ℕ) :
    ∃ B, A ≤ B ∧ ∃ Y : System σ ι S B, Y.domain = X.domain ∧ Y.reduced = X.reduced ∧
      ∀ s ξ i, Y.value s ξ i = F i (X.null s ξ) (X.form s ξ) := by
  obtain ⟨R, C, U, sub, dom, shift, bound⟩ := X.upper
  choose E hE using fun p : S × ι => X.bounded_by_system_construction (hF p.2) p.1
  choose D hD using fun i => (hF i).uniform_growth_bound_for_large_M C
  obtain ⟨E₀, h_disjoint_surj_2⟩ := Finite.exists_le E
  obtain ⟨D₀, h_eventually_2⟩ := Finite.exists_le D
  obtain ⟨N, hN⟩ := exists_nat_ge (2 ^ n * D₀)
  have scale {s s' : S} {ξ index_map_x : σ → ℂ} {c : ℂ} (h : X.null s ξ = c • X.null s' index_map_x)
      (h' : X.form s ξ = c ^ k • X.form s' index_map_x) :
      (fun i => F i (X.null s ξ) (X.form s ξ)) = c ^ n • fun i => F i (X.null s' index_map_x) (X.form s' index_map_x) :=
    funext fun i => by rw [h, h', (hF i).smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨B, hB⟩ : ∃ B, B = A + R + N + E₀ + Fintype.card σ + Fintype.card S + 1 := ⟨_, rfl⟩
  refine ⟨B, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := fun s ξ i => F i (X.null s ξ) (X.form s ξ)
      pos := by omega
      sym2_card_le_succ_sq := by omega
      finite_cardinality_bound_twist_data_group_structure := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      h_reduced_subset := X.h_reduced_subset
      floor_scaled_value_in_interval := X.floor_scaled_value_in_interval
      bounded_by_system_construction := fun s i => (hE (s, i)).mono ((h_disjoint_surj_2 _).trans (by omega))
      conjugate := fun s s' ξ hξ => ?_
      reduce := fun s ξ hξ => ?_
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, fun _ _ _ => rfl⟩
  · obtain ⟨index_map_x, neg_varpi_le_xi, c, c₀, h, h'⟩ := X.conjugate s s' ξ hξ
    exact ⟨index_map_x, neg_varpi_le_xi, c ^ n, pow_ne_zero n c₀, scale h h'⟩
  · obtain ⟨s', index_map_x, neg_varpi_le_xi, c, c₀, h, h'⟩ := X.reduce s ξ hξ
    exact ⟨s', index_map_x, neg_varpi_le_xi, c ^ n, pow_ne_zero n c₀, scale h h'⟩
  have mem := shift ξ hξ B (by omega) t ht
  refine ⟨dom mem, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  obtain ⟨a, ha⟩ := X.lower s ξ hξ
  obtain ⟨j, hj⟩ := pure a
  have low : (1 / 2 : ℝ) ^ n ≤ ‖fun i => F i (X.null s ξ) (X.form s ξ)‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ j)
    rw [hj, norm_pow]
    gcongr
  have size : (N : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  calc _ ≤ D₀ := (hD i _ _ (bound s _ mem).1 (bound s _ mem).2).trans (h_eventually_2 i)
    _ = 2 ^ n * D₀ * (1 / 2) ^ n := by rw [mul_right_comm, ← mul_pow]; simp
    _ ≤ B * (1 / 2) ^ n := by gcongr; exact hN.trans size
    _ ≤ _ := by gcongr

end multivariable_power_series_bounds
