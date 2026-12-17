import Proofs.schmidt_subspace_evaluation
import Proofs.power_series_bounds

namespace multivariable_power_series_bounds

variable {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype S] {k m : ℕ}
  (X : Schmidt_subspace_structure σ α β γ S k m)

private theorem mult_dihedral_nonvanishing (d : σ →₀ ℕ) (ξ : σ → ℂ) : multivariable_exponential_character d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem bounded_product_of_bounded_factors {ι : Type} [Fintype ι] {H : Set (σ → ℂ)} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i, ∃ B, bounded_order_power_series_expansion H B (F i)) : ∃ B, bounded_order_power_series_expansion H B fun ξ => ∏ i, F i ξ := by
  choose B hB using h
  obtain ⟨A, hA⟩ := Finite.exists_le B
  exact ⟨_, bounded_order_power_series_expansion.prod_2 fun i _ => (hB i).mono (hA i)⟩

private theorem dihedral_perturbation_bound (d : σ →₀ ℕ) (ξ : σ → ℂ) {B : ℕ} (hB : 0 < B) {t : ℂ} (ht : t.im = -1 / B) :
    ‖multivariable_exponential_character d fun j => ξ j + t‖ ≤ ‖multivariable_exponential_character d ξ‖ * Real.exp Real.pi ^ d.degree := by
  have b : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [borel_sum_shift, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  have : (Real.pi * Complex.I * t).re = Real.pi / B := by simp [ht]; ring
  rw [this]
  exact div_le_self Real.pi_pos.le b

private theorem bounded_order_power_series_expansion.bounded_function_differentiable_at {H : Set (σ → ℂ)} {B : ℕ} {F : (σ → ℂ) → ℂ} (h : bounded_order_power_series_expansion H B F)
    (hH : IsOpen H) {ξ : σ → ℂ} (hξ : ξ ∈ H) (v : σ → ℂ) : DifferentiableAt ℂ (fun t : ℂ => F (ξ + t • v)) 0 := by
  obtain ⟨a, ha, -⟩ := h
  exact DifferentiableAt.comp (g := F) 0 (by simpa using (ha.analytic_on_h_congruence hH ξ hξ).differentiableAt) (by fun_prop)

private theorem derivative_root_of_unity_scaling {G f : ℂ → ℂ} {c : ℂ} (hG : DifferentiableAt ℂ G 0) (germ_at_zero : G 0 ≠ 0)
    (hf : DifferentiableAt ℂ f 0) (h : HasDerivAt (fun t => G t * f t) (c * (G 0 * f 0)) 0) :
    HasDerivAt f ((c - deriv G 0 / G 0) * f 0) 0 := by
  have e := (hG.hasDerivAt.fun_mul hf.hasDerivAt).unique h
  convert hf.hasDerivAt using 1
  field_simp
  linear_combination -e

omit [Fintype γ] [Fintype S] in
private theorem Schmidt_subspace_structure.value_is_in_system (e : ℕ) (s : S) (o) :
    ∃ B, bounded_order_power_series_expansion X.domain B fun ξ => X.dual_span_set (k * e) (m * e) e s ξ o := by
  cases o with
  | none =>
    obtain ⟨B, h⟩ := X.scaled_bounded s
    exact ⟨_, (h.pow e).congr fun ξ _ => by simp [Schmidt_subspace_structure.dual_span_set, mul_pow, pow_mul]⟩
  | some u =>
    obtain ⟨A, h₁⟩ := bounded_product_of_bounded_factors fun i => X.bounded_expansion_exists s (u.1 i)
    obtain ⟨B, h₂⟩ := bounded_product_of_bounded_factors fun i => X.h_bounded_order_expansion s (u.2 i)
    exact ⟨_, (h₁.mul h₂).congr fun ξ _ => by simp [Schmidt_subspace_structure.dual_span_set, Finset.prod_mul_distrib, mul_left_comm]⟩

omit [Fintype γ] [Fintype S] in
private theorem Schmidt_subspace_structure.scaling_preserves_value_proportionality (e : ℕ) {s s' : S} {ξ index_map_x : σ → ℂ} (h : ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
    X.base s ξ = c • X.base s' index_map_x ∧ X.fibre s ξ = d • X.fibre s' index_map_x ∧ X.form s ξ = c ^ k * d ^ m * X.form s' index_map_x) :
    ∃ c : ℂ, c ≠ 0 ∧ X.dual_span_set (k * e) (m * e) e s ξ = c • X.dual_span_set (k * e) (m * e) e s' index_map_x := by
  obtain ⟨c, d, hc, hd, h₁, h₂, h₃⟩ := h
  have n := mult_dihedral_nonvanishing X.denominator ξ
  have n' := mult_dihedral_nonvanishing X.denominator index_map_x
  refine ⟨(multivariable_exponential_character X.denominator ξ / multivariable_exponential_character X.denominator index_map_x) ^ (m * e) * c ^ (k * e) * d ^ (m * e),
    by positivity, funext fun o => ?_⟩
  cases o <;>
  · simp only [Schmidt_subspace_structure.dual_span_set, h₁, h₂, h₃, Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    field_simp

omit [Fintype γ] [Fintype S] in
private theorem Schmidt_subspace_structure.fiber_norm_bound (K L e : ℕ) (s : S) {ξ : σ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (h₃ : ‖X.form s ξ‖ ≤ C) :
    ‖X.dual_span_set K L e s ξ‖ ≤ ‖multivariable_exponential_character X.denominator ξ‖ ^ L * C ^ (K + L + e) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => ?_
  rw [Schmidt_subspace_structure.dual_span_set, norm_mul, norm_pow]
  gcongr
  cases o with
  | none =>
    rw [Option.elim, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h₃ e).trans (pow_le_pow_right₀ hC (by omega))
  | some u =>
    rw [Option.elim, norm_mul, norm_prod, norm_prod]
    calc _ ≤ (∏ _i : Fin K, C) * ∏ _i : Fin L, C := by gcongr <;> simp [h₁, h₂]
      _ = C ^ (K + L) := by simp [pow_add]
      _ ≤ _ := pow_le_pow_right₀ hC (by omega)

omit [Fintype γ] [Fintype S] in
theorem Schmidt_subspace_structure.denominator_lower_bound_by_value (K L e : ℕ) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    ‖multivariable_exponential_character X.denominator ξ‖ ^ L ≤ 2 ^ (K + L) * ‖X.dual_span_set K L e s ξ ∘ some‖ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (fun _ => a, fun _ => b)) (by positivity))
  simp only [Function.comp, Schmidt_subspace_structure.dual_span_set, Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_mul, norm_pow]
  calc _ = 2 ^ (K + L) * (‖multivariable_exponential_character X.denominator ξ‖ ^ L * ((1 / 2) ^ K * (1 / 2) ^ L)) := by
        rw [← pow_add, mul_left_comm, ← mul_pow]
        simp
    _ ≤ _ := by gcongr

omit [Fintype γ] in
theorem Schmidt_subspace_structure.constructs_abelian_scheme_from_data (e A : ℕ) : ∃ B, A ≤ B ∧ ∃ Y : System σ _ S B, Y.domain = X.domain ∧
    Y.reduced = X.reduced ∧ Y.value = X.dual_span_set (k * e) (m * e) e := by
  obtain ⟨R, C, U, -, hU, hR, hC⟩ := X.upper
  choose E hE using fun p : S × _ => X.value_is_in_system e p.1 p.2
  obtain ⟨E₀, h_disjoint_surj_2⟩ := Finite.exists_le E
  obtain ⟨T, hT⟩ := exists_nat_ge
    ((Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) * 2 ^ (k * e + m * e))
  refine ⟨A + 1 + Fintype.card σ + Fintype.card S + R + E₀ + T, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := X.dual_span_set (k * e) (m * e) e
      pos := by omega
      sym2_card_le_succ_sq := by omega
      finite_cardinality_bound_twist_data_group_structure := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      h_reduced_subset := X.h_reduced_subset
      lattice_shift_membership := X.lattice_shift_membership
      bounded_by_system_construction := fun s o => (hE (s, o)).mono ((h_disjoint_surj_2 _).trans (by omega))
      conjugate := fun s s' ξ hξ => (X.conjugate s s' ξ hξ).imp fun _ h => ⟨h.1, X.scaling_preserves_value_proportionality e h.2⟩
      reduce := fun s ξ hξ => (X.reduce s ξ hξ).imp fun _ h => h.imp fun _ h => ⟨h.1, X.scaling_preserves_value_proportionality e h.2⟩
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  have mem := hR ξ hξ _ (by omega) t ht
  refine ⟨hU mem, fun s => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hC s _ mem
  have l₁ := X.fiber_norm_bound (k * e) (m * e) e s (le_max_right C 1) (fun a => le_max_of_le_left (h₁ a))
    (fun b => le_max_of_le_left (h₂ b)) (le_max_of_le_left h₃)
  have l₂ := dihedral_perturbation_bound X.denominator ξ (by omega) ht
  have l₃ := X.denominator_lower_bound_by_value (k * e) (m * e) e s hξ
  have l₄ : ‖X.dual_span_set (k * e) (m * e) e s ξ ∘ some‖ ≤ ‖X.dual_span_set (k * e) (m * e) e s ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => norm_le_pi_norm _ (some u)
  calc _ ≤ (‖multivariable_exponential_character X.denominator ξ‖ * Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) *
        max C 1 ^ (k * e + m * e + e) := l₁.trans (by gcongr)
    _ ≤ 2 ^ (k * e + m * e) * ‖X.dual_span_set (k * e) (m * e) e s ξ‖ *
        (Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) := by
      rw [mul_pow]
      gcongr
      exact l₃.trans (by gcongr)
    _ = _ * ‖X.dual_span_set (k * e) (m * e) e s ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT.trans (Nat.cast_le.2 (by omega))) (norm_nonneg _)

omit [Fintype γ] [Fintype S] in
theorem Schmidt_subspace_structure.symmetric_perturbation_is_zero {K L : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) (e : ℕ) (s : S) {ξ v : σ → ℂ}
    (hξ : ξ ∈ X.reduced) {c : ℂ} (h : ∀ u, HasDerivAt (fun t : ℂ => X.dual_span_set K L e s (ξ + t • v) (some u))
      (c * X.dual_span_set K L e s ξ (some u)) 0) : v = 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  obtain ⟨⟨a₀, ha⟩, b₀, hb⟩ := X.lower s ξ hξ
  have mem := X.h_reduced_subset hξ
  have a0 : X.base s ξ a₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le ha)
  have index_three : X.fibre s ξ b₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hb)
  have n := mult_dihedral_nonvanishing X.denominator
  have vec_val_eq_is_prop : DifferentiableAt ℂ (fun t : ℂ => multivariable_exponential_character X.denominator (ξ + t • v)) 0 := by
    unfold multivariable_exponential_character
    fun_prop
  have dA (a) : DifferentiableAt ℂ (fun t : ℂ => X.base s (ξ + t • v) a) 0 :=
    (X.bounded_expansion_exists s a).choose_spec.bounded_function_differentiable_at X.isOpen mem v
  have d_a_param (b) : DifferentiableAt ℂ (fun t : ℂ => X.fibre s (ξ + t • v) b) 0 := by
    simpa only [mul_div_cancel_left₀ _ (n _)] using
      ((X.h_bounded_order_expansion s b).choose_spec.bounded_function_differentiable_at X.isOpen mem v).fun_div vec_val_eq_is_prop (n _)
  have key (i j : ℕ) {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) := derivative_root_of_unity_scaling (c := c)
    (((vec_val_eq_is_prop.fun_pow (L + 1)).fun_mul ((dA a₀).fun_pow i)).fun_mul ((d_a_param b₀).fun_pow j)) (by simp [n, a0, index_three]) hf
  have hA (a) := key K (L + 1) (dA a) (by
    convert h (Fin.cons a fun _ => a₀, fun _ => b₀) using 2 <;>
    · simp [Schmidt_subspace_structure.dual_span_set, Fin.prod_univ_succ]
      ring)
  have hB (b) := key (K + 1) L (d_a_param b) (by
    convert h (fun _ => a₀, Fin.cons b fun _ => b₀) using 2 <;>
    · simp [Schmidt_subspace_structure.dual_span_set, Fin.prod_univ_succ]
      ring)
  simp only [zero_smul, add_zero] at hA hB
  exact X.reduced_bound s ξ hξ _ _ v hA hB

end multivariable_power_series_bounds
