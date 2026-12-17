module

public import Proofs.weighted_cut_function

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace approximation_error_bounds

section
variable {V : Type} {X X' Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {S' : (∀ v, X' v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {θ acc J H : ℝ}

theorem approximation_transfer_along_morphism (h : approximation_property_entropy_decomposition_determinant_3 θ acc J H S' T) (g : ∀ v, X v → X' v)
    (hg : ∀ x, S x = S' fun v => g v (x v)) :
    approximation_property_entropy_decomposition_determinant_3 θ acc J H S T := by
  obtain ⟨ι, _, R, c, Z, hc, hR, h⟩ := h
  refine ⟨ι, _, fun i x => R i fun v => g v (x v), c, fun x => Z fun v => g v (x v), hc,
    fun i => ⟨(integer_factorizable.sub' g fun _ => rfl).compose_second_bound (hR i).1, fun _ => (hR i).2 _⟩, fun x => ?_⟩
  rw [hg]
  exact h _

def bounded_rational_decomposition (J H : ℝ) (P : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ P = ∑ t, R t ∧
    ∀ t, bounded_approximation_entropy_decomposition_determinant H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

omit [∀ v, Fintype (X v)] in
theorem approximation_from_finite_decomposition {κ : Type} (s : Finset κ) (P : κ → (∀ v, X v) → ℚ)
    (hP : ∀ τ ∈ s, bounded_rational_decomposition J H (P τ) T) (θ₁ : ℝ) (Z : (∀ v, X v) → ℤ)
    (h : ∀ x, |θ * S x - θ₁ * ∑ τ ∈ s, (P τ x : ℝ) - Z x| ≤ acc) :
    approximation_property_entropy_decomposition_determinant_3 θ acc (#s * J) H S T := by
  choose n R hn hsum hR using hP
  refine ⟨Σ τ : s, Fin (n τ.1 τ.2), inferInstance, fun i => R i.1.1 i.1.2 i.2, fun _ => θ₁, Z, ?_,
    fun i => hR _ _ _, fun x => ?_⟩
  · simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    exact (Finset.sum_le_sum (f := fun τ : s => (n τ.1 τ.2 : ℝ)) (g := fun _ => J)
      fun τ _ => hn τ.1 τ.2).trans (by simp)
  · convert h x using 3
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort s, Finset.mul_sum]
    simp [hsum, Finset.mul_sum]

theorem asymptotic_approximation_implies_equivalence [Nonempty V] (hT : Integral T)
    (h : ∀ η : ℝ, 0 < η → ∀ C : ℝ, 1 ≤ C → ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ,
      approximation_property_entropy_decomposition_determinant_3 θ (Real.exp (-C * n)) (Real.exp (η * n)) (Real.exp (Real.exp (η * n)))
        (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T)) :
    sign_type_approximation_property growth_class_entropy_decomposition_determinant_3.predicate_invariant_under_lift S T := by
  refine sign_type_approximation_property.approx_implies_limit hT fun η hη => ⟨fun C => if hC : 1 ≤ C then
    ((eventually_atTop.1 (h η hη C hC)).choose : ℝ) else 0, trivial, fun C hC n hn θ => ?_⟩
  simp only [hC, dite_true] at hn
  exact (eventually_atTop.1 (h η hη C hC)).choose_spec n (by exact_mod_cast hn) θ

end

theorem multi_term_approximation_bound {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {ι : Type} [Fintype ι]
    {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i (F : valuation_class_entropy_decomposition_determinant_3 Λ),
      F.val (approx_of_leq_R (B i) id) ≤ a i * F.val (approx_of_leq_R T₁ id) + c i * F.val (approx_of_leq_R T₂ id)) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) + j ≤ α →
      ∑ i, c (ω i) + j ≤ β →
      bounded_rational_decomposition (Real.exp j) (Real.exp (r * (j + α + β))) (indexed_mul (X := fun _ => W) fun i => B (ω i))
        (proj_second_component (nat_poly_bound_growth_bound_predicates α T₁) (nat_poly_bound_growth_bound_predicates β T₂)) := by
  have hB : ∀ i (F : valuation_class_entropy_decomposition_determinant_3 Λ), F.val (approx_of_leq_R (B i) id) ≤
      ⌈a i⌉₊ * F.val (approx_of_leq_R T₁ id) + ⌈c i⌉₊ * F.val (approx_of_leq_R T₂ id) := fun i F => by
    have := h i F
    nlinarith [Nat.le_ceil (a i), Nat.le_ceil (c i), F.s_nonneg (approx_of_leq_R T₁ id), F.s_nonneg (approx_of_leq_R T₂ id)]
  obtain ⟨r, hr⟩ := decomposition_exponential_bound B T₁ T₂ h₁ h₂ _ _ hB one_pos
  refine ⟨r, hr.mono fun j hj ω α β hα hβ => ?_⟩
  have key : ∀ e : ι → ℝ, (∀ i, 0 ≤ e i) → ∀ γ : ℕ, ∑ i, e (ω i) + j ≤ γ →
      ∑ i, ⌈e (ω i)⌉₊ ≤ γ := fun e he γ hγ => by
    have : ∑ i, (⌈e (ω i)⌉₊ : ℝ) ≤ ∑ i, (e (ω i) + 1) :=
      Finset.sum_le_sum fun i _ => (Nat.ceil_lt_add_one (he _)).le
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.trans hγ
  obtain ⟨J, R, left_kernel_of_one_minus_eps, hs, hR⟩ := hj ω α β (key a ha α hα) (key c hc β hβ)
  exact ⟨J, R, by simpa using left_kernel_of_one_minus_eps, hs, hR⟩

theorem exists_subsum_of_bounded_total {ι : Type} [Fintype ι] (τ : ι → ℕ) {M : ℕ} (h : M ≤ ∑ i, τ i) :
    ∃ μ : ι → ℕ, (∀ i, μ i ≤ τ i) ∧ ∑ i, μ i = M := by
  classical
  induction M with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ M ih =>
    obtain ⟨μ, hμ, hs⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := μ) (g := τ) (by omega)
    refine ⟨μ + Pi.single i 1, fun k => ?_, by simp [Finset.sum_add_distrib, hs]⟩
    rcases eq_or_ne k i with rfl | hk
    · simpa using hi
    · simpa [hk] using hμ k

theorem linear_bounded_by_exponential_eventually (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, c * n ≤ Real.exp (η * n) := by
  filter_upwards [eventually_ge_atTop ⌈2 * |c| / η ^ 2⌉₊] with n hn
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 2 * |c| ≤ n * η ^ 2 := (div_le_iff₀ (by positivity)).1 (Nat.ceil_le.1 hn)
  nlinarith [Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le h0),
    mul_le_mul_of_nonneg_right h1 h0, mul_le_mul_of_nonneg_right (le_abs_self c) h0,
    mul_nonneg hη.le h0]

theorem exists_k_with_log_bound (G : ℝ) (ϱ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, 2 ≤ k ∧ G * Real.log (k * ϱ + 1) + 1 ≤ η * k := by
  set δ := η / (2 * (|G| + 1)) with hδ
  have h_delta_nonneg_3 : 0 < δ := by positivity
  obtain ⟨k, h1, h2, h3⟩ := ((linear_bounded_by_exponential_eventually ((ϱ : ℝ) + 1) h_delta_nonneg_3).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop ⌈2 / η⌉₊))).exists
  refine ⟨k, h2, ?_⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have k_at_least_three : 2 ≤ (k : ℝ) * η := (div_le_iff₀ hη).1 (Nat.ceil_le.1 h3)
  have h_kernel_cond : (0 : ℝ) ≤ ϱ := ϱ.cast_nonneg
  have h_log_nonneg_29 : 0 ≤ Real.log (k * ϱ + 1) := Real.log_nonneg (by nlinarith)
  have nonvanishing_log_representation : Real.log (k * ϱ + 1) ≤ δ * k := by
    rw [← Real.log_exp (δ * k)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hGδ : |G| * δ ≤ η / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg G]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self G) h_log_nonneg_29,
    mul_le_mul_of_nonneg_left nonvanishing_log_representation (abs_nonneg G),
    mul_le_mul_of_nonneg_right hGδ (by linarith : (0 : ℝ) ≤ k)]

end approximation_error_bounds

end entropy_decomposition_determinant
