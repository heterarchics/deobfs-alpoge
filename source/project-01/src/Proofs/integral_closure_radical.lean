module
public import Proofs.bounded_integral_presentation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation

section prime_factorization_bound_property
variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ)

abbrev denominator_ideal_radical : Ideal O := (Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}).radical

omit [Fintype τ] in
theorem span_element_is_scalar_multiple {y : O} (hy : y ∈ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}) :
    ∃ c ∈ O, (y : L) = D • c := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨c, c.2, ?_⟩
  rw [← hc, Algebra.smul_def, mul_comm]
  rfl

omit [Fintype τ] in
theorem mem_integral_closure_iff_radical {x : L} :
    x ∈ divisor_set O D ↔ ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ denominator_ideal_radical O D := by
  constructor
  · rintro ⟨hx, n, y, hy, h⟩
    refine ⟨hx, n, Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩⟩
    change y * algebraMap (MvPolynomial τ ℚ) L D = x ^ n
    rw [h, Algebra.smul_def, mul_comm]
  · rintro ⟨hx, n, hn⟩
    obtain ⟨c, hc, h⟩ := span_element_is_scalar_multiple O D hn
    exact ⟨hx, n, c, hc, h⟩

omit [Fintype τ] in
theorem integral_closure_mul_smul {x y : L} (hy : y ∈ O) (hx : x ∈ divisor_set O D) : y * x ∈ divisor_set O D := by
  obtain ⟨hx, hI⟩ := (mem_integral_closure_iff_radical O D).1 hx
  exact (mem_integral_closure_iff_radical O D).2 ⟨O.mul_mem hy hx, Ideal.mul_mem_left _ (⟨y, hy⟩ : O) hI⟩

omit [Fintype τ] in
theorem integral_closure_add_bounded_integral_presentation {x y : L} (hx : x ∈ divisor_set O D) (hy : y ∈ divisor_set O D) :
    x + y ∈ divisor_set O D := by
  obtain ⟨hx, hxI⟩ := (mem_integral_closure_iff_radical O D).1 hx
  obtain ⟨hy, hyI⟩ := (mem_integral_closure_iff_radical O D).1 hy
  exact (mem_integral_closure_iff_radical O D).2 ⟨O.add_mem hx hy, Ideal.add_mem _ hxI hyI⟩

omit [Fintype τ] in
theorem D_in_integral_closure : algebraMap (MvPolynomial τ ℚ) L D ∈ divisor_set O D :=
  ⟨O.algebraMap_mem D, 1, 1, O.one_mem, by rw [pow_one, Algebra.smul_def, mul_one]⟩

def integral_closure_subalgebra_bounded_integral_presentation : Subalgebra (MvPolynomial τ ℚ) L where
  carrier := annihilator_set (divisor_set O D)
  mul_mem' {a b} ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' {a b} ha hb x hx := by
    rw [add_mul]
    exact integral_closure_add_bounded_integral_presentation O D (ha x hx) (hb x hx)
  zero_mem' x hx := by
    rw [zero_mul]
    simpa using integral_closure_mul_smul O D O.zero_mem hx
  algebraMap_mem' a x hx := integral_closure_mul_smul O D (O.algebraMap_mem a) hx

omit [Fintype τ] in
theorem integral_closure_subalgebra_carrier_eq : (integral_closure_subalgebra_bounded_integral_presentation O D : Set L) = annihilator_set (divisor_set O D) := rfl

omit [Fintype τ] in
theorem O_le_integral_closure_subalgebra : O ≤ integral_closure_subalgebra_bounded_integral_presentation O D := fun _ hy _ hx => integral_closure_mul_smul O D hy hx

theorem integral_closure_fg (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0) :
    (integral_closure_subalgebra_bounded_integral_presentation O D).toSubmodule.FG := by
  refine (hfg.map (LinearMap.mulLeft (MvPolynomial τ ℚ) (algebraMap (MvPolynomial τ ℚ) L D)⁻¹)).of_le ?_
  intro y hy
  refine Submodule.mem_map.2 ⟨y * algebraMap (MvPolynomial τ ℚ) L D, (hy _ (D_in_integral_closure O D)).1, ?_⟩
  rw [LinearMap.mulLeft_apply, mul_comm y, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

theorem radical_ideal_power_in_span (hfg : O.toSubmodule.FG) : ∃ N : ℕ,
    denominator_ideal_radical O D ^ N ≤ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D} := by
  have : Module.Finite (MvPolynomial τ ℚ) O := .of_fg hfg
  have : IsNoetherianRing O := IsNoetherianRing.of_finite (MvPolynomial τ ℚ) O
  exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)

theorem integral_closure_is_noetherian_module (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0)
    (hO : height_bound_valuation_framework O.toSubmodule) : height_bound_valuation_framework (integral_closure_subalgebra_bounded_integral_presentation O D).toSubmodule := by
  obtain ⟨N, hN⟩ := radical_ideal_power_in_span O D hfg
  have house_pow_le_pow_house : ∀ x ∈ divisor_set O D, ∃ c ∈ O, x ^ N = D • c := fun x hx => by
    obtain ⟨h, hI⟩ := (mem_integral_closure_iff_radical O D).1 hx
    exact span_element_is_scalar_multiple O D (hN (Ideal.pow_mem_pow hI N))
  intro x hx j hj
  have h_xj_in_o : x * j ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    exact ⟨a, ha, by rw [← smul_mul_assoc]; exact (hax j hj).1⟩
  have hw : (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * (x * j) ^ N ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    obtain ⟨c, hc, pow_le_house_pow⟩ := house_pow_le_pow_house _ (hax j hj)
    refine ⟨a ^ N, fun h => ha (hπ.dvd_of_dvd_pow h), ?_⟩
    rw [smul_mul_assoc, smul_pow, Algebra.smul_def, Algebra.smul_def] at pow_le_house_pow
    rw [Algebra.smul_def, mul_left_comm, pow_le_house_pow, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    exact hc
  exact ⟨h_xj_in_o, N, _, hw, by rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]⟩

theorem integral_element_in_O (hfg : O.toSubmodule.FG)
    (hint : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) (hle : integral_closure_subalgebra_bounded_integral_presentation O D ≤ O)
    (r : L) (hr : IsIntegral (MvPolynomial τ ℚ) r) : r ∈ O := by
  obtain ⟨N, hN⟩ := radical_ideal_power_in_span O D hfg
  have h_is_integral_6 : ∀ x ∈ O, IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg O hfg
  have step : ∀ k, (∀ x ∈ denominator_ideal_radical O D ^ (k + 1), r * (x : L) ∈ O) →
      ∀ x ∈ denominator_ideal_radical O D ^ k, r * (x : L) ∈ O := by
    intro k hk x hx
    apply hle
    intro j hj
    obtain ⟨integral_closure_radical, radical_mem⟩ := (mem_integral_closure_iff_radical O D).1 hj
    have h_rxj_in_o : r * x * j ∈ O := by
      rw [mul_assoc]
      exact hk (x * ⟨j, integral_closure_radical⟩) (by rw [pow_succ]; exact Ideal.mul_mem_mul hx radical_mem)
    obtain ⟨_, n, c, hc, hjn⟩ := hj
    refine ⟨h_rxj_in_o, 2 * n, D • ((r * x) ^ (2 * n) * c ^ 2),
      hint _ (((hr.mul (h_is_integral_6 _ x.2)).pow _).mul ((h_is_integral_6 c hc).pow 2)), ?_⟩
    rw [mul_pow, pow_mul' j 2 n, hjn]
    simp only [Algebra.smul_def]
    ring
  have base : ∀ x ∈ denominator_ideal_radical O D ^ N, r * (x : L) ∈ O := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := span_element_is_scalar_multiple O D (hN hx)
    rw [hxc, mul_smul_comm]
    exact hint _ (hr.mul (h_is_integral_6 c hc))
  have down : ∀ i k, k + i = N → ∀ x ∈ denominator_ideal_radical O D ^ k, r * (x : L) ∈ O := by
    intro i
    induction i with
    | zero => intro k hk; rw [add_zero] at hk; subst hk; exact base
    | succ i ih => intro k hk; exact step k (ih (k + 1) (by omega))
  simpa using down N 0 (zero_add N) 1 (by simp)

end prime_factorization_bound_property

theorem integral_closure_extension_exists : integral_closure_extension_bounded_integral_presentation := by
  intro τ L _ _ _ _ _ _ O D hfg hD hint
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD)
  exact ⟨integral_closure_subalgebra_bounded_integral_presentation O D, integral_closure_subalgebra_carrier_eq O D, O_le_integral_closure_subalgebra O D, integral_closure_fg O D hfg hD',
    integral_closure_is_noetherian_module O D hfg hD', fun hle => integral_element_in_O O D hfg hint hle⟩

end bounded_height_framework_2.bounded_integral_presentation
