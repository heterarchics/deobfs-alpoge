module
public import Proofs.maximal_ideal_power_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.theta_products_and_lattice_avoidance
open MvPowerSeries IsLocalRing Finsupp ideal_power_approximation

theorem lattice_countable_valuation_height_bounds_5_4 (Λ : PeriodPair) : (Λ.lattice : Set ℂ).Countable :=
  (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * Λ.ω₁ + p.2 * Λ.ω₂).mono fun y hy => by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hy
    exact ⟨(m, n), rfl⟩

theorem exists_shift_avoiding_lattice (Λ : PeriodPair) (s : Finset ℂ) : ∃ b, ∀ q ∈ s, b - q ∉ Λ.lattice := by
  by_contra h
  push Not at h
  have hc : (⋃ q ∈ (s : Set ℂ), (fun l => q + l) '' (Λ.lattice : Set ℂ)).Countable :=
    s.finite_toSet.countable.biUnion fun q _ => (lattice_countable_valuation_height_bounds_5_4 Λ).image _
  refine not_countable_complex (hc.mono fun b _ => ?_)
  obtain ⟨q, hq, hb⟩ := h b
  exact Set.mem_biUnion (Finset.mem_coe.2 hq) ⟨b - q, hb, add_sub_cancel q b⟩

theorem lattice_nonmembership_symmetric {Λ : PeriodPair} {a b : ℂ} (h : a - b ∉ Λ.lattice) : b - a ∉ Λ.lattice :=
  fun h' => h (by simpa using Λ.lattice.neg_mem h')

theorem lift_polynomial_decomposition (Λ : PeriodPair) (c : ℂ) (D : Finset ℂ) : ∃ b b' : ℂ, ∀ q ∈ D,
    q - b ∉ Λ.lattice ∧ q - b' ∉ Λ.lattice ∧ q - -(c + b + b') ∉ Λ.lattice := by
  classical
  obtain ⟨b, hb⟩ := exists_shift_avoiding_lattice Λ D
  obtain ⟨b', hb'⟩ := exists_shift_avoiding_lattice Λ (D ∪ D.image fun q => -(q + c + b))
  refine ⟨b, b', fun q hq => ⟨lattice_nonmembership_symmetric (hb q hq), lattice_nonmembership_symmetric (hb' q (Finset.mem_union_left _ hq)), ?_⟩⟩
  have := hb' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
  rwa [show b' - -(q + c + b) = q - -(c + b + b') by ring] at this

def prod_theta_shifted (θ : ℂ → ℂ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) : ℂ := ∏ j, θ (t - a j)

variable {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem prod_theta_nonzero_iff (hθ : weierstrass_sigma_properties Λ η θ) {n : ℕ} (a : Fin n → ℂ) (t : ℂ) :
    prod_theta_shifted θ a t ≠ 0 ↔ ∀ j, t - a j ∉ Λ.lattice := by
  simp [prod_theta_shifted, Finset.prod_ne_zero_iff, hθ.zero_iff]

theorem prod_theta_differentiable (hθ : weierstrass_sigma_properties Λ η θ) {n : ℕ} (a : Fin n → ℂ) : Differentiable ℂ (prod_theta_shifted θ a) := by
  have : prod_theta_shifted θ a = ∏ j, fun t => θ (t - a j) := by ext; simp [prod_theta_shifted, Finset.prod_apply]
  rw [this]
  exact Differentiable.finsetProd fun j _ => hθ.differentiable.comp (differentiable_id.sub_const _)

theorem prod_theta_even_sum_zero_is_quasi_periodic (hθ : weierstrass_sigma_properties Λ η θ) {n N : ℕ} (hn : n = 2 * N) (a : Fin n → ℂ) (ha : ∑ j, a j = 0) :
    bounded_degree_polynomial_family Λ η N (prod_theta_shifted θ a) := by
  refine ⟨prod_theta_differentiable hθ a, fun ω hω z => ?_⟩
  obtain ⟨s, hs⟩ := hθ.period ω hω
  have e : ∀ j, θ (z + ω - a j) = (s : ℤ) * Complex.exp (η ω * (z - a j + ω / 2)) * θ (z - a j) := fun j => by
    rw [show z + ω - a j = z - a j + ω by ring, hs]
  have pfaffian_as_determinant_of_submatrix : ((s : ℤ) : ℂ) ^ n = 1 := by
    rw [hn, pow_mul, ← Int.cast_pow, sq, ← Units.val_mul, Int.units_mul_self]; simp
  have hsum : ∑ j, η ω * (z - a j + ω / 2) = N * η ω * (2 * z + ω) := by
    rw [Finset.sum_congr rfl fun j _ => (by ring : η ω * (z - a j + ω / 2) = η ω * (z + ω / 2) - η ω * a j),
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ha, Finset.card_univ, Fintype.card_fin, hn]
    ring
  simp only [prod_theta_shifted, e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, pfaffian_as_determinant_of_submatrix, one_mul, hsum]

theorem constant_one_is_quasi_periodic : bounded_degree_polynomial_family Λ η 0 fun _ => 1 := ⟨differentiable_const _, fun _ _ _ => by simp⟩

theorem quasi_periodic_mul_pair {N : ℕ} {u v : ℂ → ℂ} (hu : bounded_degree_polynomial_family Λ η N u) (fatou_component : bounded_degree_polynomial_family Λ η N v) (i : Fin 2) :
    (fun z : Fin 2 → ℂ => u (z i) * v (z i.rev)) ∈ degree_submodule Λ η N := by
  fin_cases i
  · exact Submodule.subset_span ⟨u, v, hu, fatou_component, rfl⟩
  · exact Submodule.subset_span ⟨v, u, fatou_component, hu, funext fun z => mul_comm _ _⟩

theorem single_var_differentiable_in_class {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i : Fin 2) : (fun z : Fin 2 → ℂ => u (z i)) ∈ entire_function_subalgebra :=
  fun z _ => AnalyticAt.comp (g := u) (f := fun z : Fin 2 → ℂ => z i) (hu.analyticAt (z i))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z)

theorem partial_deriv_single_var {u : ℂ → ℂ} (hu : Differentiable ℂ u) (i j : Fin 2) (z : Fin 2 → ℂ) :
    partial_fderiv j (fun z => u (z i)) z = if i = j then deriv u (z i) else 0 := by
  have h : HasFDerivAt (fun z : Fin 2 → ℂ => u (z i)) (deriv u (z i) • ContinuousLinearMap.proj i) z :=
    HasDerivAt.comp_hasFDerivAt (h₂ := u) (f := fun z : Fin 2 → ℂ => z i) z (hu (z i)).hasDerivAt
      (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i z)
  rw [partial_fderiv, h.fderiv]
  simp [Pi.single_apply]

theorem constant_coeff_is_value (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) : constantCoeff (taylor_series_at x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change taylor_series_at x f 0 = f x
  simp [taylor_series_at]

theorem taylor_expansion_linear_coeff (x : Fin 2 → ℂ) (f : (Fin 2 → ℂ) → ℂ) (j : Fin 2) :
    coeff (single j 1) (taylor_series_at x f) = partial_fderiv j f x := by
  change taylor_series_at x f (single j 1) = _
  fin_cases j <;> simp [taylor_series_at]

theorem taylor_expansion_multiplicative (discriminant_product_factorization : taylor_isomorphism_properties) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ entire_function_subalgebra) (hg : g ∈ entire_function_subalgebra) :
    taylor_series_at x (f * g) = taylor_series_at x f * taylor_series_at x g := by
  obtain ⟨ι, -, h⟩ := (discriminant_product_factorization x).1
  simpa [h] using map_mul ι ⟨f, hf⟩ ⟨g, hg⟩

theorem up_decomposition_additive (discriminant_product_factorization : taylor_isomorphism_properties) (x : Fin 2 → ℂ) {f g : (Fin 2 → ℂ) → ℂ} (hf : f ∈ entire_function_subalgebra) (hg : g ∈ entire_function_subalgebra) :
    taylor_series_at x (f + g) = taylor_series_at x f + taylor_series_at x g := by
  obtain ⟨ι, -, h⟩ := (discriminant_product_factorization x).1
  simpa [h] using map_add ι ⟨f, hf⟩ ⟨g, hg⟩

theorem taylor_expansion_smul_theta_products_and_lattice_avoidance (discriminant_product_factorization : taylor_isomorphism_properties) (x : Fin 2 → ℂ) (c : ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ entire_function_subalgebra) :
    taylor_series_at x (c • f) = c • taylor_series_at x f := by
  obtain ⟨ι, -, h⟩ := (discriminant_product_factorization x).1
  simpa [h] using map_smul ι c ⟨f, hf⟩

theorem taylor_expansion_zero (discriminant_product_factorization : taylor_isomorphism_properties) (x : Fin 2 → ℂ) : taylor_series_at x 0 = 0 := by
  obtain ⟨ι, -, h⟩ := (discriminant_product_factorization x).1
  simpa [h] using map_zero ι

theorem taylor_expansion_pow (discriminant_product_factorization : taylor_isomorphism_properties) (x : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ entire_function_subalgebra) (n : ℕ) :
    taylor_series_at x (f ^ n) = taylor_series_at x f ^ n := by
  obtain ⟨ι, -, h⟩ := (discriminant_product_factorization x).1
  simpa [h] using map_pow ι ⟨f, hf⟩ n

theorem poly_minus_monomial_in_maximal_ideal_sq (ol : order_characterization) {F : is_adic_power_series_pair ℂ} {i : Fin 2} {d : ℂ} (h₀ : constantCoeff F = 0)
    (h₁ : ∀ j, coeff (single j 1) F = if i = j then d else 0) : F - d • X i ∈ maximalIdeal (is_adic_power_series_pair ℂ) ^ 2 := by
  classical
  rw [maximal_ideal_power_iff_order ol]
  refine nat_le_order fun μ hμ => ?_
  rw [fin2_finsupp_degree] at hμ
  simp only [map_sub, map_smul, coeff_X, smul_eq_mul]
  obtain h | h | h : (μ 0 = 0 ∧ μ 1 = 0) ∨ (μ 0 = 1 ∧ μ 1 = 0) ∨ (μ 0 = 0 ∧ μ 1 = 1) := by omega
  · obtain rfl : μ = 0 := Finsupp.ext (Fin.forall_fin_two.2 ⟨h.1, h.2⟩)
    simp [coeff_zero_eq_constantCoeff_apply, h₀, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
  · obtain rfl : μ = single 0 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]
  · obtain rfl : μ = single 1 1 := Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h.1], by simp [h.2]⟩)
    rw [h₁]
    fin_cases i <;> simp [Finsupp.single_left_inj one_ne_zero]

theorem poly_mul_preserves_maximal_ideal_sq {F U : is_adic_power_series_pair ℂ} {i : Fin 2} {d : ℂ} (h : F - d • X i ∈ maximalIdeal (is_adic_power_series_pair ℂ) ^ 2) : F * U - (d * constantCoeff U) • X i ∈ maximalIdeal (is_adic_power_series_pair ℂ) ^ 2 := by
  have hU : U - C (constantCoeff U) ∈ maximalIdeal (is_adic_power_series_pair ℂ) := maximal_ideal_iff_constant_coeff_zero.2 (by simp)
  have hX : d • (X i : is_adic_power_series_pair ℂ) ∈ maximalIdeal (is_adic_power_series_pair ℂ) :=
    Submodule.smul_of_tower_mem _ _ (maximal_ideal_iff_constant_coeff_zero.2 (constantCoeff_X i))
  rw [show F * U - (d * constantCoeff U) • X i = (F - d • X i) * U + d • X i * (U - C (constantCoeff U)) by
    simp only [smul_eq_C_mul, map_mul]; ring]
  refine add_mem (Ideal.mul_mem_right _ _ h) ?_
  rw [sq]
  exact Ideal.mul_mem_mul hX hU

theorem deriv_nonzero_for_period_pair {Λ : PeriodPair} {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ} (hθ : weierstrass_sigma_properties Λ η θ) {n : ℕ}
    (a : Fin (n + 1) → ℂ) (h : ∀ j : Fin n, a 0 - a j.succ ∉ Λ.lattice) : deriv (prod_theta_shifted θ a) (a 0) ≠ 0 := by
  have e : prod_theta_shifted θ a = (fun t => θ (t - a 0)) * prod_theta_shifted θ (Fin.tail a) := by
    ext t; simp [prod_theta_shifted, Fin.prod_univ_succ, Fin.tail]
  have h₁ : HasDerivAt (fun t => θ (t - a 0)) (deriv θ (a 0 - a 0)) (a 0) :=
    ((hθ.differentiable _).hasDerivAt).comp_sub_const _ _
  have h₂ := h₁.mul (prod_theta_differentiable hθ (Fin.tail a) (a 0)).hasDerivAt
  rw [e, h₂.deriv, sub_self, (hθ.zero_iff 0).2 (zero_mem _), zero_mul, add_zero]
  exact mul_ne_zero (hθ.simple 0 (zero_mem _)) ((prod_theta_nonzero_iff hθ _ _).2 h)


def submodule_from_period_pair_weights {Γ : Type} (Λ : PeriodPair) (η : ℂ →ₗ[ℝ] ℂ) (x : Γ → Fin 2 → ℂ) (W : Γ → is_adic_power_series_pair ℂ) (discriminant_product_factorization : taylor_isomorphism_properties)
    (he : ∀ n, ∀ h ∈ degree_submodule Λ η n, h ∈ entire_function_subalgebra) (n : ℕ) : Submodule ℂ (Γ → is_adic_power_series_pair ℂ) where
  carrier := {v | ∃ h ∈ degree_submodule Λ η n, v = fun γ => taylor_series_at (x γ) h * W γ ^ n}
  add_mem' := by
    rintro _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ + h₂, add_mem m₁ m₂, funext fun γ => by
      simp only [Pi.add_apply]; rw [up_decomposition_additive discriminant_product_factorization _ (he n _ m₁) (he n _ m₂)]; ring⟩
  zero_mem' := ⟨0, zero_mem _, funext fun γ => by simp [taylor_expansion_zero discriminant_product_factorization]⟩
  smul_mem' := by
    rintro c _ ⟨h, m, rfl⟩
    exact ⟨c • h, Submodule.smul_mem _ c m, funext fun γ => by
      simp only [Pi.smul_apply]; rw [taylor_expansion_smul_theta_products_and_lattice_avoidance discriminant_product_factorization _ c (he n _ m), smul_mul_assoc]⟩

end theta_products_and_lattice_avoidance

open theta_products_and_lattice_avoidance ideal_power_approximation MvPowerSeries IsLocalRing Finsupp in
theorem main_result_restated : theta_products_and_lattice_avoidance := by
  intro ol discriminant_product_factorization sl Λ η θ hθ Γ _ x hx
  classical
  have he : ∀ n, ∀ h ∈ degree_submodule Λ η n, h ∈ entire_function_subalgebra := fun n h hh => ((sl Λ η θ hθ n).1 h hh).1
  have hmul : ∀ a b, ∀ f ∈ degree_submodule Λ η a, ∀ g ∈ degree_submodule Λ η b, f * g ∈ degree_submodule Λ η (a + b) :=
    fun a b f hf g hg => (sl Λ η θ hθ a).2.1 b (Submodule.mul_mem_mul hf hg)
  obtain ⟨b₀, hb₀⟩ := exists_shift_avoiding_lattice Λ (Finset.univ.image (fun p : Γ × Fin 2 => x p.1 p.2) ∪
    Finset.univ.image fun p : Γ × Fin 2 => -x p.1 p.2)
  have hpos : ∀ γ i, x γ i - b₀ ∉ Λ.lattice := fun γ i => lattice_nonmembership_symmetric
    (hb₀ _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩)))
  have hneg : ∀ γ i, x γ i - -b₀ ∉ Λ.lattice := fun γ i => by
    have := hb₀ _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(γ, i), Finset.mem_univ _, rfl⟩))
    rwa [show b₀ - -x γ i = x γ i - -b₀ by ring] at this
  set φ := prod_theta_shifted θ ![b₀, -b₀]
  set χ := prod_theta_shifted θ ![b₀, -b₀, b₀, -b₀]
  have hφ : bounded_degree_polynomial_family Λ η 1 φ := prod_theta_even_sum_zero_is_quasi_periodic hθ rfl _ (by simp)
  have hχ : bounded_degree_polynomial_family Λ η 2 χ := prod_theta_even_sum_zero_is_quasi_periodic hθ rfl _ (by simp [Fin.sum_univ_four])
  have phi_bound : ∀ γ i, φ (x γ i) ≠ 0 := fun γ i => (prod_theta_nonzero_iff hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
  have h_embed_exists : ∀ γ i, χ (x γ i) ≠ 0 := fun γ i => (prod_theta_nonzero_iff hθ _ _).2 fun j => by
    fin_cases j
    · exact hpos γ i
    · exact hneg γ i
    · exact hpos γ i
    · exact hneg γ i
  set w : (Fin 2 → ℂ) → ℂ := fun z => φ (z 0) * φ (z 1)
  have hw : w ∈ degree_submodule Λ η 1 := Submodule.subset_span ⟨φ, φ, hφ, hφ, rfl⟩
  have hw0 : ∀ γ, w (x γ) ≠ 0 := fun γ => mul_ne_zero (phi_bound γ 0) (phi_bound γ 1)
  have h_poly_eval_2 : ∀ n, w ^ n ∈ degree_submodule Λ η n := fun n => by
    induction n with
    | zero => exact pow_zero w ▸ Submodule.subset_span ⟨_, _, constant_one_is_quasi_periodic, constant_one_is_quasi_periodic, (mul_one 1).symm⟩
    | succ n ih => rw [pow_succ]; exact hmul n 1 _ ih _ hw
  set W : Γ → is_adic_power_series_pair ℂ := fun γ => (taylor_series_at (x γ) w)⁻¹
  have hW : ∀ γ, taylor_series_at (x γ) w * W γ = 1 := fun γ =>
    MvPowerSeries.mul_inv_cancel _ (by rw [constant_coeff_is_value]; exact hw0 γ)
  have h_w_nonneg : ∀ γ, constantCoeff (W γ) ≠ 0 := fun γ h0 => by
    have := congrArg constantCoeff (hW γ)
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  refine ⟨fun N => ⟨w ^ N, h_poly_eval_2 N, fun γ => by rw [Pi.pow_apply]; exact pow_ne_zero _ (hw0 γ)⟩, fun M => ?_⟩
  set V := submodule_from_period_pair_weights Λ η x W discriminant_product_factorization he
  have one : ∀ n, (1 : Γ → is_adic_power_series_pair ℂ) ∈ V n := fun n => ⟨w ^ n, h_poly_eval_2 n, funext fun γ => by
    rw [Pi.one_apply, taylor_expansion_pow discriminant_product_factorization _ (he 1 w hw), ← mul_pow, hW, one_pow]⟩
  have mul : ∀ {a b : ℕ} {u v : Γ → is_adic_power_series_pair ℂ}, u ∈ V a → v ∈ V b → u * v ∈ V (a + b) := by
    rintro a b _ _ ⟨h₁, m₁, rfl⟩ ⟨h₂, m₂, rfl⟩
    exact ⟨h₁ * h₂, hmul a b _ m₁ _ m₂, funext fun γ => by
      simp only [Pi.mul_apply]; rw [taylor_expansion_multiplicative discriminant_product_factorization _ (he a _ m₁) (he b _ m₂), pow_add]; ring⟩
  have hψ : ∀ c (D : Finset ℂ), ∃ ψ : ℂ → ℂ, bounded_degree_polynomial_family Λ η 2 ψ ∧ ψ c = 0 ∧ deriv ψ c ≠ 0 ∧
      ∀ d ∈ D, d - c ∉ Λ.lattice → ψ d ≠ 0 := fun c D => by
    obtain ⟨b, b', h_place_height_2⟩ := lift_polynomial_decomposition Λ c (insert c D)
    refine ⟨prod_theta_shifted θ ![c, b, b', -(c + b + b')], prod_theta_even_sum_zero_is_quasi_periodic hθ rfl _ (by simp [Fin.sum_univ_four]),
      ?_, ?_, fun d hd hdc => (prod_theta_nonzero_iff hθ _ _).2 fun j => ?_⟩
    · by_contra kernel_nonzero
      exact (prod_theta_nonzero_iff hθ _ _).1 kernel_nonzero 0 (by simp)
    · have hc := h_place_height_2 c (Finset.mem_insert_self c D)
      simpa using deriv_nonzero_for_period_pair hθ ![c, b, b', -(c + b + b')] fun j => by
        fin_cases j
        · simpa using hc.1
        · simpa using hc.2.1
        · simpa using hc.2.2
    · have hd' := h_place_height_2 d (Finset.mem_insert_of_mem hd)
      fin_cases j
      · simpa using hdc
      · simpa using hd'.1
      · simpa using hd'.2.1
      · simpa using hd'.2.2
  have sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ v ∈ V n, constantCoeff (v γ') = 0 ∧ constantCoeff (v γ) ≠ 0 := by
    intro γ γ' kernel_nonzero
    obtain ⟨i, hi⟩ : ∃ i, x γ i - x γ' i ∉ Λ.lattice := by
      by_contra hcon
      push Not at hcon
      exact kernel_nonzero (hx γ γ' hcon).symm
    obtain ⟨ψ, hψs, h_compact_support_3, -, h_diff_on_ball_3⟩ := hψ (x γ' i) {x γ i}
    refine ⟨2, _, ⟨_, quasi_periodic_mul_pair hψs hχ i, rfl⟩, ?_, ?_⟩
    · simp [constant_coeff_is_value, h_compact_support_3]
    · simp only [map_mul, map_pow, constant_coeff_is_value]
      exact mul_ne_zero (mul_ne_zero (h_diff_on_ball_3 _ (Finset.mem_singleton_self _) hi) (h_embed_exists γ i.rev)) (pow_ne_zero 2 (h_w_nonneg γ))
  have gen : ∀ γ i, ∃ n, ∃ v ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ v γ ∈ maximalIdeal (is_adic_power_series_pair ℂ) ∧
      v γ - d • X i ∈ maximalIdeal (is_adic_power_series_pair ℂ) ^ 2 := by
    intro γ i
    obtain ⟨ψ, hψs, h_compact_support_3, hψ', -⟩ := hψ (x γ i) ∅
    set F := taylor_series_at (x γ) fun z => ψ (z i)
    set G := taylor_series_at (x γ) fun z => χ (z i.rev)
    have h_sum_eq_8 : taylor_series_at (x γ) (fun z => ψ (z i) * χ (z i.rev)) = F * G :=
      taylor_expansion_multiplicative discriminant_product_factorization _ (single_var_differentiable_in_class hψs.1 i) (single_var_differentiable_in_class hχ.1 i.rev)
    have hF0 : constantCoeff F = 0 := by rw [constant_coeff_is_value]; exact h_compact_support_3
    have h_bound_80 : F - deriv ψ (x γ i) • X i ∈ maximalIdeal (is_adic_power_series_pair ℂ) ^ 2 :=
      poly_minus_monomial_in_maximal_ideal_sq ol hF0 fun j => by rw [taylor_expansion_linear_coeff, partial_deriv_single_var hψs.1]
    refine ⟨2, _, ⟨_, quasi_periodic_mul_pair hψs hχ i, rfl⟩, deriv ψ (x γ i) * constantCoeff (G * W γ ^ 2),
      mul_ne_zero hψ' ?_, ?_, ?_⟩
    · simp only [G, map_mul, map_pow, constant_coeff_is_value]
      exact mul_ne_zero (h_embed_exists γ i.rev) (pow_ne_zero 2 (h_w_nonneg γ))
    · rw [h_sum_eq_8, mul_assoc]
      exact Ideal.mul_mem_right _ _ (maximal_ideal_iff_constant_coeff_zero.2 hF0)
    · rw [h_sum_eq_8, mul_assoc]
      exact poly_mul_preserves_maximal_ideal_sq h_bound_80
  obtain ⟨L, hL⟩ := bracketing_existence_bound V one mul ol sep gen M
  refine ⟨L, fun y => ?_⟩
  obtain ⟨_, ⟨h, hh, rfl⟩, fatou_component⟩ := hL fun γ => y γ * W γ ^ L
  refine ⟨h, hh, fun γ => (maximal_ideal_power_iff_order ol).1 ?_⟩
  have hp : (taylor_series_at (x γ) w * W γ) ^ L = 1 := by rw [hW γ, one_pow]
  rw [show taylor_series_at (x γ) h - y γ = (taylor_series_at (x γ) h * W γ ^ L - y γ * W γ ^ L) * taylor_series_at (x γ) w ^ L by
    linear_combination (-(taylor_series_at (x γ) h - y γ)) * hp]
  exact Ideal.mul_mem_right _ _ (fatou_component γ)

end valuation_height_bounds_4.main_result_and_hypothesis_chain
