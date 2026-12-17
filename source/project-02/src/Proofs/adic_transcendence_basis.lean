import Proofs.germ_height_bound

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum
open diophantine_approximation_height_bounds (sub_fin_succ)

namespace lift_preserves_property_5

theorem eval_vanishes_monotone {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem L_le_size_L (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := L)).le)

theorem pair_gives_transcendence_basis {K ι : Type} [Field K] [CharZero K] {τ : ι → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, bounded_dependence_with_constant g τ f) :
    IsTranscendenceBasis ℚ τ := by
  refine hτ.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f => ?_⟩
  obtain ⟨g, H, hH, -, hz⟩ := h f
  by_contra hf
  have hi := (hτ.option_iff_transcendental f).2 hf
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hi (by rw [MvPolynomial.aeval_map_algebraMap, hz, map_zero])
  exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    (by rw [h0, map_zero]))

theorem pair_size_bound {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}
    (𝒜 : V.extended_polynomial_valuation_conditions q s) : V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

theorem affine_open_tuple_generates {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ}
    (𝒜 : V.extended_polynomial_valuation_conditions q s) {x : V.X} {i : Fin (q + 1)} (hx : x ∈ (𝒜.U i).1) (j : Fin s) :
    formally_rational_at_point x (𝒜.t i j) :=
  (𝒜.psi_eval_dense_set_cover_map i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem factorial_power_dvd_factorial (m : ℕ) : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul_right (factorial_power_dvd_factorial m k) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem lcm_dvd_under_bound {S M : ℕ} (h : S * 2 ^ S ≤ M) :
    ((lift_scale_factor 1 S : ℕ+) : ℕ) ∣ ((nat_factorial M : ℕ+) : ℕ) := by
  rw [lift_scale_factor, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
  exact (factorial_power_dvd_factorial _ S).trans (Nat.factorial_dvd_factorial h)

theorem bound_monotone_in_divisibility_height_bound_valuation_framework (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F)
    {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => N'.ne_zero (by rw [hc, h₀, mul_zero])
  have hN : N' = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem add_two_le_pow_two {y : ℕ} (hy : 2 ≤ y) : y + 2 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

theorem tower_bound_inequality_transcendence_basis_and_adic_bounds (g : ℕ) :
    g + 1 + threshold_power (g + 1) 5 + 1 ≤ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5) := by
  have hc : threshold_power (g + 1) 5 = 10 ^ 15 * (g + 2) ^ 5 := by simp only [threshold_power]; ring
  have h₁ : (g + 2) ^ 5 ≤ 32 * (g + 1) ^ 5 :=
    calc (g + 2) ^ 5 ≤ (2 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (g + 1) ^ 5 := by ring
  have h₂ : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  set y := 10 ^ 16 * (g + 1) ^ 5 with hy
  have h₃ : g + 1 + threshold_power (g + 1) 5 + 1 ≤ 4 * y := by
    rw [hc, hy]; nlinarith
  have h₄ : 2 ≤ y := by
    rw [hy]; nlinarith
  have h₅ : 4 * y < 2 ^ (y + 2) :=
    calc 4 * y < 4 * 2 ^ y := by have := Nat.lt_two_pow_self (n := y); omega
      _ = 2 ^ (y + 2) := by rw [pow_add]; norm_num [mul_comm]
  exact h₃.trans (h₅.le.trans (Nat.pow_le_pow_right (by norm_num) (add_two_le_pow_two h₄)))

theorem size_times_pow_le_bound (g : ℕ) :
    size (g + 1 + threshold_power (g + 1) 5) * 2 ^ size (g + 1 + threshold_power (g + 1) 5) ≤ threshold_function_def g := by
  set m := g + 1 + threshold_power (g + 1) 5
  have hm := tower_bound_inequality_transcendence_basis_and_adic_bounds g
  have h₁ : size m * 2 ^ size m ≤ 2 ^ (2 * size m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := size m)).le
  have h₂ : 2 * size m ≤ 2 ^ 2 ^ (m + 1) := by
    have h := Nat.one_le_two_pow (n := m)
    calc 2 * size m = 2 ^ (2 ^ m + 1) := by rw [size, pow_succ']
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
  have h₃ : size m * 2 ^ size m ≤ 2 ^ 2 ^ 2 ^ (m + 1) :=
    h₁.trans (Nat.pow_le_pow_right (by norm_num) h₂)
  refine h₃.trans ?_
  change _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) hm))

end lift_preserves_property_5

open lift_preserves_property_5 in
theorem main_theorem_48 : lift_preserves_property_5 := by
  intro hL hD hP hA hB g k _ _ V q s 𝒜 hsize F _ _ _ P h_product_bound_4
  obtain ⟨z, element_in_b, h_z_in_analytic, hloc, fraction_surj⟩ := hP k V F P
  obtain ⟨hτ, shift_deriv, homogeneous_poly_deriv_at_zero⟩ := hD k V 𝒜.τ 𝒜.independent
  have hreg : ∀ i j, 𝒜.t i j ∈ z.A := fun i j => (h_z_in_analytic _).2 (affine_open_tuple_generates 𝒜 (h_product_bound_4 i) j)
  let 𝒢 : Germ F :=
    { K := V.K
      s := V.dim
      T := 𝒜.τ
      basis := pair_gives_transcendence_basis 𝒜.independent hτ
      D := fun i => shift_deriv i
      dual := fun i j => by
        rw [homogeneous_poly_deriv_at_zero]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      z := z
      isLocal := hloc
      fraction_ring_representation := fraction_surj
      mem := fun i => hreg 0 (𝒜.base i) }
  have hdim : V.dim ≤ s := pair_size_bound 𝒜
  have hqs : q + s ≤ g := hsize.1
  have hS := size_times_pow_le_bound g
  have log_height_upper_bound_height_bounds_and_monotonicity : size (g + 1 + threshold_power (g + 1) 5) ≤ threshold_function_def g :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hS
  by_cases hR : 𝒢.valuation_compatibility_state_machine_expansion (g + 1) 2 (g + 1) 1
  · right
    intro w i h_w_lt_one j
    have h_intro_var_40 : ∀ i j, 𝒢.is_wth_power_form 2 (g + 1) (𝒜.t i j) := fun i j => by
      obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hsize.2 i j
      have hg : g ≤ size (g + 1) := (Nat.le_succ g).trans (L_le_size_L _)
      exact ⟨hreg i j, H, hH,
        ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩
    obtain ⟨i₀, hi₀⟩ := hB F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t hR (by omega)
      (fun i j => ⟨𝒜.ne_zero i j, h_intro_var_40 i j⟩) (hA k V q s 𝒜 shift_deriv homogeneous_poly_deriv_at_zero).1 w
    have hB₁ : 1 ≤ w.bound (lift_scale_factor 1 (size (g + 1 + threshold_power (g + 1) 5))) := ((hL F).2.1 w _ 1).1
    refine (h_w_lt_one.2 i₀ (h_product_bound_4 i₀) _ hB₁ (fun j => ?_) j).trans
      (bound_monotone_in_divisibility_height_bound_valuation_framework hL w (lcm_dvd_under_bound hS))
    rw [← element_in_b]
    exact hi₀ j
  · left
    have hex : ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧
        height_bound_implications.algebraic_height_bounds_4.MainHypothesis 2 (size (g + 1 + threshold_power (g + 1) 1)) H ∧
          MvPolynomial.aeval (z.val ∘ 𝒜.τ) H = 0 := by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      exact hR ⟨show V.dim ≤ g + 1 by omega, le_rfl, le_rfl, fun H h₀ hs => kernel_nonzero H h₀ hs⟩
    obtain ⟨H, h₀, ⟨hd, hc⟩, hz⟩ := hex
    have hle : size (g + 1 + threshold_power (g + 1) 1) ≤ threshold_function_def g :=
      (size_monotone_inductive_step_arithmetic (by
        have : threshold_power (g + 1) 1 ≤ threshold_power (g + 1) 5 := by
          unfold threshold_power; exact Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)).trans log_height_upper_bound_height_bounds_and_monotonicity
    refine eval_vanishes_monotone hle ⟨H, h₀, ⟨hd, hc⟩, ?_⟩
    rw [← element_in_b]
    exact hz

end bounded_height_framework.V.height_bound_roth_theorem
