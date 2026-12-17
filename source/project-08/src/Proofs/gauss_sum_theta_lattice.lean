module
public import Proofs.bivariate_series_derivatives
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.modular_invariant_vanishing
open PeriodPair Filter Topology

variable {Λ : PeriodPair} {p : ℕ}

theorem lattice_divisibility_by_p (hp : p ≠ 0) (x y : ℤ) :
    ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p ∈ Λ.lattice ↔ (x : ZMod p) = 0 ∧ (y : ZMod p) = 0 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have key : ∀ z : ℤ, ((z : ℚ) / p).den = 1 ↔ (z : ZMod p) = 0 := by
    intro z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Rat.den_eq_one_iff]
    constructor
    · intro h
      refine ⟨((z : ℚ) / p).num, ?_⟩
      have h2 : (z : ℚ) = p * ((z : ℚ) / p).num := by rw [h]; field_simp
      exact_mod_cast h2
    · rintro ⟨k, rfl⟩
      have : ((((p : ℤ) * k : ℤ) : ℚ) / p) = (k : ℚ) := by push_cast; field_simp
      rw [this, Rat.num_intCast]
  have e : ((x : ℂ) * Λ.ω₁ + y * Λ.ω₂) / p = (((x : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ + (((y : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
    push_cast; ring
  rw [e, mul_ω₁_add_mul_ω₂_mem_lattice, key, key]

theorem map_to_quotient_formula (a : Fin 2 → ZMod p) :
    lattice_point_from_zmod_pair Λ a = ((((a 0).val : ℤ) : ℂ) * Λ.ω₁ + (((a 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
  simp [lattice_point_from_zmod_pair]

theorem scaled_map_in_lattice (hp : p ≠ 0) (a : Fin 2 → ZMod p) :
    (p : ℂ) * lattice_point_from_zmod_pair Λ a ∈ Λ.lattice := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [lattice_point_from_zmod_pair, mul_div_cancel₀ _ hp']
  have h := add_mem (Submodule.smul_mem Λ.lattice ((a 0).val : ℤ) Λ.ω₁_mem_lattice)
    (Submodule.smul_mem Λ.lattice ((a 1).val : ℤ) Λ.ω₂_mem_lattice)
  simpa [zsmul_eq_mul] using h

theorem map_injective_mod_lattice [NeZero p] {a b : Fin 2 → ZMod p}
    (h : lattice_point_from_zmod_pair Λ a - lattice_point_from_zmod_pair Λ b ∈ Λ.lattice) : a = b := by
  have e : lattice_point_from_zmod_pair Λ a - lattice_point_from_zmod_pair Λ b = ((((a 0).val - (b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val - (b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    rw [map_to_quotient_formula, map_to_quotient_formula]; push_cast; ring
  rw [e, lattice_divisibility_by_p (NeZero.ne p)] at h
  obtain ⟨h0, h1⟩ := h
  push_cast [ZMod.natCast_val, ZMod.cast_id', id] at h0 h1
  funext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

theorem map_additive_mod_lattice [NeZero p] (a b : Fin 2 → ZMod p) :
    lattice_point_from_zmod_pair Λ a + lattice_point_from_zmod_pair Λ b - lattice_point_from_zmod_pair Λ (a + b) ∈ Λ.lattice := by
  have e : lattice_point_from_zmod_pair Λ a + lattice_point_from_zmod_pair Λ b - lattice_point_from_zmod_pair Λ (a + b) =
      ((((a 0).val + (b 0).val - (a 0 + b 0).val : ℤ) : ℂ) * Λ.ω₁ +
      (((a 1).val + (b 1).val - (a 1 + b 1).val : ℤ) : ℂ) * Λ.ω₂) / p := by
    simp only [map_to_quotient_formula, Pi.add_apply]; push_cast; ring
  rw [e, lattice_divisibility_by_p (NeZero.ne p)]
  push_cast [ZMod.natCast_val, ZMod.cast_id', id]
  constructor <;> ring

theorem half_period_not_in_lattice (hodd : p % 2 = 1) (g : Fin 2 → ZMod p) (i : Fin 2) :
    ![Λ.ω₁ / 2, Λ.ω₂ / 2] i + lattice_point_from_zmod_pair Λ g ∉ Λ.lattice := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have odd : ∀ n : ℕ, ((1 / 2 + (n : ℚ) / p : ℚ)).den ≠ 1 := by
    intro n h
    rw [Rat.den_eq_one_iff] at h
    have h2 : ((((1 / 2 + (n : ℚ) / p : ℚ)).num : ℚ)) * (2 * p) = p + 2 * n := by
      rw [h]; field_simp
    have h3 : 2 * ((((1 / 2 + (n : ℚ) / p : ℚ)).num) * p) = (p : ℤ) + 2 * n := by
      have : ((((1 / 2 + (n : ℚ) / p : ℚ)).num * (2 * p) : ℤ) : ℚ) = ((p + 2 * n : ℤ) : ℚ) := by
        push_cast; exact h2
      have := Int.cast_injective this
      linarith
    generalize (((1 / 2 + (n : ℚ) / p : ℚ)).num) * p = m at h3
    omega
  fin_cases i
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 0 + lattice_point_from_zmod_pair Λ g = ((1 / 2 + ((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [lattice_point_from_zmod_pair]; ring
    simp only [Fin.zero_eta] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.1
  · have e : ![Λ.ω₁ / 2, Λ.ω₂ / 2] 1 + lattice_point_from_zmod_pair Λ g = ((((g 0).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₁ +
        ((1 / 2 + ((g 1).val : ℚ) / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp [lattice_point_from_zmod_pair]; ring
    simp only [Fin.mk_one] at e ⊢
    rw [e, mul_ω₁_add_mul_ω₂_mem_lattice]
    exact fun h => odd _ h.2

theorem continuous_eq_off_lattice {u v : ℂ → ℂ} (hu : Continuous u) (boolean_component_weight : Continuous v) (t : ℂ)
    (h : ∀ w, w + t ∉ Λ.lattice → u w = v w) : u = v := by
  have : Countable Λ.lattice := Countable.of_equiv _ Λ.latticeEquivProd.toEquiv.symm
  have hc : ((· + t) ⁻¹' (Λ.lattice : Set ℂ)).Countable :=
    (Set.countable_coe_iff.mp this).preimage (add_left_injective t)
  exact Continuous.ext_on (hc.dense_compl ℝ) hu boolean_component_weight fun w hw => h w hw

def wp_theta_product (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t w : ℂ) : ℂ :=
  Λ.weierstrassP (w + t) * θ (p * w) ^ 2

def term (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) (t : ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (wp_theta_product Λ θ p t) Set.univ

variable {η : ℂ →ₗ[ℝ] ℂ} {θ : ℂ → ℂ}

theorem theta_scaled_analytic (hθ : weierstrass_sigma_properties Λ η θ) (x : ℂ) : AnalyticAt ℂ (fun w => θ (p * w)) x :=
  (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul analyticAt_id)

theorem wp_theta_product_meromorphic_on (hθ : weierstrass_sigma_properties Λ η θ) (t : ℂ) : MeromorphicOn (wp_theta_product Λ θ p t) Set.univ := by
  intro x _
  have h1 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  exact h1.mul ((theta_scaled_analytic hθ x).pow 2).meromorphicAt

theorem wp_theta_product_analytic_off_lattice {t x : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (h : x + t ∉ Λ.lattice) :
    AnalyticAt ℂ (wp_theta_product Λ θ p t) x := by
  have h1 : AnalyticAt ℂ (fun w => Λ.weierstrassP (w + t)) x :=
    (Λ.analyticOnNhd_weierstrassP (x + t) h).comp (f := fun w => w + t) (analyticAt_id.add analyticAt_const)
  exact h1.mul ((theta_scaled_analytic hθ x).pow 2)

theorem wp_theta_product_vanishes_at_lattice {t x : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : meromorphicOrderAt (wp_theta_product Λ θ p t) x = 0 := by
  have hpx : (p : ℂ) * x ∈ Λ.lattice := by
    have := sub_mem (Submodule.smul_mem Λ.lattice (p : ℤ) h) ht
    simpa [zsmul_eq_mul, mul_add] using this
  have h1 : meromorphicOrderAt (fun w => Λ.weierstrassP (w + t)) x = -2 :=
    (meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := Λ.weierstrassP) (c := t)).trans
      (Λ.order_weierstrassP _ h)
  have hA := theta_scaled_analytic (p := p) hθ x
  have hd : deriv (fun w => θ (p * w)) x ≠ 0 := by
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (by exact_mod_cast hp) (hθ.simple _ hpx)
  have h2 : analyticOrderAt (fun w => θ (p * w)) x = 1 :=
    hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((hθ.zero_iff _).2 hpx) hd
  have h_witness_20 : MeromorphicAt (fun w => Λ.weierstrassP (w + t)) x :=
    (meromorphicAt_comp_add_const_iff_meromorphicAt (c := t)).2 (Λ.meromorphic_weierstrassP (x + t))
  rw [show wp_theta_product Λ θ p t =
    (fun w => Λ.weierstrassP (w + t)) * (fun w => θ (p * w)) ^ 2 from rfl,
    meromorphicOrderAt_mul h_witness_20 (hA.meromorphicAt.pow 2), meromorphicOrderAt_pow hA.meromorphicAt,
    hA.meromorphicOrderAt_eq, h2, h1]
  rfl

theorem meromorphic_order_nonneg_of_term {t : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : 0 ≤ meromorphicOrderAt (wp_theta_product Λ θ p t) x := by
  by_cases h : x + t ∈ Λ.lattice
  · rw [wp_theta_product_vanishes_at_lattice hθ hp ht h]
  · rw [(wp_theta_product_analytic_off_lattice hθ h).meromorphicOrderAt_eq]
    cases analyticOrderAt (wp_theta_product Λ θ p t) x <;> simp

theorem term_analytic_at {t : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (x : ℂ) : AnalyticAt ℂ (term Λ θ p t) x := by
  have N := meromorphicNFOn_toMeromorphicNFOn (wp_theta_product Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (wp_theta_product_meromorphic_on hθ t) (Set.mem_univ x)]
  exact meromorphic_order_nonneg_of_term hθ hp ht x

theorem term_differentiable {t : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    Differentiable ℂ (term Λ θ p t) := fun x => (term_analytic_at hθ hp ht x).differentiableAt

theorem factorization_of_weighted_count {t x : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (h : x + t ∉ Λ.lattice) :
    term Λ θ p t x = Λ.weierstrassP (x + t) * θ (p * x) ^ 2 := by
  change toMeromorphicNFOn (wp_theta_product Λ θ p t) Set.univ x = _
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (wp_theta_product_meromorphic_on hθ t) (Set.mem_univ x),
    toMeromorphicNFAt_eq_self.2 (wp_theta_product_analytic_off_lattice hθ h).meromorphicNFAt]
  rfl

theorem term_nonzero_on_lattice {t x : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (h : x + t ∈ Λ.lattice) : term Λ θ p t x ≠ 0 := by
  have N := meromorphicNFOn_toMeromorphicNFOn (wp_theta_product Λ θ p t) Set.univ (Set.mem_univ x)
  refine N.meromorphicOrderAt_eq_zero_iff.1 ?_
  rw [meromorphicOrderAt_toMeromorphicNFOn (wp_theta_product_meromorphic_on hθ t) (Set.mem_univ x)]
  exact wp_theta_product_vanishes_at_lattice hθ hp ht h

theorem term_vanishes_off_lattice {t x : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (hx : (p : ℂ) * x ∈ Λ.lattice)
    (h : x + t ∉ Λ.lattice) : term Λ θ p t x = 0 := by
  rw [factorization_of_weighted_count hθ h, (hθ.zero_iff _).2 hx]
  ring

theorem term_quasi_periodicity {t t' δ : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice)
    (ht' : (p : ℂ) * t' ∈ Λ.lattice) (hδ : (p : ℂ) * δ ∈ Λ.lattice) (h_norm_sq_nonneg : t + δ - t' ∈ Λ.lattice)
    (w : ℂ) : term Λ θ p t (w + δ) =
      Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w := by
  have hc := (term_differentiable hθ hp ht).continuous
  have hc' := (term_differentiable hθ hp ht').continuous
  refine congrFun (continuous_eq_off_lattice (Λ := Λ) (u := fun w => term Λ θ p t (w + δ))
    (v := fun w => Complex.exp (η (p * δ) * (2 * (p * w) + p * δ)) * term Λ θ p t' w)
    (hc.comp (continuous_id.add continuous_const)) (by fun_prop) t' fun w hw => ?_) w
  have hw' : w + δ + t ∉ Λ.lattice := by
    intro hm
    apply hw
    have := sub_mem hm h_norm_sq_nonneg
    rwa [show w + δ + t - (t + δ - t') = w + t' by ring] at this
  rw [factorization_of_weighted_count hθ hw', factorization_of_weighted_count hθ hw]
  obtain ⟨s, hs⟩ := hθ.period _ hδ
  have hP : Λ.weierstrassP (w + δ + t) = Λ.weierstrassP (w + t') := by
    rw [show w + δ + t = w + t' + ((⟨t + δ - t', h_norm_sq_nonneg⟩ : Λ.lattice) : ℂ) by simp; ring,
      Λ.weierstrassP_add_coe]
  have pfaffian_as_determinant_of_submatrix : ((s : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  rw [hP, show (p : ℂ) * (w + δ) = p * w + p * δ by ring, hs, mul_pow, mul_pow, pfaffian_as_determinant_of_submatrix,
    ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem term_is_modular_form_candidate {t : ℂ} (hθ : weierstrass_sigma_properties Λ η θ) (hp : p ≠ 0) (ht : (p : ℂ) * t ∈ Λ.lattice) :
    automorphic_function Λ η (p ^ 2) (term Λ θ p t) := by
  refine ⟨term_differentiable hθ hp ht, fun ω hω z => ?_⟩
  have h_agree_on_omega : (p : ℂ) * ω ∈ Λ.lattice := by
    simpa [zsmul_eq_mul] using Submodule.smul_mem Λ.lattice (p : ℤ) hω
  rw [term_quasi_periodicity hθ hp ht ht h_agree_on_omega (by simpa using hω) z]
  have hη : η (p * ω) = p * η ω := by
    rw [show (p : ℂ) * ω = (p : ℝ) • ω by simp [Complex.real_smul], map_smul, Complex.real_smul]
    simp
  rw [hη]
  push_cast
  ring_nf

def theta_series_sum_theta_product_modular_construction (Λ : PeriodPair) (θ : ℂ → ℂ) (p : ℕ) [NeZero p] (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * (term Λ θ p (lattice_point_from_zmod_pair Λ (m 0)) (z 0) * term Λ θ p (lattice_point_from_zmod_pair Λ (m 1)) (z 1))

variable [NeZero p]

theorem theta_series_in_modular_space_theta_product_modular_construction (hθ : weierstrass_sigma_properties Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    theta_series_sum_theta_product_modular_construction Λ θ p c ∈ automorphic_product_span Λ η (p ^ 2) := by
  have e : theta_series_sum_theta_product_modular_construction Λ θ p c = ∑ m, c m • fun z : Fin 2 → ℂ =>
      term Λ θ p (lattice_point_from_zmod_pair Λ (m 0)) (z 0) * term Λ θ p (lattice_point_from_zmod_pair Λ (m 1)) (z 1) := by
    funext z; simp [theta_series_sum_theta_product_modular_construction, Finset.sum_apply]
  have hp := NeZero.ne p
  rw [e]
  exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, _, term_is_modular_form_candidate hθ hp (scaled_map_in_lattice hp _),
      term_is_modular_form_candidate hθ hp (scaled_map_in_lattice hp _), rfl⟩)

theorem term_vanishes_distinct_shifts (hθ : weierstrass_sigma_properties Λ η θ) {g g' : Fin 2 → ZMod p} (h : g ≠ g') :
    term Λ θ p (lattice_point_from_zmod_pair Λ g) (-lattice_point_from_zmod_pair Λ g') = 0 := by
  refine term_vanishes_off_lattice hθ ?_ fun hm => h (map_injective_mod_lattice (Λ := Λ) ?_)
  · simpa [mul_neg] using neg_mem (scaled_map_in_lattice (Λ := Λ) (NeZero.ne p) g')
  · rwa [neg_add_eq_sub] at hm

theorem term_nonzero_same_shift (hθ : weierstrass_sigma_properties Λ η θ) (g : Fin 2 → ZMod p) :
    term Λ θ p (lattice_point_from_zmod_pair Λ g) (-lattice_point_from_zmod_pair Λ g) ≠ 0 :=
  term_nonzero_on_lattice hθ (NeZero.ne p) (scaled_map_in_lattice (NeZero.ne p) g)
    (by rw [neg_add_cancel]; exact zero_mem _)

theorem theta_series_nonzero_coefficient (hθ : weierstrass_sigma_properties Λ η θ) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : c ≠ 0) :
    theta_series_sum_theta_product_modular_construction Λ θ p c ≠ 0 := by
  obtain ⟨m', hm'⟩ := Function.ne_iff.1 hc
  intro hf
  have complex_sign_to_zmod2 : theta_series_sum_theta_product_modular_construction Λ θ p c ![-lattice_point_from_zmod_pair Λ (m' 0), -lattice_point_from_zmod_pair Λ (m' 1)] =
      c m' * (term Λ θ p (lattice_point_from_zmod_pair Λ (m' 0)) (-lattice_point_from_zmod_pair Λ (m' 0)) *
        term Λ θ p (lattice_point_from_zmod_pair Λ (m' 1)) (-lattice_point_from_zmod_pair Λ (m' 1))) := by
    rw [theta_series_sum_theta_product_modular_construction, Finset.sum_eq_single m']
    · rfl
    · intro m _ hm
      have : m 0 ≠ m' 0 ∨ m 1 ≠ m' 1 := by
        by_contra hcon
        push Not at hcon
        apply hm
        funext i
        fin_cases i
        exacts [hcon.1, hcon.2]
      rcases this with h | h
      · simp [term_vanishes_distinct_shifts hθ h]
      · simp [term_vanishes_distinct_shifts hθ h]
    · simp
  rw [hf] at complex_sign_to_zmod2
  exact mul_ne_zero hm' (mul_ne_zero (term_nonzero_same_shift hθ _) (term_nonzero_same_shift hθ _)) complex_sign_to_zmod2.symm

theorem theta_series_periodic_invariance (hθ : weierstrass_sigma_properties Λ η θ) {A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p))}
    {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hA : ∀ a ∈ A, ∀ m, c (m + a) = c m) :
    equivariant_on_set (modular_set Λ A) (theta_series_sum_theta_product_modular_construction Λ θ p c) := by
  rintro γ ⟨a, ha, hγ⟩
  have hp := NeZero.ne p
  have h_lattice_mem : ∀ i, (p : ℂ) * γ i ∈ Λ.lattice := fun i => by
    have := add_mem (Submodule.smul_mem Λ.lattice (p : ℤ) (hγ i)) (scaled_map_in_lattice hp (a i))
    simpa [zsmul_eq_mul, mul_sub] using this
  have hshift : ∀ i g w, term Λ θ p (lattice_point_from_zmod_pair Λ g) (w + γ i) =
      Complex.exp (η (p * γ i) * (2 * (p * w) + p * γ i)) * term Λ θ p (lattice_point_from_zmod_pair Λ (g + a i)) w := by
    intro i g w
    refine term_quasi_periodicity hθ hp (scaled_map_in_lattice hp _) (scaled_map_in_lattice hp _) (h_lattice_mem i) ?_ w
    have := add_mem (hγ i) (map_additive_mod_lattice (Λ := Λ) g (a i))
    convert this using 1
    ring
  refine ⟨fun z => Complex.exp (η (p * γ 0) * (2 * (p * z 0) + p * γ 0)) *
    Complex.exp (η (p * γ 1) * (2 * (p * z 1) + p * γ 1)), ?_, fun z => ⟨mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _), ?_⟩⟩
  · show AnalyticOnNhd ℂ _ Set.univ
    intro x _
    have hc : ∀ i : Fin 2, AnalyticAt ℂ (fun z : Fin 2 → ℂ => z i) x := fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt x
    have he : ∀ i : Fin 2, AnalyticAt ℂ
        (fun z : Fin 2 → ℂ => Complex.exp (η (p * γ i) * (2 * (p * z i) + p * γ i))) x := fun i =>
      (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.mul (hc i))).add analyticAt_const)).cexp
    exact (he 0).mul (he 1)
  · set φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun m =>
      term Λ θ p (lattice_point_from_zmod_pair Λ (m 0)) (z 0) * term Λ θ p (lattice_point_from_zmod_pair Λ (m 1)) (z 1) with hφ
    have hsum : ∑ m, c m * φ (m + a) = ∑ m, c m * φ m := by
      calc _ = ∑ m, c (m + a) * φ (m + a) := Finset.sum_congr rfl fun m _ => by rw [hA a ha m]
        _ = _ := Equiv.sum_comp (Equiv.addRight a) (fun m => c m * φ m)
    have e : theta_series_sum_theta_product_modular_construction Λ θ p c z = ∑ m, c m * φ m := rfl
    rw [e, ← hsum, Finset.mul_sum, theta_series_sum_theta_product_modular_construction]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Pi.add_apply, Pi.add_apply, hshift 0 (m 0), hshift 1 (m 1), hφ]
    show _ = _ * (c m * (term Λ θ p (lattice_point_from_zmod_pair Λ (m 0 + a 0)) (z 0) *
      term Λ θ p (lattice_point_from_zmod_pair Λ (m 1 + a 1)) (z 1)))
    ring

theorem theta_series_factorization (hθ : weierstrass_sigma_properties Λ η θ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) {z : Fin 2 → ℂ}
    (hz : ∀ i (g : Fin 2 → ZMod p), z i + lattice_point_from_zmod_pair Λ g ∉ Λ.lattice) :
    theta_series_sum_theta_product_modular_construction Λ θ p c z = weierstrass_sum Λ c z * (θ (p * z 0) ^ 2 * θ (p * z 1) ^ 2) := by
  rw [theta_series_sum_theta_product_modular_construction, weierstrass_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [factorization_of_weighted_count hθ (hz 0 _), factorization_of_weighted_count hθ (hz 1 _), Fin.prod_univ_two]
  ring

theorem iterated_derivatives_vanish (hθ : weierstrass_sigma_properties Λ η θ) (hodd : p % 2 = 1) {c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {T : ℕ} (h_sum_eq_9 : ∀ v, ∀ k < T, directional_derivative_of_weierstrass_sum Λ c v k = 0) (v : Fin 2 → ℂ) (k : ℕ) (hk : k < T) :
    iteratedDeriv k (fun t : ℂ => theta_series_sum_theta_product_modular_construction Λ θ p c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0 = 0 := by
  set h₀ : Fin 2 → ℂ := ![Λ.ω₁ / 2, Λ.ω₂ / 2] with hh₀
  have analytic_at_zero_2 : ∀ i, AnalyticAt ℂ (fun t : ℂ => (h₀ + t • v) i) 0 := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  have hnot : ∀ i (g : Fin 2 → ZMod p), (h₀ + (0 : ℂ) • v) i + lattice_point_from_zmod_pair Λ g ∉ Λ.lattice := by
    intro i g
    simpa [hh₀] using half_period_not_in_lattice (Λ := Λ) hodd g i
  have box_extension_bound : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i (g : Fin 2 → ZMod p),
      (h₀ + t • v) i + lattice_point_from_zmod_pair Λ g ∉ Λ.lattice := by
    simp only [eventually_all]
    intro i g
    have hc : Continuous fun t : ℂ => (h₀ + t • v) i + lattice_point_from_zmod_pair Λ g := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact hc.continuousAt.preimage_mem_nhds (Λ.isClosed_lattice.isOpen_compl.mem_nhds (hnot i g))
  set S : ℂ → ℂ := fun t => weierstrass_sum Λ c (h₀ + t • v) with h_s_def_2
  set Θ : ℂ → ℂ := fun t => θ (p * (h₀ + t • v) 0) ^ 2 * θ (p * (h₀ + t • v) 1) ^ 2 with witt_vector_def
  have heq : (fun t : ℂ => theta_series_sum_theta_product_modular_construction Λ θ p c (h₀ + t • v)) =ᶠ[𝓝 0] S * Θ := by
    filter_upwards [box_extension_bound] with t ht
    exact theta_series_factorization hθ c ht
  have hP : ∀ i (g : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun t : ℂ => Λ.weierstrassP ((h₀ + t • v) i + lattice_point_from_zmod_pair Λ g)) 0 := fun i g =>
    (Λ.analyticOnNhd_weierstrassP _ (hnot i g)).comp (f := fun t : ℂ => (h₀ + t • v) i + lattice_point_from_zmod_pair Λ g)
      ((analytic_at_zero_2 i).add analyticAt_const)
  have hS : AnalyticAt ℂ S 0 :=
    Finset.analyticAt_fun_sum _ fun m _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hP i (m i))
  have hT : ∀ i, AnalyticAt ℂ (fun t : ℂ => θ (p * (h₀ + t • v) i)) 0 := fun i =>
    (hθ.differentiable.analyticAt _).comp (analyticAt_const.mul (analytic_at_zero_2 i))
  have hΘ : AnalyticAt ℂ Θ 0 := ((hT 0).pow 2).mul ((hT 1).pow 2)
  have add_order_eq_n : (T : ℕ∞) ≤ analyticOrderAt S 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hS).2 fun i hi => h_sum_eq_9 v i hi
  have h_base_change_2 : (T : ℕ∞) ≤ analyticOrderAt (S * Θ) 0 := by
    rw [analyticOrderAt_mul hS hΘ]
    exact add_order_eq_n.trans le_self_add
  rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hS.mul hΘ)).1 h_base_change_2 k hk

end valuation_height_bounds_4.main_result_and_hypothesis_chain.modular_invariant_vanishing

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain
open modular_invariant_vanishing

theorem modular_invariant_vanishing_result : modular_invariant_vanishing := by
  intro Λ η θ hθ p _ A c T hp hc hA h_sum_eq_9
  have hodd : p % 2 = 1 := Nat.odd_iff.1 ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  exact ⟨theta_series_sum_theta_product_modular_construction Λ θ p c, theta_series_in_modular_space_theta_product_modular_construction hθ c, theta_series_nonzero_coefficient hθ hc, theta_series_periodic_invariance hθ hA,
    fun v k hk => iterated_derivatives_vanish hθ hodd h_sum_eq_9 v k hk⟩

end valuation_height_bounds_4.main_result_and_hypothesis_chain
