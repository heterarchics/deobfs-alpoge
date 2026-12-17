import Mathlib
import Proofs.weierstrass_period_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_derivatives_and_lattice

open Filter Topology

noncomputable section

theorem period_lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  exact Set.countable_coe_iff.mp this

theorem lattice_complement_is_preconnected (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((period_lattice_countable L).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isConnected.isPreconnected

theorem weierstrassP_has_derivative_weierstrass_derivatives_and_lattice (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have h := (L.differentiableOn_weierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  simpa [PeriodPair.deriv_weierstrassP] using h.hasDerivAt

theorem derivWeierstrassP_has_derivative (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L) (deriv (PeriodPair.derivWeierstrassP L) z) z :=
  ((L.differentiableOn_derivWeierstrassP z hz).differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

theorem weierstrass_p_deriv_product_zero (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z * (deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2)) = 0 := by
  have hU : (L.lattice : Set ℂ)ᶜ ∈ 𝓝 z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have h1 := (derivWeierstrassP_has_derivative L hz).pow 2
  have hp := weierstrassP_has_derivative_weierstrass_derivatives_and_lattice L hz
  have h2 := (((hp.pow 3).const_mul (4 : ℂ)).sub (hp.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun w => PeriodPair.derivWeierstrassP L w ^ 2) =ᶠ[𝓝 z]
      (fun w => 4 * PeriodPair.weierstrassP L w ^ 3 - L.g₂ * PeriodPair.weierstrassP L w - L.g₃) := by
    filter_upwards [hU] with w hw
    exact L.derivWeierstrassP_sq w hw
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simp only [Nat.cast_ofNat] at this
  linear_combination (1 / 2 : ℂ) * this

theorem weierstrass_p_second_derivative (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv (PeriodPair.derivWeierstrassP L) z = 6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2 := by
  have hUo : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have iterated_deriv_eq : DifferentiableOn ℂ (deriv (PeriodPair.derivWeierstrassP L)) (L.lattice : Set ℂ)ᶜ :=
    fun w hw => ((L.analyticOnNhd_derivWeierstrassP w hw).deriv).differentiableAt.differentiableWithinAt
  have han : AnalyticOnNhd ℂ (fun w => deriv (PeriodPair.derivWeierstrassP L) w -
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2)) (L.lattice : Set ℂ)ᶜ := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    exact iterated_deriv_eq.sub (((L.differentiableOn_weierstrassP.pow 2).const_mul 6).sub_const _)
  by_contra kernel_nonzero
  have hne' : deriv (PeriodPair.derivWeierstrassP L) z -
      (6 * PeriodPair.weierstrassP L z ^ 2 - L.g₂ / 2) ≠ 0 := sub_ne_zero.2 kernel_nonzero
  have aeval_homogeneous_scaling_independence_valuation : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 z] 0 := by
    filter_upwards [(han z hz).continuousAt.eventually_ne hne', hUo.mem_nhds hz] with w hw h_intro_96
    exact (mul_eq_zero.1 (weierstrass_p_deriv_product_zero L h_intro_96)).resolve_right hw
  have house_zero_eq_zero_house_function_and_theta_polynomials := (L.analyticOnNhd_derivWeierstrassP).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (lattice_complement_is_preconnected L) hz aeval_homogeneous_scaling_independence_valuation
  have hc : ContinuousAt (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) 0 :=
    (continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have ht : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa using this
  have height_of_pair_u_one : Tendsto (fun w => w ^ 3 * L.derivWeierstrassPExcept 0 w) (𝓝[≠] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    filter_upwards [hmem, self_mem_nhdsWithin] with w hw hw0
    have h_weighted_hom : w ≠ 0 := hw0
    have h_witness_28 : w ∉ L.lattice := by
      intro h; exact hw ⟨h, h_weighted_hom⟩
    have hd := L.derivWeierstrassPExcept_def (0 : L.lattice) w
    have norm_nonneg_z := house_zero_eq_zero_house_function_and_theta_polynomials h_witness_28
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero] at hd norm_nonneg_z
    rw [hd, norm_nonneg_z, zero_add]
    field_simp
  exact two_ne_zero (tendsto_nhds_unique height_of_pair_u_one ht)

theorem chain_rule_mv_polynomial_eval_weierstrass_derivatives_and_lattice {n : ℕ} (X : ℂ → Fin n → ℂ) (X' : Fin n → ℂ) (ζ : ℂ)
    (hX : ∀ j, HasDerivAt (fun w => X w j) (X' j) ζ) (P : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (fun w => MvPolynomial.eval (X w) P)
      (∑ j, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv j P) * X' j) ζ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const ζ a
  | add p q hp hq =>
    simpa [map_add, Finset.sum_add_distrib, add_mul] using hp.fun_add hq
  | mul_X p j hp =>
    have h := hp.mul (hX j)
    have hs : ∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * X' i =
        (∑ i, MvPolynomial.eval (X ζ) (MvPolynomial.pderiv i p) * X' i) * X ζ j +
          MvPolynomial.eval (X ζ) p * X' j := by
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp
    rw [hs]
    simpa [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hX j)

section extended_phi

variable {l : ℂ} (Λ : elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data l)

theorem polynomial_derivative_shifted_square (i : Fin 4) (x : ℂ) :
    Polynomial.eval x (Polynomial.derivative (Λ.fourier_coefficient i)) =
      3 * (x + elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l / 3) ^ 2 - (Λ.main_existence_theorem_homogeneous_approximation_4 i).g₂ / 4 := by
  simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.fourier_coefficient, elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C]
  simp

theorem aeval_eval_commute_gaussian_theta_transformations_5 (x : Fin 8 → ℂ) (a : elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure) (q : Polynomial ℂ) :
    MvPolynomial.eval x (Polynomial.aeval a q) = Polynomial.eval (MvPolynomial.eval x a) q := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval x : elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure →ₐ[ℂ] ℂ) a q
  rw [← MvPolynomial.coe_aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
  exact h.symm

theorem sum_derivations_apply_log_height_main_inequality (s : Finset (Fin 4)) (D : Fin 4 → Derivation ℂ elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure)
    (P : elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure) : (∑ i ∈ s, D i) P = ∑ i ∈ s, D i P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem directional_derivative_formula_weierstrass_derivatives_and_lattice (x : Fin 8 → ℂ) (v : Fin 4 → ℂ) (P : elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure) :
    MvPolynomial.eval x (Λ.adjugate_times_eval v P) = ∑ i, v i * (2 * x (Fin.natAdd 4 i) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.castAdd 4 i) P) +
      Polynomial.eval (x (Fin.castAdd 4 i)) (Polynomial.derivative (Λ.fourier_coefficient i)) *
        MvPolynomial.eval x (MvPolynomial.pderiv (Fin.natAdd 4 i) P)) := by
  rw [elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.adjugate_times_eval, sum_derivations_apply_log_height_main_inequality, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Derivation.smul_apply, elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.derivation_i, Derivation.add_apply, smul_eq_mul]
  simp [MvPolynomial.smul_eval, aeval_eval_commute_gaussian_theta_transformations_5, elliptic_torsion_conjecture.weierstrass_period_bounds.a2_2, elliptic_torsion_conjecture.weierstrass_period_bounds.x_var_high]
  ring

theorem hasDerivAt_eval_directional (z v : Fin 4 → ℂ) (ζ : ℂ) (h : ∀ i, z i + ζ * v i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice)
    (P : elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure) :
    HasDerivAt (fun w => MvPolynomial.eval (Λ.teichmuller_product fun i => z i + w * v i) P)
      (MvPolynomial.eval (Λ.teichmuller_product fun i => z i + ζ * v i) (Λ.adjugate_times_eval v P)) ζ := by
  have h_linear_map : ∀ i, HasDerivAt (fun w : ℂ => z i + w * v i) (v i) ζ := fun i => by
    simpa using ((hasDerivAt_id ζ).mul_const (v i)).const_add (z i)
  let X' : Fin 8 → ℂ := Fin.addCases (motive := fun _ => ℂ)
    (fun i => v i * PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (z i + ζ * v i))
    (fun i => v i * (3 * PeriodPair.weierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (z i + ζ * v i) ^ 2 - (Λ.main_existence_theorem_homogeneous_approximation_4 i).g₂ / 4))
  have hX : ∀ j, HasDerivAt (fun w => Λ.teichmuller_product (fun i => z i + w * v i) j) (X' j) ζ := by
    intro j
    refine Fin.addCases (m := 4) (n := 4)
      (motive := fun j => HasDerivAt (fun w => Λ.teichmuller_product (fun i => z i + w * v i) j) (X' j) ζ)
      (fun i => ?_) (fun i => ?_) j
    · simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.teichmuller_product, Fin.addCases_left, elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice, X']
      have := ((weierstrassP_has_derivative_weierstrass_derivatives_and_lattice _ (h i)).comp ζ (h_linear_map i)).sub_const (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l / 3)
      simpa [Function.comp_def, mul_comm] using this
    · simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.teichmuller_product, Fin.addCases_right, elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.half_derivative_weierstrass_p, X']
      have := ((derivWeierstrassP_has_derivative _ (h i)).comp ζ (h_linear_map i)).div_const 2
      rw [weierstrass_p_second_derivative _ (h i)] at this
      exact this.congr_deriv (by ring)
  convert chain_rule_mv_polynomial_eval_weierstrass_derivatives_and_lattice _ X' ζ hX P using 1
  have hs : ∀ g : Fin 8 → ℂ, ∑ j, g j =
      ∑ i : Fin 4, g (Fin.castAdd 4 i) + ∑ i : Fin 4, g (Fin.natAdd 4 i) :=
    fun g => by exact Fin.sum_univ_add (a := 4) (b := 4) g
  rw [directional_derivative_formula_weierstrass_derivatives_and_lattice, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.teichmuller_product, Fin.addCases_left, Fin.addCases_right, X', elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice,
    elliptic_torsion_conjecture.weierstrass_period_bounds.lattice_relation_data.half_derivative_weierstrass_p, polynomial_derivative_shifted_square]
  ring

def safe_set (z v : Fin 4 → ℂ) : Set ℂ := {w | ∀ i, z i + w * v i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice}

theorem safe_set_isOpen (z v : Fin 4 → ℂ) : IsOpen (safe_set Λ z v) := by
  have : safe_set Λ z v = ⋂ i, (fun w : ℂ => z i + w * v i) ⁻¹' ((Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice : Set ℂ)ᶜ := by
    ext w; simp [safe_set]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    ((Λ.main_existence_theorem_homogeneous_approximation_4 i).isClosed_lattice.isOpen_compl).preimage (by fun_prop)

theorem derivation_iterate_eq_endomorphism_power (z v : Fin 4 → ℂ) (P : elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure) (k : ℕ) : ∀ ζ ∈ safe_set Λ z v,
    iteratedDeriv k (fun w => MvPolynomial.eval (Λ.teichmuller_product fun i => z i + w * v i) P) ζ =
      MvPolynomial.eval (Λ.teichmuller_product fun i => z i + ζ * v i) ((⇑(Λ.adjugate_times_eval v))^[k] P) := by
  induction k with
  | zero => intro ζ _; simp
  | succ k ih =>
    intro ζ hζ
    rw [iteratedDeriv_succ]
    have aeval_homogeneous_scaling_independence_valuation : iteratedDeriv k (fun w => MvPolynomial.eval (Λ.teichmuller_product fun i => z i + w * v i) P)
        =ᶠ[𝓝 ζ] fun w => MvPolynomial.eval (Λ.teichmuller_product fun i => z i + w * v i) ((⇑(Λ.adjugate_times_eval v))^[k] P) := by
      filter_upwards [(safe_set_isOpen Λ z v).mem_nhds hζ] with w hw using ih w hw
    rw [aeval_homogeneous_scaling_independence_valuation.deriv_eq, (hasDerivAt_eval_directional Λ z v ζ hζ _).deriv, Function.iterate_succ_apply']

theorem differentiableOn_directional_eval (z v : Fin 4 → ℂ) (P : elliptic_torsion_conjecture.weierstrass_period_bounds.hermitian_complex_structure) :
    DifferentiableOn ℂ (fun w => MvPolynomial.eval (Λ.teichmuller_product fun i => z i + w * v i) P) (safe_set Λ z v) :=
  fun ζ hζ => (hasDerivAt_eval_directional Λ z v ζ hζ P).differentiableAt.differentiableWithinAt

end extended_phi

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_derivatives_and_lattice
