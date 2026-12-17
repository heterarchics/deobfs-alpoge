import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Proofs.padic_norm_triangle
import Proofs.complex_slice_analyticity
import Proofs.complex_exp_properties

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ →
    k} {θ : rational_pair_type n → k}
  {a b c l : rational_pair_type n}

omit [Fintype n] [DecidableEq n] in
theorem integer_valued_iff_components_integer : a ∈ integer_lattice_subgroup n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧
    ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [integer_lattice_subgroup, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    eq_comm]

omit [DecidableEq n] in
theorem dot_product_of_integer_vectors_is_integer {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (frame_derivative_formula : ∀ i, ∃ z : ℤ,
    v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using frame_derivative_formula
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem bilinear_form_on_integer_set_is_integer (ha : a ∈ integer_lattice_subgroup n) (hb : b ∈ integer_lattice_subgroup n) :
    ∃ z : ℤ, rational_symplectic_form a b = z := by
  obtain ⟨s, hs⟩ :=
    dot_product_of_integer_vectors_is_integer (integer_valued_iff_components_integer.1 ha).1
    (integer_valued_iff_components_integer.1 hb).2
  obtain ⟨t, ht⟩ :=
    dot_product_of_integer_vectors_is_integer (integer_valued_iff_components_integer.1 ha).2
    (integer_valued_iff_components_integer.1 hb).1
  exact ⟨s - t, by rw [rational_symplectic_form, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem divisibility_preserves_lattice_membership {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ integer_lattice_subgroup n) :
    N • a ∈ integer_lattice_subgroup n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem lattice_decomposition_exists (hm : m ≠ 0) (h : m • c ∈ integer_lattice_subgroup n) :
    ∃ b : pair_of_fin_functions n m, c - scale_lattice_point_rat b ∈ integer_lattice_subgroup n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((integer_valued_iff_components_integer.1 h).1 i)
  choose t ht using fun i => this _ ((integer_valued_iff_components_integer.1 h).2 i)
  exact ⟨(s, t), integer_valued_iff_components_integer.2 ⟨hs, ht⟩⟩

theorem exponential_multiplicative_integer_power (h : weil_representation_structure r e θ) (z : ℤ) (s : ℚ) :
    e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end multivariate_polynomial_homogeneous.gaussian_sum_identities

section

open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Polynomial Matrix

theorem p_adic_embedding_valuation_discrete {q : ℕ} [Fact q.Prime] (ε : alg_closure_Q →+* PadicAlgCl q)
    (K : intermediate_field_Q_galois_automorphisms_alg_closure) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K alg_closure_Q)
  obtain ⟨π, hπ⟩ := (valuation_subring_data_reduced_basis_valuation.height_one_spectrum_ideal_padic_norm_valuation_ideals j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((valuation_subring_data_reduced_basis_valuation.height_one_spectrum_ideal_padic_norm_valuation_ideals j).valuation K w), ?_⟩⟩
  · rw [← valuation_subring_data_reduced_basis_valuation.valuation_le_one_iff_norm_le_one_padic_norm_valuation_ideals, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact valuation_subring_data_reduced_basis_valuation.norm_formula_from_valuation j hπ hw

section
variable {n : Type}

theorem lattice_membership_integer_components {a : rational_pair_type n} :
    a ∈ integer_lattice_subgroup n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem embedding_injective_gaussian_sum_identities_2 : Function.Injective (cast_rat_to_real_pair : rational_pair_type n → phase_space_pair n) :=
  fun _a _b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem lattice_membership_via_embedding {a : rational_pair_type n} :
    a ∈ integer_lattice_subgroup n ↔ ∃ l, cast_rat_to_real_pair a = cast_integer_to_real_pair l :=
  lattice_membership_integer_components.trans (exists_congr fun l => by
    rw [← embedding_injective_gaussian_sum_identities_2.eq_iff]
    exact Eq.congr_right (by ext <;> simp [cast_rat_to_real_pair, cast_integer_to_real_pair]))

theorem surjectivity_onto_positive_definite {x : phase_space_pair n} (h : rational_phase_space_point x) :
    ∃ a, cast_rat_to_real_pair a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [cast_rat_to_real_pair, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [cast_rat_to_real_pair, ← this, m0]

variable [Fintype n]

theorem lattice_scaling_exists (a : rational_pair_type n) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ integer_lattice_subgroup n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem lattice_pair_bilinear_integer {a b : rational_pair_type n} (ha : a ∈ integer_lattice_subgroup n)
    (hb : b ∈ integer_lattice_subgroup n) :
    ∃ s t : ℤ, rational_symplectic_form a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := lattice_membership_integer_components.1 ha
  obtain ⟨y, rfl⟩ := lattice_membership_integer_components.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by
    simp [rational_symplectic_form, dotProduct], by simp [dotProduct]⟩

end

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

section

section

open multivariate_polynomial_homogeneous.analytic_divisibility_contour
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : phase_space_pair n → ℂ}

theorem analytic_on_hermitian_positive_definite {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (sym_implies : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, valid_kahler_potential (Ω u)) :
      AnalyticOnNhd ℂ (fun u => gauss_sum_theta (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold gauss_sum_theta
  refine analytic_on_nhd_of_summable_series hU (fun l => ?_) fun u hu => ?_
  · refine complex_exp_differentiable_gaussian_sum_identities.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (sym_implies i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := posdef_l1_squared_bound (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((sym_implies i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), summable_exp_neg_abs_sum.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact gaussian_sum_coefficient_bound_gaussian_sum_identities (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analytic_on_power_hermitian {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (sym_implies : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, valid_kahler_potential (Ω u)) (m : ℕ) :
      AnalyticOnNhd ℂ (fun u => gauss_sum_full_term m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => shifted_momentum (Ω u) (scale_lattice_point b) i) U := by
    intro i
    simp only [shifted_momentum, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (sym_implies i j).mul_const _).add_const _
  unfold gauss_sum_full_term
  refine AnalyticOnNhd.mul (differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour hU ?_)
    (analytic_on_hermitian_positive_definite hU sym_implies ?_ h)
  · refine complex_exp_differentiable_gaussian_sum_identities.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem valid_kahler_potential.hermitian_positive_definite_diagonalization (h : valid_kahler_potential Ω) :
    ∃ P : phase_space_pair n ≃L[ℝ] (n → ℂ), ⇑P = shifted_momentum Ω := by
  let L : phase_space_pair n →ₗ[ℝ] (n → ℂ) :=
    { toFun := shifted_momentum Ω
      map_add' := bilinear_form_additive_gaussian_sum_identities
      map_smul' := fun c a => by
        rw [bilinear_form_smul_gaussian_sum_identities]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : shifted_momentum Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← imag_part_omega_map]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [shifted_momentum, embed_real_to_complex_gaussian_sum_identities] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [shifted_momentum, h2, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (phase_space_pair n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem gaussian_integral_composition (k : ℝ) (a b : phase_space_pair n) (F : phase_space_pair n → ℂ) :
    gauss_kernel_twist k a (gauss_kernel_twist k b F) = complex_exponential_factor (k * symplectic_form_gaussian_sum_identities b a) • gauss_kernel_twist k
      (a + b) F := by
  funext x
  simp only [gauss_kernel_twist, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, symplectic_form_add_left_gaussian_sum_identities,
    symplectic_form_add_right_gaussian_sum_identities, add_assoc x]
  congr 2
  push_cast; ring

theorem oscillatory_integrand_class.gauss_kernel_twist (h : valid_kahler_potential Ω) (hF : oscillatory_integrand_class Ω k F)
    (b : phase_space_pair n) : oscillatory_integrand_class Ω k (gaussian_sum_identities.gauss_kernel_twist k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z =>
    complex_exponential_factor (k * (2 * (embed_real_to_complex_gaussian_sum_identities b.1 ⬝ᵥ z) + embed_real_to_complex_gaussian_sum_identities b.1 ⬝ᵥ shifted_momentum Ω b)) * f
      (z + shifted_momentum Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (complex_exp_differentiable_gaussian_sum_identities.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [gaussian_sum_identities.gauss_kernel_twist]
    rw [e, bilinear_form_additive_gaussian_sum_identities, ← mul_assoc, ← mul_assoc, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
    congr 2
    rw [Prod.fst_add, complex_map_additive, add_dotProduct, dotProduct_add, dotProduct_add,
      symmetric_bilinear_form_product_rule h.1 a b, symplectic_form_antisymm a b]
    push_cast; ring

theorem oscillatory_integrand_class.gaussian_integral_continuous (hF : oscillatory_integrand_class Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (shifted_momentum Ω) := by
    refine continuous_pi fun i => ?_
    simp only [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (complex_exp_differentiable_gaussian_sum_identities.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, embed_real_to_complex_gaussian_sum_identities]; fun_prop

theorem oscillatory_integrand_class.add {G : phase_space_pair n → ℂ} (hF : oscillatory_integrand_class Ω k F)
    (hG : oscillatory_integrand_class Ω k G) : oscillatory_integrand_class Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem oscillatory_integrand_class.smul (hF : oscillatory_integrand_class Ω k F) (c : ℂ) :
    oscillatory_integrand_class Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem oscillatory_integrand_class.mul_T_ne_zero (h : valid_kahler_potential Ω) {k' : ℝ} {G : phase_space_pair n →
    ℂ} (hF : oscillatory_integrand_class Ω k F) (hG : oscillatory_integrand_class Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have bilinear_form_add_left_pointwise_product_bilinear_shift : f (shifted_momentum Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [complex_exp_never_zero, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour isOpen_univ hg.differentiableOn
  have homogeneous_form_eval_diophantine_approximation_main_2 : g =ᶠ[nhds (shifted_momentum Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne bilinear_form_add_left_pointwise_product_bilinear_shift] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) homogeneous_form_eval_diophantine_approximation_main_2
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem oscillatory_integrand_class.finprod_2 (h : valid_kahler_potential Ω) {α n' : Type} [Fintype α] [Fintype n']
    [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, valid_kahler_potential (W i)) {l : α → ℝ} {G : α → phase_space_pair n' →
      ℂ}
    (hG : ∀ i, oscillatory_integrand_class (W i) (l i) (G i)) (T : α → phase_space_pair n →ₗ[ℝ] phase_space_pair n')
      (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, shifted_momentum (W i) (T i a) = M i *ᵥ shifted_momentum Ω a)
    (hs : ∀ a b, ∑ i, l i * symplectic_form_gaussian_sum_identities (T i a) (T i b) = k * symplectic_form_gaussian_sum_identities a b) :
    oscillatory_integrand_class Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  let v : phase_space_pair n → n → ℂ :=
    fun a => ∑ i, (l i : ℂ) • (embed_real_to_complex_gaussian_sum_identities (T i a).1 ᵥ* M i) - (k : ℂ) • embed_real_to_complex_gaussian_sum_identities a.1
  have frame_derivative_formula : ∀ a b, v a ⬝ᵥ shifted_momentum Ω b =
      ∑ i, (l i : ℂ) * (embed_real_to_complex_gaussian_sum_identities (T i a).1 ⬝ᵥ shifted_momentum (W i) (T i b)) - k *
        (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ shifted_momentum Ω b = v b ⬝ᵥ shifted_momentum Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (symplectic_form_gaussian_sum_identities (T i a) (T i b) : ℝ) = k *
      (symplectic_form_gaussian_sum_identities a b : ℝ) := by
      exact_mod_cast hs a b
    rw [frame_derivative_formula, frame_derivative_formula, symmetric_bilinear_form_product_rule h.1 a b]
    simp only [fun i => symmetric_bilinear_form_product_rule (hW i).1 (T i a) (T i b), mul_add,
      Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (shifted_momentum Ω a) = v a ⬝ᵥ shifted_momentum Ω a := by
    intro a
    change _ = ∑ j, v a j * shifted_momentum Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => complex_exponential_factor (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (complex_exp_differentiable_gaussian_sum_identities.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← complex_exp_sum_eq_prod, ← mul_assoc, ← is_additive_to_multiplicative, hq, frame_derivative_formula]
    simp only [hM]
    congr 2
    ring

theorem valid_kahler_potential.theta_analytic_one (h : valid_kahler_potential Ω) :
    oscillatory_integrand_class Ω 1 (gauss_sum_shifted Ω) := by
  refine ⟨gauss_sum_theta Ω, ?_, fun a => by simp [gauss_sum_shifted]⟩
  have := analytic_on_hermitian_positive_definite (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem valid_kahler_potential.theta_shift_sign (h : valid_kahler_potential Ω) (l : (n →
    ℤ) × (n → ℤ)) :
    gauss_kernel_twist 1 (cast_integer_to_real_pair l) (gauss_sum_shifted Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • gauss_sum_shifted Ω := by
  funext a
  simp only [gauss_kernel_twist, gauss_sum_shifted, Pi.smul_apply, smul_eq_mul]
  rw [bilinear_form_additive_gaussian_sum_identities, gaussian_sum_shift_lattice h.1, ← complex_exp_integer, ← mul_assoc, ← mul_assoc,
    ← mul_assoc,
    ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
  congr 2
  have e : embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ shifted_momentum Ω (cast_integer_to_real_pair l) =
      embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ Ω *ᵥ embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 +
        ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [shifted_momentum, dotProduct_add]; simp [embed_real_to_complex_gaussian_sum_identities, cast_integer_to_real_pair, dotProduct]
  rw [Prod.fst_add, complex_map_additive, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add,
    symmetric_bilinear_form_product_rule h.1 a (cast_integer_to_real_pair l), symplectic_form_antisymm a (cast_integer_to_real_pair l), e,
      two_smul, dotProduct_add]
  push_cast; ring

theorem theta_neg_eq (a : phase_space_pair n) : gauss_sum_shifted Ω (-a) = gauss_sum_shifted Ω a := by
  simp only [gauss_sum_shifted, bilinear_form_neg, gaussian_sum_negation, Prod.fst_neg, complex_map_neg,
    neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem valid_kahler_potential.gaussian_expansion (h : valid_kahler_potential Ω) (m : ℕ)
    (a : phase_space_pair n) :
    gauss_sum_eval_scaled m Ω a = complex_exponential_factor
      (m ^ 2 * (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)) • gauss_sum_full_term m Ω
      (shifted_momentum Ω a) := by
  funext b
  simp only [gauss_sum_eval_scaled, gauss_sum_full_term, gauss_kernel_twist, gauss_sum_shifted, Pi.smul_apply,
    smul_eq_mul]
  have e := symmetric_bilinear_form_product_rule h.1 ((m : ℝ) • a) (scale_lattice_point b)
  rw [bilinear_form_additive_gaussian_sum_identities, ← mul_assoc, ← mul_assoc, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, Prod.fst_add,
    complex_map_additive, add_dotProduct, dotProduct_add, dotProduct_add, e,
    symplectic_form_antisymm ((m : ℝ) • a) (scale_lattice_point b), bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst,
      complex_map_smul]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem valid_kahler_potential.gaussian_shift_even (h : valid_kahler_potential Ω) {m : ℕ}
    (hm : Even m) (a : phase_space_pair n) (l : (n → ℤ) × (n → ℤ)) :
    gauss_sum_eval_scaled m Ω (a + cast_integer_to_real_pair l) = complex_exponential_factor (m ^ 2 * symplectic_form_gaussian_sum_identities a
      (cast_integer_to_real_pair l)) • gauss_sum_eval_scaled m Ω a := by
  funext b
  have e1 : (m : ℝ) • cast_integer_to_real_pair l = cast_integer_to_real_pair ((m : ℤ) • l) := by
    ext i <;> simp [cast_integer_to_real_pair]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have eval_one_neg_three_sum_twelve := congrFun (h.theta_shift_sign ((m : ℤ) • l))
    ((m : ℝ) • a + scale_lattice_point b)
  rw [e2, one_smul, ← e1] at eval_one_neg_three_sum_twelve
  obtain ⟨N, hN⟩ :
    ∃ N : ℤ, (m : ℝ) * symplectic_form_gaussian_sum_identities (scale_lattice_point b) (cast_integer_to_real_pair l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • scale_lattice_point b = cast_integer_to_real_pair (fun i => (b.1 i : ℤ), fun i =>
        (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [cast_integer_to_real_pair, scale_lattice_point] <;> field_simp
      exact ⟨_, by rw [← symplectic_form_smul_left_gaussian_sum_identities, this, symplectic_form_of_lattice_pair]⟩
  simp only [gauss_sum_eval_scaled, gauss_kernel_twist, Pi.smul_apply, smul_eq_mul] at eval_one_neg_three_sum_twelve ⊢
  rw [← eval_one_neg_three_sum_twelve, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← is_additive_to_multiplicative,
    ← is_additive_to_multiplicative]
  congr 1
  rw [← mul_one (complex_exponential_factor (_ + _ + _)), ← complex_exp_even_integer N, ← is_additive_to_multiplicative]
  congr 1
  simp only [symplectic_form_add_right_gaussian_sum_identities, symplectic_form_smul_left_gaussian_sum_identities, symplectic_form_smul_right_gaussian_sum_identities,
    symplectic_form_antisymm a (cast_integer_to_real_pair l),
      symplectic_form_antisymm (scale_lattice_point b) (cast_integer_to_real_pair l)]
  have : (N : ℂ) = (m : ℂ) * (symplectic_form_gaussian_sum_identities (scale_lattice_point b) (cast_integer_to_real_pair l) : ℝ) := by
    exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem dense_nonvanishing_set : Dense {a : phase_space_pair n | rational_phase_space_point a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [cast_integer_to_real_pair] <;> field_simp

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem scalar_pow_mul (t : ℂ) (n : ℕ) : complex_exponential_factor (n * t) = complex_exponential_factor t ^ n := by
  rw [complex_exponential_factor, complex_exponential_factor, ← exp_nat_mul, mul_left_comm]

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end
