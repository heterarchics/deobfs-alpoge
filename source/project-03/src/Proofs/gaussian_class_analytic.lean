import Proofs.symplectic_complex_fundamentals
import Proofs.slice_differentiable_analytic
import Proofs.complex_exp_fundamentals

namespace ring_automorphism_lifting.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : V n → ℂ}

theorem analytic_on_holomorphic_function_solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (sym_implies : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, symmetric_positive_definite_imaginary (Ω u)) : AnalyticOnNhd ℂ (fun u => scaled_width_nnreal (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold scaled_width_nnreal
  refine analytic_of_summable_series_complex_exponential_fundamentals hU (fun l => ?_) fun u hu => ?_
  · refine complex_exp_differentiable_complex_exponential_fundamentals.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (sym_implies i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := posdef_lower_bound_complex_exponential_fundamentals (h u hu).2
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
      Real.exp (-∑ i, |(l i : ℝ)|), summable_gaussian_decay.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact gaussian_quadratic_form_bound (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analytic_on_mth_order_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (sym_implies : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, symmetric_positive_definite_imaginary (Ω u)) (m : ℕ) : AnalyticOnNhd ℂ (fun u => discrete_gaussian_lattice m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => affine_transform (Ω u) (scaled_base_point b) i) U := by
    intro i
    simp only [affine_transform, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (sym_implies i j).mul_const _).add_const _
  unfold discrete_gaussian_lattice
  refine AnalyticOnNhd.mul (analytic_on_nhd_of_differentiable hU ?_) (analytic_on_holomorphic_function_solution hU sym_implies ?_ h)
  · refine complex_exp_differentiable_complex_exponential_fundamentals.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem symmetric_positive_definite_imaginary.lift_equiv_from_images (h : symmetric_positive_definite_imaginary Ω) : ∃ P : V n ≃L[ℝ] (n → ℂ), ⇑P = affine_transform Ω := by
  let L : V n →ₗ[ℝ] (n → ℂ) :=
    { toFun := affine_transform Ω
      map_add' := omega_form_additive
      map_smul' := fun c a => by
        rw [omega_form_smul]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : affine_transform Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← matrix_imaginary_part_map]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [affine_transform, embed_real_to_complex_complex_exponential_fundamentals] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [affine_transform, h2, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (V n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem gaussian_shift_composition (k : ℝ) (a b : V n) (F : V n → ℂ) :
    alg_ev_map k a (alg_ev_map k b F) = ex (k * sym b a) • alg_ev_map k (a + b) F := by
  funext x
  simp only [alg_ev_map, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals, sym_add_left_complex_exponential_fundamentals_3,
    sym_add_right_complex_exponential_fundamentals_3, add_assoc x]
  congr 2
  push_cast; ring

theorem structure_differentiable_at_zero.alg_ev_map (h : symmetric_positive_definite_imaginary Ω) (hF : structure_differentiable_at_zero Ω k F) (b : V n) : structure_differentiable_at_zero Ω k (alg_ev_map k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => ex (k * (2 * (embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ z) + embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ affine_transform Ω b)) * f (z + affine_transform Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (complex_exp_differentiable_complex_exponential_fundamentals.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [K.alg_ev_map]
    rw [e, omega_form_additive, ← mul_assoc, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals]
    congr 2
    rw [Prod.fst_add, real_to_complex_additive, add_dotProduct, dotProduct_add, dotProduct_add,
      sym_antisymmetry_identity h.1 a b, sym_antisymmetric_complex_exponential_fundamentals a b]
    push_cast; ring

theorem structure_differentiable_at_zero.continuous_2 (hF : structure_differentiable_at_zero Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (affine_transform Ω) := by
    refine continuous_pi fun i => ?_
    simp only [affine_transform, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (complex_exp_differentiable_complex_exponential_fundamentals.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, embed_real_to_complex_complex_exponential_fundamentals]; fun_prop

theorem structure_differentiable_at_zero.add {G : V n → ℂ} (hF : structure_differentiable_at_zero Ω k F) (hG : structure_differentiable_at_zero Ω k G) : structure_differentiable_at_zero Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem structure_differentiable_at_zero.smul (hF : structure_differentiable_at_zero Ω k F) (c : ℂ) : structure_differentiable_at_zero Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem structure_differentiable_at_zero.mul_T_ne_zero (h : symmetric_positive_definite_imaginary Ω) {k' : ℝ} {G : V n → ℂ} (hF : structure_differentiable_at_zero Ω k F) (hG : structure_differentiable_at_zero Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have bilinear_form_add_left_pointwise_product_bilinear_shift : f (affine_transform Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [complex_exp_ne_zero_complex_exponential_fundamentals, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analytic_on_nhd_of_differentiable isOpen_univ hg.differentiableOn
  have homogeneous_form_eval_diophantine_approximation_main_2 : g =ᶠ[nhds (affine_transform Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne bilinear_form_add_left_pointwise_product_bilinear_shift] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) homogeneous_form_eval_diophantine_approximation_main_2
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem structure_differentiable_at_zero.finset_prod_x (h : symmetric_positive_definite_imaginary Ω) {α n' : Type} [Fintype α] [Fintype n'] [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, symmetric_positive_definite_imaginary (W i)) {l : α → ℝ} {G : α → V n' → ℂ}
    (hG : ∀ i, structure_differentiable_at_zero (W i) (l i) (G i)) (T : α → V n →ₗ[ℝ] V n') (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, affine_transform (W i) (T i a) = M i *ᵥ affine_transform Ω a)
    (hs : ∀ a b, ∑ i, l i * sym (T i a) (T i b) = k * sym a b) :
    structure_differentiable_at_zero Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  let v : V n → n → ℂ := fun a => ∑ i, (l i : ℂ) • (embed_real_to_complex_complex_exponential_fundamentals (T i a).1 ᵥ* M i) - (k : ℂ) • embed_real_to_complex_complex_exponential_fundamentals a.1
  have boolean_component_weight : ∀ a b, v a ⬝ᵥ affine_transform Ω b =
      ∑ i, (l i : ℂ) * (embed_real_to_complex_complex_exponential_fundamentals (T i a).1 ⬝ᵥ affine_transform (W i) (T i b)) - k * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ affine_transform Ω b = v b ⬝ᵥ affine_transform Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (sym (T i a) (T i b) : ℝ) = k * (sym a b : ℝ) := by
      exact_mod_cast hs a b
    rw [boolean_component_weight, boolean_component_weight, sym_antisymmetry_identity h.1 a b]
    simp only [fun i => sym_antisymmetry_identity (hW i).1 (T i a) (T i b), mul_add, Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (affine_transform Ω a) = v a ⬝ᵥ affine_transform Ω a := by
    intro a
    change _ = ∑ j, v a j * affine_transform Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (complex_exp_differentiable_complex_exponential_fundamentals.comp ?_) ?_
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
    rw [Finset.prod_mul_distrib, ← complex_exp_finset_sum, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, hq, boolean_component_weight]
    simp only [hM]
    congr 2
    ring

theorem symmetric_positive_definite_imaginary.gaussians_is_gaussian (h : symmetric_positive_definite_imaginary Ω) : structure_differentiable_at_zero Ω 1 (gaussian_lattice_product Ω) := by
  refine ⟨scaled_width_nnreal Ω, ?_, fun a => by simp [gaussian_lattice_product]⟩
  have := analytic_on_holomorphic_function_solution (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem symmetric_positive_definite_imaginary.gaussian_shift_on_base (h : symmetric_positive_definite_imaginary Ω) (l : (n → ℤ) × (n → ℤ)) :
    alg_ev_map 1 (energy_vector l) (gaussian_lattice_product Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • gaussian_lattice_product Ω := by
  funext a
  simp only [alg_ev_map, gaussian_lattice_product, Pi.smul_apply, smul_eq_mul]
  rw [omega_form_additive, gaussian_shift_lattice h.1, ← complex_exp_integer_pi, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals]
  congr 2
  have e : embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ affine_transform Ω (energy_vector l) =
      embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals (energy_vector l).1 + ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [affine_transform, dotProduct_add]; simp [embed_real_to_complex_complex_exponential_fundamentals, energy_vector, dotProduct]
  rw [Prod.fst_add, real_to_complex_additive, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    sym_antisymmetry_identity h.1 a (energy_vector l), sym_antisymmetric_complex_exponential_fundamentals a (energy_vector l), e, two_smul, dotProduct_add]
  push_cast; ring

theorem gaussian_even_symmetry (a : V n) : gaussian_lattice_product Ω (-a) = gaussian_lattice_product Ω a := by
  simp only [gaussian_lattice_product, omega_form_neg, gaussian_negation_invariance, Prod.fst_neg, real_to_complex_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem symmetric_positive_definite_imaginary.gaussian_power_formula (h : symmetric_positive_definite_imaginary Ω) (m : ℕ) (a : V n) :
    one_point_coords m Ω a = ex (m ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) • discrete_gaussian_lattice m Ω (affine_transform Ω a) := by
  funext b
  simp only [one_point_coords, discrete_gaussian_lattice, alg_ev_map, gaussian_lattice_product, Pi.smul_apply, smul_eq_mul]
  have e := sym_antisymmetry_identity h.1 ((m : ℝ) • a) (scaled_base_point b)
  rw [omega_form_additive, ← mul_assoc, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals, Prod.fst_add,
    real_to_complex_additive, add_dotProduct, dotProduct_add, dotProduct_add, e,
    sym_antisymmetric_complex_exponential_fundamentals ((m : ℝ) • a) (scaled_base_point b), omega_form_smul, Prod.smul_fst, real_to_complex_smul]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem symmetric_positive_definite_imaginary.gaussian_even_power_shift (h : symmetric_positive_definite_imaginary Ω) {m : ℕ} (hm : Even m) (a : V n) (l : (n → ℤ) × (n → ℤ)) :
    one_point_coords m Ω (a + energy_vector l) = ex (m ^ 2 * sym a (energy_vector l)) • one_point_coords m Ω a := by
  funext b
  have e1 : (m : ℝ) • energy_vector l = energy_vector ((m : ℤ) • l) := by
    ext i <;> simp [energy_vector]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have eval_rename_sum_inr_eq_aeval_map := congrFun (h.gaussian_shift_on_base ((m : ℤ) • l)) ((m : ℝ) • a + scaled_base_point b)
  rw [e2, one_smul, ← e1] at eval_rename_sum_inr_eq_aeval_map
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℝ) * sym (scaled_base_point b) (energy_vector l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • scaled_base_point b = energy_vector (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [energy_vector, scaled_base_point] <;> field_simp
      exact ⟨_, by rw [← sym_smul_left_complex_exponential_fundamentals_3, this, sym_lattice_formula]⟩
  simp only [one_point_coords, alg_ev_map, Pi.smul_apply, smul_eq_mul] at eval_rename_sum_inr_eq_aeval_map ⊢
  rw [← eval_rename_sum_inr_eq_aeval_map, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals,
    ← complex_exp_add_complex_exponential_fundamentals]
  congr 1
  rw [← mul_one (ex (_ + _ + _)), ← complex_exp_two_mul_integer N, ← complex_exp_add_complex_exponential_fundamentals]
  congr 1
  simp only [sym_add_right_complex_exponential_fundamentals_3, sym_smul_left_complex_exponential_fundamentals_3, sym_smul_right_complex_exponential_fundamentals_3,
    sym_antisymmetric_complex_exponential_fundamentals a (energy_vector l), sym_antisymmetric_complex_exponential_fundamentals (scaled_base_point b) (energy_vector l)]
  have : (N : ℂ) = (m : ℂ) * (sym (scaled_base_point b) (energy_vector l) : ℝ) := by exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem rational_points_dense_complex_exponential_fundamentals : Dense {a : V n | IsRat a} := by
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
  · ext i <;> simp [energy_vector] <;> field_simp

end ring_automorphism_lifting.K
