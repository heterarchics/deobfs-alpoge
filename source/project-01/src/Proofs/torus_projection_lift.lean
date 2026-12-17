module
public import Proofs.symplectic_reduction_properties
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Complex Matrix MeasureTheory Set UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {g : ℕ}

private def real_to_complex_embedding (x : Fin g → ℝ) : Fin g → ℂ := fun j => (x j : ℂ)

private def torus_projection (x : Fin g → ℝ) : UnitAddTorus (Fin g) := fun j => (x j : UnitAddCircle)

private def fundamental_domain : Set (Fin g → ℝ) := Set.pi univ fun _ => Ioc (0 : ℝ) 1

private def lattice_character (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 k ⬝ᵥ z))

private lemma torus_projection_continuous : Continuous (real_to_complex_embedding (g := g)) :=
  continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)

private lemma torus_projection_add_lattice (x : Fin g → ℝ) (m : Fin g → ℤ) :
    real_to_complex_embedding (x + fun j => (m j : ℝ)) = real_to_complex_embedding x + int_to_complex_embedding_gaussian_theta_transformations_2 m := by
  funext j; simp [real_to_complex_embedding, int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma torus_projection_quotient_map : IsOpenQuotientMap (torus_projection (g := g)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private def lift_to_torus (P : (Fin g → ℝ) → ℂ) (t : UnitAddTorus (Fin g)) : ℂ :=
  P (Function.surjInv torus_projection_quotient_map.surjective t)

private lemma lift_to_torus_eval (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (x : Fin g → ℝ) :
    lift_to_torus P (torus_projection x) = P x := by
  set y := Function.surjInv torus_projection_quotient_map.surjective (torus_projection x)
  have hy : torus_projection y = torus_projection x := Function.surjInv_eq _ _
  have hn : ∀ j, ∃ n : ℤ, x j = y j + n := by
    intro j
    have h := congrFun hy j
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
    exact ⟨n, by simp at hn; linarith⟩
  choose n hn using hn
  have hx : x = y + fun j => (n j : ℝ) := funext fun j => by simp [hn j]
  change P y = P x
  rw [hx, hP]

private lemma lift_to_torus_continuous (P : (Fin g → ℝ) → ℂ) (hPc : Continuous P)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) : Continuous (lift_to_torus P) := by
  rw [← torus_projection_quotient_map.continuous_comp_iff]
  have h : lift_to_torus P ∘ torus_projection = P := funext (lift_to_torus_eval P hP)
  rw [h]
  exact hPc

private lemma fundamental_domain_measurable_gaussian_theta_transformations : MeasurableSet (fundamental_domain (g := g)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

private lemma fundamental_domain_subset_unit_cube_gaussian_theta_transformations : fundamental_domain (g := g) ⊆ Icc 0 1 := fun _ hx =>
  ⟨fun j => ((mem_univ_pi.mp hx) j).1.le, fun j => ((mem_univ_pi.mp hx) j).2⟩

private lemma fundamental_domain_volume_one_gaussian_theta_transformations : volume (fundamental_domain (g := g)) = 1 := by
  simp [fundamental_domain, volume_pi_pi, Real.volume_Ioc]

private lemma continuous_integrable_on_fundamental_domain_gaussian_theta_transformations {E : Type*} [NormedAddCommGroup E] {F : (Fin g → ℝ) → E}
    (hF : Continuous F) :
    IntegrableOn F fundamental_domain :=
  (hF.continuousOn.integrableOn_Icc).mono_set fundamental_domain_subset_unit_cube_gaussian_theta_transformations

private lemma fundamental_domain_seteq :
    {x : Fin g → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin g → ℝ) i) ((0 : Fin g → ℝ) i + 1)} = fundamental_domain := by
  ext x; simp [fundamental_domain]

private lemma torus_integral_equals_fundamental_domain_integral (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) :
    ∫ t, lift_to_torus P t = ∫ x in fundamental_domain, P x := by
  rw [integral_preimage _ 0, fundamental_domain_seteq]
  congr 1 with x
  exact lift_to_torus_eval P hP x

private lemma periodic_translation_invariance_of_integral (P : (Fin g → ℝ) → ℂ)
    (hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x) (t : Fin g → ℝ) :
    ∫ x in fundamental_domain, P (t + x) = ∫ x in fundamental_domain, P x := by
  have h_bound_61 : ∀ x (m : Fin g → ℤ), P (t + (x + fun j => (m j : ℝ))) = P (t + x) := by
    intro x m; rw [← add_assoc, hP]
  rw [← torus_integral_equals_fundamental_domain_integral P hP, ← torus_integral_equals_fundamental_domain_integral (fun x => P (t + x)) h_bound_61]
  have h : ∀ s, lift_to_torus (fun x => P (t + x)) s = lift_to_torus P (torus_projection t + s) := by
    intro s
    obtain ⟨x, rfl⟩ := torus_projection_quotient_map.surjective s
    rw [lift_to_torus_eval _ h_bound_61]
    have : torus_projection t + torus_projection x = torus_projection (t + x) := rfl
    rw [this, lift_to_torus_eval _ hP]
  simp_rw [h]
  exact integral_add_left_eq_self (lift_to_torus P) (torus_projection t)

private lemma pi_single_eq_smul_single_one (j : Fin g) (c : ℂ) : Pi.single j c = c • Pi.single j (1 : ℂ) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

private lemma differentiable_at_integral_shift (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (w : Fin g → ℂ) (j : Fin g) (s₀ : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => ∫ x in fundamental_domain, h (real_to_complex_embedding x + (w + s • Pi.single j 1)))
      s₀ := by
  set e : Fin g → ℂ := Pi.single j 1
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Continuous (fun p : (Fin g → ℝ) × ℂ => real_to_complex_embedding p.1 + (w + p.2 • e)) :=
    (torus_projection_continuous.comp continuous_fst).add
      (continuous_const.add (continuous_snd.smul continuous_const))
  have hK : IsCompact ((fun p : (Fin g → ℝ) × ℂ => real_to_complex_embedding p.1 + (w + p.2 • e)) ''
      (Icc 0 1 ×ˢ Metric.closedBall s₀ 2)) :=
    (isCompact_Icc.prod (isCompact_closedBall s₀ 2)).image map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  have hcont : ∀ s : ℂ, Continuous (fun x : Fin g → ℝ => h (real_to_complex_embedding x + (w + s • e))) :=
    fun s => hd.continuous.comp (torus_projection_continuous.add continuous_const)
  have hψ : ∀ x : Fin g → ℝ, Differentiable ℂ (fun s : ℂ => h (real_to_complex_embedding x + (w + s • e))) :=
    fun x => hd.comp ((differentiable_id.smul_const e).const_add w |>.const_add (real_to_complex_embedding x))
  have hderiv : ∀ (x : Fin g → ℝ) (s : ℂ),
      deriv (fun s : ℂ => h (real_to_complex_embedding x + (w + s • e))) s =
        fderiv ℂ h (real_to_complex_embedding x + (w + s • e)) e := by
    intro x s
    have h1 : HasDerivAt (fun s : ℂ => real_to_complex_embedding x + (w + s • e)) e s := by
      simpa using (((hasDerivAt_id s).smul_const e).const_add w).const_add (real_to_complex_embedding x)
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hmeas : Measurable (fun x : Fin g → ℝ =>
      deriv (fun s : ℂ => h (real_to_complex_embedding x + (w + s • e))) s₀) := by
    simp_rw [hderiv]
    exact (measurable_fderiv_apply_const ℂ h e).comp
      (torus_projection_continuous.add continuous_const).measurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F' := fun s x => deriv (fun s : ℂ => h (real_to_complex_embedding x + (w + s • e))) s)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (continuous_integrable_on_fundamental_domain_gaussian_theta_transformations (hcont s₀)) hmeas.aestronglyMeasurable ?_ ?_ ?_).2.differentiableAt
  · refine (ae_restrict_mem fundamental_domain_measurable_gaussian_theta_transformations).mono fun x hx s hs => ?_
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hψ x).diffContOnCl
      (C := C) (c := s) fun z hz => hC _ ⟨(x, z), ⟨fundamental_domain_subset_unit_cube_gaussian_theta_transformations hx, ?_⟩, rfl⟩
    · simpa using hb
    · rw [Metric.mem_closedBall]
      rw [Metric.mem_sphere] at hz
      rw [Metric.mem_ball] at hs
      linarith [dist_triangle z s s₀]
  · exact continuous_integrable_on_fundamental_domain_gaussian_theta_transformations continuous_const
  · exact Filter.Eventually.of_forall fun x s _ => ((hψ x) s).hasDerivAt

private lemma integral_invariant_under_lattice_shift (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) = h z) (w : Fin g → ℂ) (j : Fin g) (s : ℂ) :
    ∫ x in fundamental_domain, h (real_to_complex_embedding x + (w + s • Pi.single j 1)) =
      ∫ x in fundamental_domain, h (real_to_complex_embedding x + w) := by
  set φ := fun s : ℂ => ∫ x in fundamental_domain, h (real_to_complex_embedding x + (w + s • Pi.single j 1)) with hφ
  have h_phi_6 := differentiable_at_integral_shift h hd w j
  have hper : ∀ (s : ℂ) (t : ℝ), φ (s + t) = φ s := by
    intro s t
    have hP : ∀ x (m : Fin g → ℤ), h (real_to_complex_embedding (x + fun j => (m j : ℝ)) +
        (w + s • Pi.single j 1)) = h (real_to_complex_embedding x + (w + s • Pi.single j 1)) := by
      intro x m; rw [torus_projection_add_lattice, add_right_comm, hp]
    have key := periodic_translation_invariance_of_integral (fun x => h (real_to_complex_embedding x + (w + s • Pi.single j 1))) hP
      (Pi.single j t)
    have ratio_le_sum_cross : ∀ x : Fin g → ℝ, real_to_complex_embedding (Pi.single j t + x) + (w + s • Pi.single j 1) =
        real_to_complex_embedding x + (w + (s + t) • Pi.single j 1) := by
      intro x; funext i
      by_cases hi : i = j
      · subst hi; simp [real_to_complex_embedding]; ring
      · simp [real_to_complex_embedding, hi]
    simp only [ratio_le_sum_cross] at key
    exact key
  have hderiv : ∀ s₀, deriv φ s₀ = 0 := by
    intro s₀
    obtain ⟨L, hL⟩ : ∃ L, HasDerivAt φ L s₀ := ⟨_, (h_phi_6 s₀).hasDerivAt⟩
    have hL' : HasDerivAt φ L (s₀ + ((0 : ℝ) : ℂ)) := by simpa using hL
    have h1 := (hL'.comp_const_add s₀ ((0 : ℝ) : ℂ)).comp_ofReal
    have h2 : (fun r : ℝ => φ (s₀ + r)) = fun _ => φ s₀ := funext fun r => hper s₀ r
    rw [h2] at h1
    rw [hL.deriv]
    exact h1.unique (hasDerivAt_const _ _)
  have := is_const_of_deriv_eq_zero (fun s => h_phi_6 s) hderiv s 0
  simpa [hφ] using this

private lemma integral_invariant_under_integer_shift (h : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ h)
    (hp : ∀ z (m : Fin g → ℤ), h (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) = h z) (w : Fin g → ℂ) :
    ∫ x in fundamental_domain, h (real_to_complex_embedding x + w) = ∫ x in fundamental_domain, h (real_to_complex_embedding x) := by
  have key : ∀ S : Finset (Fin g), ∫ x in fundamental_domain, h (real_to_complex_embedding x + ∑ j ∈ S, Pi.single j (w j)) =
      ∫ x in fundamental_domain, h (real_to_complex_embedding x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, add_comm (Pi.single j (w j) : Fin g → ℂ), pi_single_eq_smul_single_one,
        integral_invariant_under_lattice_shift h hd hp, ih]
  simpa [Finset.univ_sum_single] using key Finset.univ

private lemma summable_product_over_finite_index_gaussian_summability_theta_differentiability :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have h_prod_bound := summable_product_over_finite_index_gaussian_summability_theta_differentiability g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) h_prod_bound (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summable_gaussian_exponential :
    Summable fun n : ℤ => Real.exp (-(2 * Real.pi) * |(n : ℝ)|) := by
  have hg : Summable fun n : ℕ => Real.exp (-(2 * Real.pi)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.mpr (show -(2 * Real.pi) < 0 by linarith [Real.pi_pos]))
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring
  · exact hg.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; simp; ring

private lemma lattice_dot_product_real_part (k : Fin g → ℤ) (x : Fin g → ℝ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 k ⬝ᵥ real_to_complex_embedding x = ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp [int_to_complex_embedding_gaussian_theta_transformations_2, real_to_complex_embedding, dotProduct]

private lemma character_additive_in_second_arg_gaussian_theta_transformations (k : Fin g → ℤ) (z z' : Fin g → ℂ) :
    lattice_character k (z + z') = lattice_character k z * lattice_character k z' := by
  simp only [lattice_character, dotProduct_add, mul_add, exp_add]

private lemma character_additive_in_first_arg_gaussian_theta_transformations (k l : Fin g → ℤ) (z : Fin g → ℂ) :
    lattice_character (k + l) z = lattice_character k z * lattice_character l z := by
  have h : int_to_complex_embedding_gaussian_theta_transformations_2 (k + l) = int_to_complex_embedding_gaussian_theta_transformations_2 k + int_to_complex_embedding_gaussian_theta_transformations_2 l := by funext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]
  simp only [lattice_character, h, add_dotProduct, mul_add, exp_add]

private lemma character_zero_exponent_is_one (z : Fin g → ℂ) : lattice_character 0 z = 1 := by
  simp [lattice_character, int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct]

private lemma character_zero_argument_is_one (k : Fin g → ℤ) : lattice_character k 0 = 1 := by
  simp [lattice_character]

private lemma character_inverse (k : Fin g → ℤ) (z : Fin g → ℂ) :
    lattice_character (-k) z * lattice_character k z = 1 := by
  rw [← character_additive_in_first_arg_gaussian_theta_transformations, neg_add_cancel, character_zero_exponent_is_one]

private lemma character_trivial_on_lattice (k m : Fin g → ℤ) : lattice_character k (int_to_complex_embedding_gaussian_theta_transformations_2 m) = 1 := by
  have h : int_to_complex_embedding_gaussian_theta_transformations_2 k ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m = ((∑ j, k j * m j : ℤ) : ℂ) := by
    simp [int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct]
  rw [lattice_character, h, show 2 * (Real.pi : ℂ) * I * ((∑ j, k j * m j : ℤ) : ℂ) =
    ((∑ j, k j * m j : ℤ) : ℂ) * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

private lemma character_norm_formula (k : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖lattice_character k z‖ = Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) := by
  rw [lattice_character, Complex.norm_exp]
  congr 1
  simp [int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct, Complex.mul_re, Complex.mul_im, Finset.mul_sum]

private lemma character_unitary_on_real (k : Fin g → ℤ) (x : Fin g → ℝ) :
    ‖lattice_character k (real_to_complex_embedding x)‖ = 1 := by
  rw [character_norm_formula]
  simp [real_to_complex_embedding]

private lemma character_differentiable (k : Fin g → ℤ) : Differentiable ℂ (lattice_character k) := by
  unfold lattice_character dotProduct
  fun_prop

private lemma fourier_equals_character_on_real (k : Fin g → ℤ) (x : Fin g → ℝ) :
    mFourier k (torus_projection x) = lattice_character k (real_to_complex_embedding x) := by
  simp only [mFourier, ContinuousMap.coe_mk, torus_projection, fourier_coe_apply, lattice_character,
    lattice_dot_product_real_part]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def fourier_coefficient_integral (f : (Fin g → ℂ) → ℂ) (k : Fin g → ℤ) : ℂ :=
  ∫ x in fundamental_domain, lattice_character (-k) (real_to_complex_embedding x) * f (real_to_complex_embedding x)

private lemma fourier_coefficient_translation (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) = f z) (k : Fin g → ℤ) (w : Fin g → ℂ) :
    ∫ x in fundamental_domain, lattice_character (-k) (real_to_complex_embedding x) * f (real_to_complex_embedding x + w) =
      lattice_character k w * fourier_coefficient_integral f k := by
  have hh : Differentiable ℂ (fun z => lattice_character (-k) z * f z) :=
    (character_differentiable _).mul hd
  have eval_nonzero_4 : ∀ z (m : Fin g → ℤ), lattice_character (-k) (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) * f (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) =
      lattice_character (-k) z * f z := by
    intro z m; rw [character_additive_in_second_arg_gaussian_theta_transformations, character_trivial_on_lattice, mul_one, hp]
  have key := integral_invariant_under_integer_shift (fun z => lattice_character (-k) z * f z) hh eval_nonzero_4 w
  simp only [character_additive_in_second_arg_gaussian_theta_transformations] at key
  rw [fourier_coefficient_integral, ← key, ← integral_const_mul]
  congr 1 with x
  have h1 := character_inverse k w
  linear_combination (-(lattice_character (-k) (real_to_complex_embedding x) * f (real_to_complex_embedding x + w))) * h1

private lemma fourier_coefficient_exponential_decay (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) = f z) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ k, ‖fourier_coefficient_integral f k‖ ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Continuous (fun p : (Fin g → ℝ) × (Fin g → ℝ) =>
      real_to_complex_embedding p.1 + I • real_to_complex_embedding p.2) :=
    (torus_projection_continuous.comp continuous_fst).add
      ((torus_projection_continuous.comp continuous_snd).const_smul I)
  have hK : IsCompact ((fun p : (Fin g → ℝ) × (Fin g → ℝ) => real_to_complex_embedding p.1 + I • real_to_complex_embedding p.2)
      '' (Icc 0 1 ×ˢ Icc (-(fun _ => R)) (fun _ => R))) :=
    (isCompact_Icc.prod isCompact_Icc).image map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  refine ⟨M, fun k => ?_⟩
  set y : Fin g → ℝ := fun j => if 0 ≤ k j then -R else R with h_y_def_2
  have hy : y ∈ Icc (-(fun _ => R)) (fun _ => R) := by
    constructor <;> intro j <;> simp only [y, Pi.neg_apply] <;> split_ifs <;> linarith
  have key := fourier_coefficient_translation f hd hp k (I • real_to_complex_embedding y)
  have hc : fourier_coefficient_integral f k = lattice_character (-k) (I • real_to_complex_embedding y) *
      ∫ x in fundamental_domain, lattice_character (-k) (real_to_complex_embedding x) * f (real_to_complex_embedding x + I • real_to_complex_embedding y) := by
    rw [key, ← mul_assoc, character_inverse, one_mul]
  have hj : ∀ j, (((-k) j : ℤ) : ℝ) * ((I • real_to_complex_embedding y) j).im = R * |(k j : ℝ)| := by
    intro j
    simp only [y, real_to_complex_embedding, Pi.smul_apply, smul_eq_mul, Complex.mul_im, I_re, I_im,
      ofReal_re, ofReal_im, Pi.neg_apply, Int.cast_neg]
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; ring
  have h1 : ‖lattice_character (-k) (I • real_to_complex_embedding y)‖ =
      Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) := by
    rw [character_norm_formula]
    simp_rw [hj, ← Finset.mul_sum]
    ring_nf
  have h2 : ‖∫ x in fundamental_domain, lattice_character (-k) (real_to_complex_embedding x) *
      f (real_to_complex_embedding x + I • real_to_complex_embedding y)‖ ≤ M := by
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := fundamental_domain (g := g))
      (C := M) (by simp [fundamental_domain_volume_one_gaussian_theta_transformations]) (f := fun x => lattice_character (-k) (real_to_complex_embedding x) *
        f (real_to_complex_embedding x + I • real_to_complex_embedding y)) fun x hx => by
      rw [norm_mul, character_unitary_on_real, one_mul]
      exact hM _ ⟨(x, y), ⟨fundamental_domain_subset_unit_cube_gaussian_theta_transformations hx, hy⟩, rfl⟩
    simpa [Measure.real, fundamental_domain_volume_one_gaussian_theta_transformations] using hb
  rw [hc, norm_mul, h1, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma fourier_series_converges_to_f (f : (Fin g → ℂ) → ℂ) (hd : Differentiable ℂ f)
    (hp : ∀ z (m : Fin g → ℤ), f (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) = f z) (z : Fin g → ℂ) :
    HasSum (fun k => fourier_coefficient_integral f k * lattice_character k z) (f z) := by
  set P : (Fin g → ℝ) → ℂ := fun x => f (real_to_complex_embedding x + z) with h_p_def_4
  have hPc : Continuous P := hd.continuous.comp (torus_projection_continuous.add continuous_const)
  have hP : ∀ x (m : Fin g → ℤ), P (x + fun j => (m j : ℝ)) = P x := by
    intro x m; simp only [P]; rw [torus_projection_add_lattice, add_right_comm, hp]
  set F : C(UnitAddTorus (Fin g), ℂ) := ⟨lift_to_torus P, lift_to_torus_continuous P hPc hP⟩
  have hcoeff : ∀ k, mFourierCoeff F k = fourier_coefficient_integral f k * lattice_character k z := by
    intro k
    rw [mFourierCoeff_eq_integral F k 0]
    rw [fundamental_domain_seteq, mul_comm, ← fourier_coefficient_translation f hd hp k z]
    congr 1 with x
    change mFourier (-k) (torus_projection x) • lift_to_torus P (torus_projection x) = _
    rw [lift_to_torus_eval P hP, fourier_equals_character_on_real, smul_eq_mul]
  set R : ℝ := ∑ j, |(z j).im| + 1 with r_def
  obtain ⟨M, hM⟩ := fourier_coefficient_exponential_decay f hd hp R (by positivity)
  have omega1_relation : 0 ≤ M := (norm_nonneg _).trans (by simpa using hM 0)
  have h_smoothness_bound : Summable fun k : Fin g → ℤ => M * ∏ j, Real.exp (-(2 * Real.pi) * |(k j : ℝ)|) :=
    (summable_product_over_finite_index_gaussian_summability_theta_differentiability g (fun _ n => Real.exp (-(2 * Real.pi) * |(n : ℝ)|))
      (fun _ _ => (Real.exp_pos _).le) fun _ => summable_gaussian_exponential).mul_left M
  have hsum : Summable (mFourierCoeff F) := by
    refine Summable.of_norm_bounded h_smoothness_bound fun k => ?_
    rw [hcoeff, norm_mul, character_norm_formula, ← Real.exp_sum]
    have exp_nilpotent_intertiner : -(2 * Real.pi * R * ∑ j, |(k j : ℝ)|) + -(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)
        ≤ ∑ j, -(2 * Real.pi) * |(k j : ℝ)| := by
      have hle : -(∑ j, (k j : ℝ) * (z j).im) ≤ (R - 1) * ∑ j, |(k j : ℝ)| := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hb : |(z j).im| ≤ R - 1 := by
          rw [r_def, add_sub_cancel_right]
          exact Finset.single_le_sum (f := fun i => |(z i).im|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ j)
        have h1 : -((k j : ℝ) * (z j).im) ≤ |(k j : ℝ)| * |(z j).im| := by
          rw [← abs_mul]; exact neg_le_abs _
        nlinarith [abs_nonneg (k j : ℝ)]
      rw [← Finset.mul_sum]
      nlinarith [Real.pi_pos]
    calc ‖fourier_coefficient_integral f k‖ * Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im))
        ≤ M * Real.exp (-(2 * Real.pi * R * ∑ j, |(k j : ℝ)|)) *
          Real.exp (-(2 * Real.pi * ∑ j, (k j : ℝ) * (z j).im)) :=
          mul_le_mul_of_nonneg_right (hM k) (Real.exp_pos _).le
      _ ≤ M * Real.exp (∑ j, -(2 * Real.pi) * |(k j : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exp_nilpotent_intertiner) omega1_relation
  have key := hasSum_mFourier_series_apply_of_summable hsum (torus_projection 0)
  have h0 : real_to_complex_embedding (0 : Fin g → ℝ) = 0 := by funext j; simp [real_to_complex_embedding]
  convert key using 1
  · funext k
    rw [hcoeff, fourier_equals_character_on_real, smul_eq_mul, h0, character_zero_argument_is_one, mul_one]
  · change _ = lift_to_torus P (torus_projection 0)
    rw [lift_to_torus_eval P hP]
    simp [P, h0]

private lemma fourier_coefficient_modular_transform {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (hf : modular_form_transformation_property a τ f) (k m : Fin g → ℤ) :
    lattice_character k (τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) * fourier_coefficient_integral f k =
      exp (-(Real.pi * I * a * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m))) *
        fourier_coefficient_integral f (k + (a : ℤ) • m) := by
  have hp : ∀ z (m : Fin g → ℤ), f (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) = f z := fun z m => (hf.2 m z).1
  rw [← fourier_coefficient_translation f hf.1 hp k, fourier_coefficient_integral, ← integral_const_mul]
  congr 1 with x
  rw [(hf.2 m (real_to_complex_embedding x)).2]
  have hm : int_to_complex_embedding_gaussian_theta_transformations_2 (-((a : ℤ) • m)) = -((a : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 m) := by
    funext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]
  have h1 : lattice_character (-(k + (a : ℤ) • m)) (real_to_complex_embedding x) = lattice_character (-k) (real_to_complex_embedding x) *
      exp (-(2 * Real.pi * I * a * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ real_to_complex_embedding x))) := by
    rw [neg_add, character_additive_in_first_arg_gaussian_theta_transformations]
    congr 1
    rw [lattice_character, hm, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring_nf
  rw [h1, show ∀ A B : ℂ, exp (-A - B) = exp (-A) * exp (-B) from fun A B => by
    rw [sub_eq_add_neg, exp_add]]
  ring

private lemma symmetric_matrix_dot_product_gaussian_theta_transformations {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u v : Fin g → ℂ) : u ⬝ᵥ τ *ᵥ v = v ⬝ᵥ τ *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma symmetric_matrix_quadratic_expansion {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v u : Fin g → ℂ) (c : ℂ) :
    (v + c • u) ⬝ᵥ τ *ᵥ (v + c • u) =
      v ⬝ᵥ τ *ᵥ v + 2 * c * (v ⬝ᵥ τ *ᵥ u) + c ^ 2 * (u ⬝ᵥ τ *ᵥ u) := by
  have hs := symmetric_matrix_dot_product_gaussian_theta_transformations hτ u v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hs]
  ring

private def gaussian_factor_fourier_coeff (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (k : Fin g → ℤ) : ℂ :=
  fourier_coefficient_integral f k * exp (-(Real.pi * I / a * (int_to_complex_embedding_gaussian_theta_transformations_2 k ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 k)))

private lemma gaussian_factor_periodicity {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {f : (Fin g → ℂ) → ℂ}
    (ha : 0 < a) (hτ : τ.IsSymm) (hf : modular_form_transformation_property a τ f) (k m : Fin g → ℤ) :
    gaussian_factor_fourier_coeff a τ f (k + (a : ℤ) • m) = gaussian_factor_fourier_coeff a τ f k := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := fourier_coefficient_modular_transform hf k m
  set A := Real.pi * I * a * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)
  have hc : fourier_coefficient_integral f (k + (a : ℤ) • m) =
      exp A * lattice_character k (τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) * fourier_coefficient_integral f k := by
    rw [mul_assoc, h, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have ratio_le_sum_cross : int_to_complex_embedding_gaussian_theta_transformations_2 (k + (a : ℤ) • m) = int_to_complex_embedding_gaussian_theta_transformations_2 k + (a : ℂ) • int_to_complex_embedding_gaussian_theta_transformations_2 m := by
    funext j; simp [int_to_complex_embedding_gaussian_theta_transformations_2]
  rw [gaussian_factor_fourier_coeff, gaussian_factor_fourier_coeff, hc, ratio_le_sum_cross, symmetric_matrix_quadratic_expansion hτ, lattice_character]
  rw [show ∀ X Y c Z : ℂ, X * Y * c * Z = c * (X * Y * Z) from fun _ _ _ _ => by ring,
    ← exp_add, ← exp_add]
  congr 2
  simp only [A]
  field_simp
  ring

theorem theta_span_submodule_main : theta_span_submodule := by
  intro g a τ ha hτ f hf
  have hp : ∀ z (m : Fin g → ℤ), f (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) = f z := fun z m => (hf.2 m z).1
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpos : (0 : ℤ) < a := by exact_mod_cast ha
  set idx : (Fin g → Fin a) × (Fin g → ℤ) → (Fin g → ℤ) :=
    fun p => (fun j => ((p.1 j : ℕ) : ℤ)) + (a : ℤ) • p.2 with hidx
  have key : ∀ (r r' : ℕ) (s s' : ℤ), r < a → r' < a → (r : ℤ) + a * s = r' + a * s' →
      r = r' ∧ s = s' := by
    intro r r' s s' hr hr' h
    have h1 : ((r : ℤ) + a * s) % a = ((r' : ℤ) + a * s') % a := by rw [h]
    rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr')] at h1
    have h_r_le_r_prime : r = r' := by exact_mod_cast h1
    subst h_r_le_r_prime
    exact ⟨rfl, mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne') (by linarith)⟩
  have hbij : Function.Bijective idx := by
    constructor
    · rintro ⟨u, n⟩ ⟨u', n'⟩ h
      have hj : ∀ j, (u j : ℕ) = u' j ∧ n j = n' j := fun j =>
        key _ _ _ _ (u j).2 (u' j).2 (by simpa [idx] using congrFun h j)
      exact Prod.ext (funext fun j => Fin.ext (hj j).1) (funext fun j => (hj j).2)
    · intro k
      refine ⟨(fun j => ⟨(k j % a).toNat, ?_⟩, fun j => k j / a), ?_⟩
      · have := Int.emod_nonneg (k j) hpos.ne'; have := Int.emod_lt_of_pos (k j) hpos; omega
      · funext j
        simp only [idx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
        rw [Int.emod_def]
        ring
  set e := Equiv.ofBijective idx hbij
  have log_height_bound_2 : ∀ (z : Fin g → ℂ) (u : Fin g → Fin a) (n : Fin g → ℤ),
      gaussian_factor_fourier_coeff a τ f (fun j => ((u j : ℕ) : ℤ)) *
        (let w : Fin g → ℂ := fun j => n j + (((u j : ℕ) : ℤ) : ℂ) / a;
          exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))) =
      fourier_coefficient_integral f (idx (u, n)) * lattice_character (idx (u, n)) z := by
    intro z u n
    have h_idx_eq : idx (u, n) = (fun j => ((u j : ℕ) : ℤ)) + (a : ℤ) • n := rfl
    rw [← gaussian_factor_periodicity ha hτ.1 hf (fun j => ((u j : ℕ) : ℤ)) n, ← h_idx_eq]
    have hw : (fun j => (n j : ℂ) + (((u j : ℕ) : ℤ) : ℂ) / a) =
        (a : ℂ)⁻¹ • int_to_complex_embedding_gaussian_theta_transformations_2 (idx (u, n)) := by
      funext j
      simp only [int_to_complex_embedding_gaussian_theta_transformations_2, hidx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    dsimp only
    rw [hw, gaussian_factor_fourier_coeff, lattice_character, mul_assoc, ← exp_add]
    congr 2
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hfz : f = ∑ u : Fin g → Fin a, gaussian_factor_fourier_coeff a τ f (fun j => ((u j : ℕ) : ℤ)) •
      theta_series_sum_gaussian_theta_transformations_3 a τ (fun j => ((u j : ℕ) : ℤ)) := by
    funext z
    have hs := fourier_series_converges_to_f f hf.1 hp z
    rw [← e.hasSum_iff] at hs
    have last_component_3 : ∀ u : Fin g → Fin a,
        HasSum (fun n => ((fun k => fourier_coefficient_integral f k * lattice_character k z) ∘ e) (u, n))
          (gaussian_factor_fourier_coeff a τ f (fun j => ((u j : ℕ) : ℤ)) *
            theta_series_sum_gaussian_theta_transformations_3 a τ (fun j => ((u j : ℕ) : ℤ)) z) := by
      intro u
      convert (hs.summable.prod_factor u).hasSum using 1
      rw [theta_series_sum_gaussian_theta_transformations_3, ← tsum_mul_left]
      exact tsum_congr fun n => log_height_bound_2 z u n
    have hsum := hs.prod_fiberwise last_component_3
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hsum.unique (hasSum_fintype _)
  rw [hfz]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end bounded_height_framework_2.gaussian_theta_transformations
