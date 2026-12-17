module
public import Proofs.fourier_vanishing_ideal

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MeasureTheory Filter Topology

variable {g : ℕ}

def fourier_transform_integral (f : (Fin g → ℝ) → ℂ) (m : Fin g → ℤ) : ℂ :=
  ∫ x : Fin g → ℝ, f x * exp (-(2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ))))

def torus_projection (x : Fin g → ℝ) : UnitAddTorus (Fin g) := fun i => (x i : AddCircle (1 : ℝ))

def periodic_sum_x (f : (Fin g → ℝ) → ℂ) (x : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, f (x + fun j => (n j : ℝ))

lemma summable_product_over_lattice {a : ℤ → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : Summable a) :
    Summable fun n : Fin g → ℤ => ∏ j, a (n j) := by
  classical
  refine summable_of_sum_le (c := (∑' k, a k) ^ g)
    (fun n => Finset.prod_nonneg fun j _ => ha _) ?_
  intro u
  calc ∑ n ∈ u, ∏ j, a (n j)
      ≤ ∑ n ∈ Fintype.piFinset (fun j : Fin g => u.image (fun n => n j)), ∏ j, a (n j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Fintype.mem_piFinset]
          intro j
          exact Finset.mem_image_of_mem _ hn
        · intro n _ _
          exact Finset.prod_nonneg fun j _ => ha _
    _ = ∏ j : Fin g, ∑ k ∈ u.image (fun n => n j), a k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _j : Fin g, ∑' k, a k := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact Finset.sum_nonneg fun k _ => ha k
        · intro j _
          exact Summable.sum_le_tsum _ (fun k _ => ha k) hs
    _ = (∑' k, a k) ^ g := by simp

private lemma torus_projection_quotient_map : IsOpenQuotientMap (torus_projection (g := g)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private lemma torus_eq_implies_integer_shift {x y : Fin g → ℝ} (h : torus_projection x = torus_projection y) :
    ∃ k : Fin g → ℤ, y = x + fun j => (k j : ℝ) := by
  have hk : ∀ j, ∃ k : ℤ, (k : ℝ) = y j - x j := by
    intro j
    have hj : ((y j - x j : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have := congrFun h j
      simp only [torus_projection] at this
      rw [AddCircle.coe_sub, this, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hj
    exact ⟨n, by simpa using hn⟩
  choose k hk using hk
  exact ⟨k, funext fun j => by simp [hk j]⟩

private lemma periodic_sum_invariant (f : (Fin g → ℝ) → ℂ) (x : Fin g → ℝ) (k : Fin g → ℤ) :
    periodic_sum_x f (x + fun j => (k j : ℝ)) = periodic_sum_x f x := by
  unfold periodic_sum_x
  rw [← (Equiv.addLeft k).tsum_eq (fun n : Fin g → ℤ => f (x + fun j => (n j : ℝ)))]
  congr 1 with n
  congr 1
  ext j
  simp [add_assoc]

private lemma summable_gaussian_on_integers {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2) := by
  have hn : Summable fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos (-a)).le (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr h
        nlinarith
    nlinarith
  exact Summable.of_nat_of_neg (by simpa using hn) (by simpa using hn)

private lemma continuous_periodization {f : (Fin g → ℝ) → ℂ} (hf : Continuous f) {c C : ℝ}
    (hc : 0 < c) (hb : ∀ x, ‖f x‖ ≤ C * ∏ j, Real.exp (-c * x j ^ 2)) :
    Continuous (periodic_sum_x f) := by
  have hP : 0 < ∏ j : Fin g, Real.exp (-c * (0 : Fin g → ℝ) j ^ 2) :=
    Finset.prod_pos fun j _ => Real.exp_pos _
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans (hb 0)
    exact le_of_mul_le_mul_right (by simpa using h0) hP
  rw [continuous_iff_continuousAt]
  intro x₀
  have hball : ∀ x ∈ Metric.closedBall x₀ 1, ∀ j, |x j| ≤ ‖x₀‖ + 1 := by
    intro x hx j
    have h1 : ‖x - x₀‖ ≤ 1 := by simpa [dist_eq_norm] using hx
    have h2 : |x j - x₀ j| ≤ 1 := by
      have := norm_le_pi_norm (x - x₀) j
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      linarith
    have h3 : |x₀ j| ≤ ‖x₀‖ := by
      have := norm_le_pi_norm x₀ j
      rwa [Real.norm_eq_abs] at this
    have h4 := abs_add_le (x j - x₀ j) (x₀ j)
    rw [sub_add_cancel] at h4
    linarith
  have hcont : ContinuousOn (fun x => ∑' n : Fin g → ℤ, f (x + fun j => (n j : ℝ)))
      (Metric.closedBall x₀ 1) := by
    refine continuousOn_tsum (u := fun n : Fin g → ℤ => C * ∏ j, (Real.exp (c * (‖x₀‖ + 1) ^ 2) *
      Real.exp (-(c / 2) * (n j : ℝ) ^ 2)))
      (fun n => (hf.comp (continuous_id.add continuous_const)).continuousOn) ?_ ?_
    · exact (summable_product_over_lattice (fun k => by positivity)
        ((summable_gaussian_on_integers (by positivity : 0 < c / 2)).mul_left _)).mul_left C
    · intro n x hx
      refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j _ => ?_)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht := hball x hx j
      have height_of_pair_u_one : (x j) ^ 2 ≤ (‖x₀‖ + 1) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ht 2
      simp only [Pi.add_apply]
      nlinarith [mul_nonneg hc.le (sq_nonneg (2 * x j + n j)),
        mul_nonneg hc.le (sub_nonneg.mpr height_of_pair_u_one)]
  exact hcont.continuousAt (Metric.closedBall_mem_nhds x₀ one_pos)

private lemma periodization_descends_to_torus {f : (Fin g → ℝ) → ℂ} (hf : Continuous f) {c C : ℝ} (hc : 0 < c)
    (hb : ∀ x, ‖f x‖ ≤ C * ∏ j, Real.exp (-c * x j ^ 2)) :
    ∃ F : C(UnitAddTorus (Fin g), ℂ), ∀ x, F (torus_projection x) = periodic_sum_x f x := by
  have hq := torus_projection_quotient_map (g := g)
  have hr : ∀ x, periodic_sum_x f (Function.surjInv hq.surjective (torus_projection x)) =
      periodic_sum_x f x := by
    intro x
    obtain ⟨k, hk⟩ := torus_eq_implies_integer_shift
      (Function.surjInv_eq hq.surjective (torus_projection x)).symm
    rw [hk, periodic_sum_invariant]
  refine ⟨⟨fun t => periodic_sum_x f (Function.surjInv hq.surjective t), ?_⟩, fun x => hr x⟩
  rw [hq.isQuotientMap.continuous_iff]
  have : (fun t => periodic_sum_x f (Function.surjInv hq.surjective t)) ∘ torus_projection =
      periodic_sum_x f := funext hr
  rw [this]
  exact continuous_periodization hf hc hb

private lemma torus_quotient_integer_shift_invariant (x : Fin g → ℝ) (n : Fin g → ℤ) :
    torus_projection (x + fun j => (n j : ℝ)) = torus_projection x := by
  funext i
  simp only [torus_projection, Pi.add_apply, AddCircle.coe_add, add_eq_left]
  exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨n i, by simp⟩

private lemma torus_fourier_formula (m : Fin g → ℤ) (x : Fin g → ℝ) :
    UnitAddTorus.mFourier (-m) (torus_projection x) =
      exp (-(2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torus_projection, Pi.neg_apply,
    fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma periodization_has_sum_to_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : (Fin g → ℝ) → E} (hφ : Integrable φ) :
    HasSum (fun n : Fin g → ℤ => ∫ x in {x : Fin g → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      φ (x + fun j => (n j : ℝ))) (∫ x, φ x) := by
  let s : (Fin g → ℤ) → Set (Fin g → ℝ) :=
    fun n => {x | ∀ i, x i ∈ Set.Ioc (n i : ℝ) (n i + 1)}
  have hm : ∀ n, MeasurableSet (s n) := by
    intro n
    have : s n = Set.univ.pi fun i => Set.Ioc (n i : ℝ) (n i + 1) := by ext; simp [s]
    rw [this]
    exact MeasurableSet.univ_pi fun i => measurableSet_Ioc
  have hceil : ∀ (n : Fin g → ℤ) (x : Fin g → ℝ) (i : Fin g), x ∈ s n → n i = ⌈x i⌉ - 1 := by
    intro n x i hx
    have h1 := (hx i).1
    have h2 := (hx i).2
    have : ⌈x i⌉ = n i + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    omega
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro n n' kernel_nonzero
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    exact kernel_nonzero (funext fun i => (hceil n x i hx).trans (hceil n' x i hx').symm)
  have hU : ⋃ n, s n = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
    push_cast
    constructor
    · linarith [Int.ceil_lt_add_one (x i)]
    · linarith [Int.le_ceil (x i)]
  have hsum := hasSum_integral_iUnion hm hd (by rw [hU]; exact hφ.integrableOn)
  rw [hU, Measure.restrict_univ] at hsum
  convert hsum using 1
  funext n
  have hpre : (fun x => x + fun j => (n j : ℝ)) ⁻¹' s n =
      {x : Fin g → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext x
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, Set.mem_Ioc]
    refine forall_congr' fun i => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hpre]
  exact (measurePreserving_add_right volume _).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) φ (s n)

private lemma fourier_coeff_equals_lattice_sum {f : (Fin g → ℝ) → ℂ} (hf : Continuous f) {c C : ℝ}
    (hc : 0 < c) (hb : ∀ x, ‖f x‖ ≤ C * ∏ j, Real.exp (-c * x j ^ 2))
    (F : C(UnitAddTorus (Fin g), ℂ)) (hF : ∀ x, F (torus_projection x) = periodic_sum_x f x)
    (m : Fin g → ℤ) : UnitAddTorus.mFourierCoeff F m = fourier_transform_integral f m := by
  have h_vf_bound : Continuous (torus_projection (g := g)) :=
    continuous_pi fun i => (continuous_quotient_mk').comp (continuous_apply i)
  let h : (Fin g → ℝ) → ℂ := fun x => UnitAddTorus.mFourier (-m) (torus_projection x) * f x
  have hG : Integrable (fun x : Fin g → ℝ => ∏ j, Real.exp (-c * x j ^ 2)) :=
    Integrable.fintype_prod (f := fun _ t => Real.exp (-c * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq hc
  have hh : Integrable h := by
    refine (hG.const_mul C).mono'
      (((UnitAddTorus.mFourier (-m)).continuous.comp h_vf_bound).mul hf).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    calc ‖h x‖ = ‖UnitAddTorus.mFourier (-m) (torus_projection x)‖ * ‖f x‖ := norm_mul _ _
      _ ≤ 1 * ‖f x‖ := by
        gcongr
        exact (ContinuousMap.norm_coe_le_norm _ _).trans UnitAddTorus.mFourier_norm.le
      _ ≤ C * ∏ j, Real.exp (-c * x j ^ 2) := by rw [one_mul]; exact hb x
  have hL : fourier_transform_integral f m = ∫ x, h x := by
    unfold fourier_transform_integral
    congr 1
    funext x
    simp only [h]
    rw [torus_fourier_formula, mul_comm]
  rw [hL, UnitAddTorus.mFourierCoeff, UnitAddTorus.integral_preimage _ 0]
  have height_product_bound_height_invariance_and_dependence : {x : Fin g → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin g → ℝ) i) ((0 : Fin g → ℝ) i + 1)} =
      {x : Fin g → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
    ext
    simp
  rw [height_product_bound_height_invariance_and_dependence]
  have existence_special_eigenvector : ∀ x : Fin g → ℝ, UnitAddTorus.mFourier (-m) (fun i => (x i : AddCircle (1 : ℝ))) •
      F (fun i => (x i : AddCircle (1 : ℝ))) = ∑' n : Fin g → ℤ, h (x + fun j => (n j : ℝ)) := by
    intro x
    have hx : F (fun i => (x i : AddCircle (1 : ℝ))) = periodic_sum_x f x := hF x
    rw [smul_eq_mul, hx, periodic_sum_x, ← tsum_mul_left]
    congr 1
    funext n
    simp only [h]
    rw [torus_quotient_integer_shift_invariant]
    rfl
  simp_rw [existence_special_eigenvector]
  rw [← integral_tsum_of_summable_integral_norm]
  · exact (periodization_has_sum_to_integral hh).tsum_eq
  · intro n
    exact (hh.comp_add_right _).integrableOn
  · exact (periodization_has_sum_to_integral hh.norm).summable

lemma poisson_summation_formula_gaussian_theta_transformations_3 {f : (Fin g → ℝ) → ℂ} (hf : Continuous f) {c C : ℝ}
    (hc : 0 < c) (hb : ∀ x, ‖f x‖ ≤ C * ∏ j, Real.exp (-c * x j ^ 2))
    (hs : Summable (fourier_transform_integral f)) :
    ∑' n : Fin g → ℤ, f (fun j => (n j : ℝ)) = ∑' m : Fin g → ℤ, fourier_transform_integral f m := by
  obtain ⟨F, hF⟩ := periodization_descends_to_torus hf hc hb
  have h_deg : UnitAddTorus.mFourierCoeff F = fourier_transform_integral f :=
    funext (fourier_coeff_equals_lattice_sum hf hc hb F hF)
  have h0 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (h_deg ▸ hs)
    (torus_projection (0 : Fin g → ℝ))
  have hm : ∀ i : Fin g → ℤ, UnitAddTorus.mFourier i (torus_projection (0 : Fin g → ℝ)) = 1 := by
    intro i
    simp [UnitAddTorus.mFourier, torus_projection]
  simp only [hm, smul_eq_mul, mul_one, h_deg] at h0
  rw [h0.tsum_eq, hF]
  simp [periodic_sum_x]


end bounded_height_framework_2.gaussian_theta_transformations
