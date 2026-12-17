import Proofs.matrix_cocycle_weight

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ex (X : real_matrix ι) : real_matrix ι := ∑ i ∈ Finset.range (Fintype.card ι + 1), ((i.factorial : ℝ)⁻¹) • X ^ i
def r_log_bound (g : real_matrix ι) : real_matrix ι := ∑ i ∈ Finset.range (Fintype.card ι), ((-1) ^ i / (i + 1) : ℝ) • (g - 1) ^ (i + 1)
def polynomial_data_structure (w : ι → ℝ) (l : Submodule ℝ (real_matrix ι)) : Prop :=
  ∀ X ∈ l, ge_pow_two w X ∧ (∀ t, diagonal_exp_weight w t * X * diagonal_exp_weight w (-t) ∈ l) ∧ ∀ X' ∈ l, X * X' - X' * X ∈ l
def exp_image (l : Submodule ℝ (real_matrix ι)) : Set (real_matrix ι) := ex '' l
def conjugate_clm (A : real_matrix ι) (l : Submodule ℝ (real_matrix ι)) : Submodule ℝ (real_matrix ι) := l.map (LinearMap.mulLeftRight ℝ (A, A⁻¹))
def pred_iff_subst (A g : real_matrix ι) : real_matrix ι := A * g * A⁻¹
def matrix_to_euclidean_space_matrix_cocycle_lyapunov : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] real_matrix ι where
  toFun u := Matrix.of fun i j => u (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def gaussian_measure_on_submodule (l : Submodule ℝ (real_matrix ι)) : Measure (real_matrix ι) :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.exp (-Real.pi * ‖u - (l.comap matrix_to_euclidean_space_matrix_cocycle_lyapunov).starProjection u‖ ^ 2))).map
    fun u => matrix_to_euclidean_space_matrix_cocycle_lyapunov ((l.comap matrix_to_euclidean_space_matrix_cocycle_lyapunov).starProjection u)
def to_algebra_object (l : Submodule ℝ (real_matrix ι)) (φ : real_matrix ι → ENNReal) (g : real_matrix ι) : ENNReal := ∫⁻ X, φ (g * ex X) ∂gaussian_measure_on_submodule l
def gamma_bound_to_self_bound (k h : Submodule ℝ (real_matrix ι)) : Submodule ℝ (real_matrix ι) := k ⊓ ((h.comap matrix_to_euclidean_space_matrix_cocycle_lyapunov)ᗮ).map matrix_to_euclidean_space_matrix_cocycle_lyapunov
def lo (w : ι → ℝ) : Submodule ℝ (real_matrix ι) := Submodule.span ℝ {X | ge_pow_two w X}
def proj_comp_distrib (l : Submodule ℝ (real_matrix ι)) (X : real_matrix ι) : real_matrix ι := matrix_to_euclidean_space_matrix_cocycle_lyapunov ((l.comap matrix_to_euclidean_space_matrix_cocycle_lyapunov).starProjection (WithLp.toLp 2 fun a => X a.1 a.2))
def moment_matrix (w : ι → ℝ) (l : Submodule ℝ (real_matrix ι)) (g : real_matrix ι) : real_matrix ι := Classical.epsilon fun t => t ∈ gamma_bound_to_self_bound (lo w) l ∧ ∃ X ∈ l, g = ex t * ex X
def good_pair_structure_bounded_linear_combination_extremality (f : real_matrix ι → ℝ) : Prop := ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, f g = MvPolynomial.eval (fun i => g i.1 i.2) p
def star_projection_convergence (l : ℕ → Submodule ℝ (real_matrix ι)) (l' : Submodule ℝ (real_matrix ι)) : Prop := ∀ X, Tendsto (fun n => proj_comp_distrib (l n) X) atTop (𝓝 (proj_comp_distrib l' X))
def integral_valuation_lift (φ : real_matrix ι → ℝ) : Prop := Continuous φ ∧ HasCompactSupport φ
def weak_convergence_of_measures_matrix_cocycle_lyapunov (μ : ℕ → Measure (real_matrix ι)) (μ' : Measure (real_matrix ι)) : Prop := ∀ φ, integral_valuation_lift φ → Tendsto (fun n => ∫ g, φ g ∂μ n) atTop (𝓝 (∫ g, φ g ∂μ'))
def valuation_bound_by_exp (w : ι → ℝ) (a : ℝ) (X : real_matrix ι) : Prop := ∀ i j, X i j ≠ 0 → a ≤ w i - w j
def lie_algebra_compatibility (w : ι → ℝ) (l : Submodule ℝ (real_matrix ι)) : Prop := ∀ X ∈ l, ∀ t, diagonal_exp_weight w t * X * diagonal_exp_weight w (-t) ∈ l
def eval_separating_set (l : Submodule ℝ (real_matrix ι)) (m : Measure (real_matrix ι)) : Prop := m (exp_image l)ᶜ = 0 ∧ ∀ φ : real_matrix ι → ℝ, AnalyticAt ℝ φ 1 →
  (∃ O ∈ 𝓝 (1 : real_matrix ι), ∀ᵐ g ∂m, g ∈ O → φ g = 0) → ∀ᶠ g in 𝓝[exp_image l] 1, φ g = 0

def weight_exponential_master_theorem : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), (∀ X, X ∈ lo w ↔ ge_pow_two w X) ∧ polynomial_data_structure w (lo w) ∧
  (∀ X, ge_pow_two w X → X ^ Fintype.card ι * X = 0 ∧ ge_pow_two w (ex X - 1) ∧ r_log_bound (ex X) = X ∧ (ex X)⁻¹ = ex (-X) ∧ (∀ s t : ℝ, ex ((s + t) • X) = ex (s • X) * ex (t • X)) ∧
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ex (s • X)) (ex (t • X) * X) t) ∧
  (∀ g, ge_pow_two w (g - 1) → IsUnit g ∧ ge_pow_two w (r_log_bound g) ∧ ex (r_log_bound g) = g ∧ ∀ g', ge_pow_two w (g' - 1) → ge_pow_two w (g * g' - 1)) ∧
  (∀ A X : real_matrix ι, IsUnit A → pred_iff_subst A (ex X) = ex (pred_iff_subst A X) ∧ pred_iff_subst A (r_log_bound X) = r_log_bound (pred_iff_subst A X)) ∧ (∀ i j : ι, good_pair_structure_bounded_linear_combination_extremality (ex · i j) ∧ good_pair_structure_bounded_linear_combination_extremality (r_log_bound · i j)) ∧
  (∀ A l, matrix_entries_are_polynomials_of_bounded_degree w A → matrix_entries_are_polynomials_of_bounded_degree w A⁻¹ ∧ (∀ t, A * diagonal_exp_weight w t = diagonal_exp_weight w t * A) ∧ (polynomial_data_structure w l → polynomial_data_structure w (conjugate_clm A l)))
def weight_graded_structure_theorem : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ c > (0 : ℝ), (∀ X, ge_pow_two w X ↔ valuation_bound_by_exp w c X) ∧
  (∀ a X X' Z Z', ge_pow_two w X → ge_pow_two w X' → ge_pow_two w Z → ge_pow_two w Z' → valuation_bound_by_exp w a (X - X') → valuation_bound_by_exp w a (Z - Z') →
    valuation_bound_by_exp w (a + c) (r_log_bound (ex X * ex Z) - X - Z - (r_log_bound (ex X' * ex Z') - X' - Z'))) ∧
  ∀ l, lie_algebra_compatibility w l → (∀ X ∈ l, ∀ a, (Matrix.of fun i j => if w i - w j = a then X i j else 0) ∈ l) ∧ (∀ a X, valuation_bound_by_exp w a X → valuation_bound_by_exp w a (proj_comp_distrib l X)) ∧
    (∀ X t, proj_comp_distrib l (diagonal_exp_weight w t * X * diagonal_exp_weight w (-t)) = diagonal_exp_weight w t * proj_comp_distrib l X * diagonal_exp_weight w (-t)) ∧ ∀ k, lie_algebra_compatibility w k → lie_algebra_compatibility w (gamma_bound_to_self_bound k l)
def filtration_measure_preserving_and_fixed_point : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure] (k : ℕ) (V : ℕ → Submodule ℝ F) (N : F → F), V 0 = ⊤ → V k = ⊥ → Antitone V →
    (∀ i x y, x - y ∈ V i → N x - N y ∈ V (i + 1)) → (∀ x y, x + N x = y ↔ x = (fun z => y - N z)^[k] 0) ∧
      (Measurable N → MeasurePreserving (fun x => x + N x) μ μ)
def submodule_measure_quotient_kernel_properties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (∀ l : Submodule ℝ (real_matrix ι), gaussian_measure_on_submodule l = (volume : Measure (l.comap matrix_to_euclidean_space_matrix_cocycle_lyapunov)).map fun u => matrix_to_euclidean_space_matrix_cocycle_lyapunov u.1) ∧
  (∀ h k : Submodule ℝ (real_matrix ι), h ≤ k → ((gaussian_measure_on_submodule (gamma_bound_to_self_bound k h)).prod (gaussian_measure_on_submodule h)).map (fun z => z.1 + z.2) = gaussian_measure_on_submodule k ∧ ∀ X, proj_comp_distrib (gamma_bound_to_self_bound k h) X = proj_comp_distrib k X - proj_comp_distrib h X) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (l : Y → Submodule ℝ (real_matrix ι)), (measurable_submodule_family l ↔ ∀ X, Measurable fun y => proj_comp_distrib (l y) X) ∧
    (measurable_submodule_family l → (∃ K : Kernel Y (real_matrix ι), IsSFiniteKernel K ∧ ∀ y, K y = gaussian_measure_on_submodule (l y)) ∧ Measurable fun y => Module.finrank ℝ (l y))
def submonoid_existence_from_submodule : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (S : Set (real_matrix ι → ℝ)) (V : Submonoid (real_matrix ι)), (∀ f ∈ S, good_pair_structure_bounded_linear_combination_extremality f) →
  (∀ g, g ∈ V ↔ ge_pow_two w (g - 1) ∧ ∀ f ∈ S, f g = 0) → (∀ g ∈ V, ∀ t, diagonal_exp_weight w t * g * diagonal_exp_weight w (-t) ∈ V) → ∃ l, polynomial_data_structure w l ∧ exp_image l = V
def maximality_from_non_relation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (real_matrix ι)), polynomial_data_structure w l →
  IsClosed (exp_image l) ∧ ∀ g ∈ exp_image l, conjugate_clm g l = l ∧ ∀ g' ∈ exp_image l, g * g' ∈ exp_image l
def submodule_measure_neg_invariance : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (real_matrix ι)), polynomial_data_structure w l → (gaussian_measure_on_submodule l).map Neg.neg = gaussian_measure_on_submodule l ∧
  ∀ g ∈ exp_image l, ((gaussian_measure_on_submodule l).map ex).map (g * ·) = (gaussian_measure_on_submodule l).map ex ∧ ((gaussian_measure_on_submodule l).map ex).map (· * g) = (gaussian_measure_on_submodule l).map ex
def height_bound_integral : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (h k : Submodule ℝ (real_matrix ι)), polynomial_data_structure w h → polynomial_data_structure w k → h ≤ k →
  ((gaussian_measure_on_submodule (gamma_bound_to_self_bound k h)).prod (gaussian_measure_on_submodule h)).map (fun z => ex z.1 * ex z.2) = (gaussian_measure_on_submodule k).map ex ∧ ∀ c, lie_algebra_compatibility w c → c ⊓ h = ⊥ → c ⊔ h = k →
    ∃ θ : real_matrix ι → real_matrix ι, (∀ i j, good_pair_structure_bounded_linear_combination_extremality (θ · i j)) ∧ (∀ g ∈ exp_image k, θ g ∈ c ∧ ex (-θ g) * g ∈ exp_image h) ∧ ∀ v ∈ c, ∀ g ∈ exp_image h, θ (ex v * g) = v
def polynomial_transfer_operator_existence : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ θ : (real_matrix ι →L[ℝ] real_matrix ι) → real_matrix ι → real_matrix ι,
  Continuous (Function.uncurry θ) ∧ (∀ i j, ∃ D, ∀ P, ∃ p : MvPolynomial (ι × ι) ℝ, p.totalDegree ≤ D ∧ ∀ g, θ P g i j = MvPolynomial.eval (fun a => g a.1 a.2) p) ∧
  ∀ l (P : real_matrix ι →L[ℝ] real_matrix ι), polynomial_data_structure w l → (∀ X, P X = proj_comp_distrib l X) →
    ∀ g, ge_pow_two w (g - 1) → moment_matrix w l g = θ P g ∧ moment_matrix w l g ∈ gamma_bound_to_self_bound (lo w) l ∧ ex (-moment_matrix w l g) * g ∈ exp_image l ∧ (∀ k ∈ exp_image l, moment_matrix w l (g * k) = moment_matrix w l g) ∧
      (∀ t, moment_matrix w l (diagonal_exp_weight w t * g * diagonal_exp_weight w (-t)) = diagonal_exp_weight w t * moment_matrix w l g * diagonal_exp_weight w (-t)) ∧ (r_log_bound g ∈ gamma_bound_to_self_bound (lo w) l → moment_matrix w l g = r_log_bound g) ∧
      ∀ m, polynomial_data_structure w m → l ≤ m → g ∈ exp_image m → moment_matrix w l g ∈ m
def projection_finite_fiber_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ j : real_matrix ι → Submodule ℝ (real_matrix ι) → NNReal,
  (∀ B l, IsUnit B → 0 < j B l ∧ (gaussian_measure_on_submodule l).map (pred_iff_subst B) = j B l • gaussian_measure_on_submodule (conjugate_clm B l)) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (B : Y → real_matrix ι) l, Measurable B → (∀ y, IsUnit (B y)) → measurable_submodule_family l → measurable_submodule_family (fun y => conjugate_clm (B y) (l y)) ∧ Measurable fun y => j (B y) (l y)
def smooth_fiber_analysis : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ),
  (∀ R : ℝ, ∃ C : NNReal, ∀ l, polynomial_data_structure w l → ∀ g, ge_pow_two w (g - 1) → to_algebra_object l ((ball 0 R).indicator 1) g ≤ C) ∧
  (∀ l l' φ, (∀ n, polynomial_data_structure w (l n)) → polynomial_data_structure w l' → star_projection_convergence l l' → integral_valuation_lift φ → ContinuousOn (fun g => ∫ X, φ (g * ex X) ∂gaussian_measure_on_submodule l') (exp_image (lo w)) ∧
    TendstoLocallyUniformlyOn (fun n g => ∫ X, φ (g * ex X) ∂gaussian_measure_on_submodule (l n)) (fun g => ∫ X, φ (g * ex X) ∂gaussian_measure_on_submodule l') atTop (exp_image (lo w))) ∧
  ∀ l, polynomial_data_structure w l → (∃ ρ : real_matrix ι → NNReal, Continuous ρ ∧ (∀ g, 0 < ρ g) ∧ ∀ g, ge_pow_two w (g - 1) → to_algebra_object l (ρ ·) g = 1) ∧
    ∀ (μ : Measure (real_matrix ι)) [SFinite μ] F φ, (∀ X ∈ l, μ.map (· * ex X) = μ) → Measurable F → Measurable φ →
      ∫⁻ g, F g * to_algebra_object l φ g ∂μ = ∫⁻ g, to_algebra_object l F g * φ g ∂μ
def analytic_polar_decomposition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ (O : Set (real_matrix ι)) (l d : real_matrix ι → real_matrix ι), IsOpen O ∧
  AnalyticOnNhd ℝ l O ∧ AnalyticOnNhd ℝ d O ∧ (∀ g : real_matrix ι, g.PosDef → g ∈ O) ∧
  (∀ g ∈ O, ∃ u, ge_pow_two w (l g - 1) ∧ matrix_entries_are_polynomials_of_bounded_degree w (d g) ∧ ge_pow_two (-w) (u - 1) ∧ g = l g * d g * u) ∧
  ∀ a b u, ge_pow_two w (a - 1) → matrix_entries_are_polynomials_of_bounded_degree w b → ge_pow_two (-w) (u - 1) → a * b * u ∈ O ∧ l (a * b * u) = a ∧ d (a * b * u) = b
def approximate_identity_measure_comparison : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → real_matrix ι → ℝ, (∀ i, integral_valuation_lift (φ i) ∧ 0 ≤ φ i) ∧
  (∀ ψ, integral_valuation_lift ψ → 0 ≤ ψ → ∃ j, ∀ ε > (0 : ℝ), ∃ i, ∀ g, |ψ g - φ i g| ≤ ε * φ j g) ∧
  (∀ (μ : ℕ → Measure (real_matrix ι)) μ', (∀ n, IsLocallyFiniteMeasure (μ n)) → IsLocallyFiniteMeasure μ' →
    (∀ i, Tendsto (fun n => ∫ g, φ i g ∂μ n) atTop (𝓝 (∫ g, φ i g ∂μ'))) → weak_convergence_of_measures_matrix_cocycle_lyapunov μ μ') ∧
  ∀ μ μ' : Measure (real_matrix ι), IsLocallyFiniteMeasure μ' → (∀ i, ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ ≤ ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ') → μ ≤ μ'
def analytic_ideal_preservation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → real_matrix ι → ℝ, (∀ i, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i)) ∧
  ∀ μ : Measure (real_matrix ι), IsLocallyFiniteMeasure μ → (∀ ξ : real_matrix ι → real_matrix ι, Continuous ξ → (∀ i, ∫ g, fderiv ℝ (φ i) g (ξ g) ∂μ = 0) →
      ∀ ψ : real_matrix ι → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ g, fderiv ℝ ψ g (ξ g) ∂μ = 0) ∧
    ∀ (w : ι → ℝ) X, ge_pow_two w X → ((∀ t : ℝ, μ.map (· * ex (t • X)) = μ) ↔ ∀ i, ∫ g, fderiv ℝ (φ i) g (g * X) ∂μ = 0)

def has_derivations_and_tau {𝕜 κ : Type} [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜) (D : ℕ) (p : MvPolynomial κ 𝕜) : Prop :=
  p.totalDegree ≤ D ∧ (fun x => f x - MvPolynomial.eval x p) =O[𝓝 0] fun x => ‖x‖ ^ (D + 1)
def degree_bound_with_logarithmic_growth : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜), (∀ D p q, has_derivations_and_tau f D p → has_derivations_and_tau f D q → p = q) ∧
  (AnalyticAt 𝕜 f 0 → (∀ D, ∃ p, has_derivations_and_tau f D p) ∧ ((∀ D, has_derivations_and_tau f D 0) → f =ᶠ[𝓝 0] 0)) ∧
  ∀ D D' p q m, has_derivations_and_tau f D p → has_derivations_and_tau f D' q → m.degree ≤ D → m.degree ≤ D' → p.coeff m = q.coeff m
def exponential_decay_tfae : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (u : κ → ℝ) (f : (κ → 𝕜) → 𝕜) (χ : ℝ), (∀ i, 0 < u i) → AnalyticAt 𝕜 f 0 →
  List.TFAE [∀ x : κ → 𝕜, Tendsto (fun t : ℝ => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) atTop (𝓝 0),
    TendstoLocallyUniformly (fun (t : ℝ) (x : κ → 𝕜) => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) 0 atTop,
    ∀ D p, has_derivations_and_tau f D p → ∀ m ∈ p.support, χ < m.sum fun i k => k * u i]
def submodule_measure_support_analyticity : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (real_matrix ι)) (m : Measure (real_matrix ι)), polynomial_data_structure w l → eval_separating_set l m →
  (∀ O ∈ 𝓝 (1 : real_matrix ι), m O ≠ 0) ∧ (∀ f, good_pair_structure_bounded_linear_combination_extremality f → (∀ᶠ g in 𝓝[exp_image l] 1, f g = 0) → ∀ g ∈ exp_image l, f g = 0) ∧
  (∀ O ∈ 𝓝 (1 : real_matrix ι), ∀ᶠ g in 𝓝[exp_image l] 1, ∀ φ : real_matrix ι → ℝ, AnalyticOnNhd ℝ φ O → (∀ᵐ g ∂m, g ∈ O → φ g = 0) → φ g = 0) ∧
  ∀ A, matrix_entries_are_polynomials_of_bounded_degree w A → eval_separating_set (conjugate_clm A l) (m.map (pred_iff_subst A))

end analytic_box_measure_dynamics.G
