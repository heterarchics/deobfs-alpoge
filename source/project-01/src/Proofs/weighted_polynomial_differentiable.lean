import Mathlib
import Proofs.abc_approximation_weighted
import Proofs.taylor_remainder_bound
import Proofs.derivative_continuity
import Proofs.exponential_polynomial_independence
import Proofs.analytic_approximation_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_exponential_polynomial

open Complex Metric Polynomial

theorem differentiable_on_composed_polynomial_weight {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (w : Fin (δ + 1) → Fin N → ℂ) : DifferentiableOn ℂ (weighted_polynomial_sum_abc_approximation_bounds g w) upper_half_plane_abc_analytic_foundation := by
  intro u hu
  have h_gj_eq_zero : ∀ j, DifferentiableAt ℂ (fun v => g j (e_anticommutation v)) u := fun j =>
    ((hg j).differentiableAt (isOpen_ball.mem_nhds (mobius_in_unit_ball hu))).comp u (exp_differentiable u)
  apply DifferentiableAt.differentiableWithinAt
  unfold weighted_polynomial_sum_abc_approximation_bounds
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact DifferentiableAt.fun_sum (fun j _ => (h_gj_eq_zero j).const_mul _)

theorem condition_translation_by_shift {μ : ℕ} {κ ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ}
    (h : rank_bound_inequality μ κ ρ (fun v => f (ζ + v)) 0) : rank_bound_inequality μ κ ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := h
  have intertwining_structured_decomposition_partition_2 : ∀ m, complex_adjoint_map m (fun v => f (ζ + v)) 0 = complex_adjoint_map m f ζ := by
    intro m
    unfold complex_adjoint_map
    rw [iteratedDeriv_comp_const_add]
    simp
  refine ⟨h1, ?_, l, hl, by rwa [← intertwining_structured_decomposition_partition_2], fun t ht => ?_⟩
  · have hc := hd.comp (s := ball ζ (2 * ρ)) (f := fun t => t - ζ) (by fun_prop)
      (fun t ht => by simpa [mem_ball, dist_eq_norm] using ht)
    exact hc.congr (fun t _ => by simp)
  · have := hb (t - ζ) (by simpa [mem_closedBall, dist_eq_norm] using ht)
    rw [← intertwining_structured_decomposition_partition_2]
    simpa using this

theorem derivative_additivity_abc_exponential_polynomial {f g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) {ζ : ℂ} (hζ : ζ ∈ s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) (l : ℕ) :
    complex_adjoint_map l (fun v => f v + g v) ζ = complex_adjoint_map l f ζ + complex_adjoint_map l g ζ := by
  unfold complex_adjoint_map
  rw [iteratedDeriv_fun_add ((hf.contDiffOn hs).contDiffAt (hs.mem_nhds hζ))
    ((hg.contDiffOn hs).contDiffAt (hs.mem_nhds hζ)), smul_add]

theorem reindex_weighted_sum_as_power_series {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (ζ : ℂ) :
    ∃ w' : Fin (δ + 1) → Fin N → ℂ, ∀ v : ℂ,
      weighted_polynomial_sum_abc_approximation_bounds g w (ζ + v) = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * weighted_sum_evaluation g w' j (e_anticommutation ζ * e_anticommutation v) := by
  set P : Fin (δ + 1) → Fin (δ + 1) → ℂ := fun i j => ((X + C ζ) ^ (i : ℕ)).coeff j with hP
  have house_pow_le_pow_house : ∀ (i : Fin (δ + 1)) (v : ℂ),
      (ζ + v) ^ (i : ℕ) = ∑ j : Fin (δ + 1), P i j * v ^ (j : ℕ) := by
    intro i v
    have h := eval_eq_sum_range' (p := (X + C ζ) ^ (i : ℕ)) (n := δ + 1)
      (by rw [natDegree_pow_X_add_C]; omega) v
    have h2 := Fin.sum_univ_eq_sum_range (fun j => ((X + C ζ) ^ (i : ℕ)).coeff j * v ^ j) (δ + 1)
    rw [← h2] at h
    simp only [eval_pow, eval_add, eval_X, eval_C] at h
    rw [add_comm]
    exact h
  refine ⟨fun j k => ∑ i, P i j * w i k, fun v => ?_⟩
  calc weighted_polynomial_sum_abc_approximation_bounds g w (ζ + v)
      = ∑ i : Fin (δ + 1), ∑ k : Fin N, ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (e_anticommutation ζ * e_anticommutation v)) := by
        simp only [weighted_polynomial_sum_abc_approximation_bounds, add_mul_single_index_vector_analyticity, house_pow_le_pow_house, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun j _ => by ring)))
    _ = ∑ k : Fin N, ∑ i : Fin (δ + 1), ∑ j : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (e_anticommutation ζ * e_anticommutation v)) := Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin (δ + 1), ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (e_anticommutation ζ * e_anticommutation v)) :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ j : Fin (δ + 1), ∑ k : Fin N, ∑ i : Fin (δ + 1),
          P i j * w i k * (v ^ (j : ℕ) * g k (e_anticommutation ζ * e_anticommutation v)) := Finset.sum_comm
    _ = ∑ j : Fin (δ + 1), v ^ (j : ℕ) * weighted_sum_evaluation g (fun j k => ∑ i, P i j * w i k) j (e_anticommutation ζ * e_anticommutation v) := by
        simp only [weighted_sum_evaluation, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun i _ => by ring)))

noncomputable def monomial_power_basis (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) (v : ℂ) : ℂ :=
  v ^ ((finProdFinEquiv.symm i).1 : ℕ) * e_anticommutation ((((finProdFinEquiv.symm i).2 : ℕ) : ℂ) * v)

theorem monomial_power_basis_differentiable (δ K : ℕ) (i : Fin ((δ + 1) * (K + 1))) : Differentiable ℂ (monomial_power_basis δ K i) := by
  unfold monomial_power_basis e_anticommutation
  fun_prop

theorem monomial_power_basis_sum_decomposition (δ K : ℕ) (c : Fin ((δ + 1) * (K + 1)) → ℂ) (v : ℂ) :
    ∑ i, c i * monomial_power_basis δ K i v = ∑ j : Fin (δ + 1),
      v ^ (j : ℕ) * ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * e_anticommutation v ^ (k : ℕ) := by
  rw [← finProdFinEquiv.sum_comp (fun i => c i * monomial_power_basis δ K i v), Fintype.sum_prod_type]
  simp only [monomial_power_basis, Equiv.symm_apply_apply, exp_nat_mul_abc_exponential_polynomial, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

theorem upper_half_plane_open : IsOpen {v : ℂ | -1 < v.im} := isOpen_lt continuous_const Complex.continuous_im

theorem upper_half_plane_connected : IsConnected {v : ℂ | -1 < v.im} :=
  ⟨⟨0, by simp⟩, (convex_halfSpace_im_gt (r := -1)).isPreconnected⟩

theorem ball_half_radius_in_upper_half_plane : ball (0 : ℂ) (2 * (1 / 4)) ⊆ {v : ℂ | -1 < v.im} := by
  intro v ratio_le_sum_cross
  have h1 : ‖v‖ < 2 * (1 / 4) := by simpa using ratio_le_sum_cross
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show -1 < v.im
  linarith

theorem monomial_power_basis_linear_independent (δ K : ℕ) :
    LinearIndependent ℂ (fun i => fun u : ({v : ℂ | -1 < v.im} : Set ℂ) => monomial_power_basis δ K i u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : ∀ u ∈ upper_half_plane_abc_analytic_foundation, ∑ j : Fin (δ + 1), u ^ (j : ℕ) *
      (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) j (e_anticommutation u) = 0 := by
    intro u hu
    have h0 : 0 < u.im := hu
    have hu' : -1 < u.im := by linarith
    have h := congrFun hc ⟨u, hu'⟩
    have h' : ∑ i, c i * monomial_power_basis δ K i u = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    rw [monomial_power_basis_sum_decomposition] at h'
    exact h'
  have h7 := abc_analytic_foundation.A.polynomial_independence_on_upper_half_plane δ
    (fun j q => ∑ k : Fin (K + 1), c (finProdFinEquiv (j, k)) * q ^ (k : ℕ)) hz
  intro i
  have hc0 := polynomial_vanishing_on_infinite_set
    (fun k => c (finProdFinEquiv ((finProdFinEquiv.symm i).1, k))) _ exp_image_infinite (by
      rintro z ⟨m, rfl⟩
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      refine h7 (finProdFinEquiv.symm i).1 _ ?_
      show 0 < (Complex.I * ((m : ℂ) + 1)).im
      simpa [Complex.mul_im] using hm)
  have hh := hc0 (finProdFinEquiv.symm i).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hh
  exact hh

noncomputable def weighted_monomial_function {N δ : ℕ} (g : Fin N → ℂ → ℂ) (p : Fin ((δ + 1) * N)) (u : ℂ) : ℂ :=
  u ^ ((finProdFinEquiv.symm p).1 : ℕ) * g (finProdFinEquiv.symm p).2 (e_anticommutation u)

theorem weighted_sum_expansion_identity {N δ : ℕ} (g : Fin N → ℂ → ℂ) (w : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 * weighted_monomial_function (δ := δ) g p u =
      weighted_polynomial_sum_abc_approximation_bounds g w u := by
  rw [← finProdFinEquiv.sum_comp (fun p => w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
    weighted_monomial_function (δ := δ) g p u), Fintype.sum_prod_type]
  simp only [weighted_monomial_function, Equiv.symm_apply_apply, weighted_polynomial_sum_abc_approximation_bounds, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem weighted_monomial_differentiable_on_ball {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (p : Fin ((δ + 1) * N)) : DifferentiableOn ℂ (weighted_monomial_function (δ := δ) g p) upper_half_plane_abc_analytic_foundation := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  unfold weighted_monomial_function
  refine DifferentiableAt.mul (by fun_prop) ?_
  exact ((hg _).differentiableAt (isOpen_ball.mem_nhds (mobius_in_unit_ball hu))).comp u
    (exp_differentiable u)

theorem upper_half_plane_is_connected : IsConnected upper_half_plane_abc_analytic_foundation :=
  ⟨⟨Complex.I, by simp [upper_half_plane_abc_analytic_foundation]⟩, abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_preconnected_abc_covering_taylor⟩

def power_bound_property (S : ℝ) : Set ℂ := {u | -1 ≤ u.re ∧ u.re ≤ 2 ∧ 3 / 4 ≤ u.im ∧ u.im ≤ S}

theorem rectangular_region_is_compact (S : ℝ) : IsCompact (power_bound_property S) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · simp only [power_bound_property, Set.ofPred_and]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  · refine isBounded_iff_forall_norm_le.2 ⟨2 + |S|, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have hasFDeriv_re_of_hasDerivAt : |u.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    have hasFDeriv_im_of_hasDerivAt : |u.im| ≤ |S| := by
      rw [abs_of_nonneg (by linarith)]
      exact le_trans h4 (le_abs_self S)
    linarith [Complex.norm_le_abs_re_add_abs_im u]

theorem shift_into {ζ v : ℂ} (hζ : 3 / 4 ≤ ζ.im) (ratio_le_sum_cross : v ∈ ball (0 : ℂ) (1 / 2)) : ζ + v ∈ upper_half_plane_abc_analytic_foundation := by
  have h1 : ‖v‖ < 1 / 2 := by simpa using ratio_le_sum_cross
  have h2 := abs_le.1 (Complex.abs_im_le_norm v)
  show 0 < (ζ + v).im
  rw [Complex.add_im]
  linarith

theorem ball_subset_x (S : ℝ) {ζ : ℂ} (hζ : ζ ∈ power_bound_property S) : ball ζ (2 * (1 / 4)) ⊆ upper_half_plane_abc_analytic_foundation := by
  intro z hz
  have h : z = ζ + (z - ζ) := by ring
  rw [h]
  have hz' : ‖z - ζ‖ < 2 * (1 / 4) := by simpa [dist_eq_norm] using hz
  exact shift_into hζ.2.2.1 (by rw [mem_ball_zero_iff]; linarith)

end abc_analytic_foundation.A.abc_exponential_polynomial
