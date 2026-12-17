module
public import Proofs.weighted_homogeneous_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.weighted_homogeneous_main_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Matrix

private theorem weighted_homogeneous_aeval_scaling_weighted_homogeneous_main_theorem {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

public theorem main_theorem_30 : homogeneous_derivative_vanishing := by
  intro g M s R hR τ hτ E₀ h_disjoint_surj_2 a κ μ B kappa_theta_bound hB h_lift_preserves_pair
  have hκ : κ ≠ 0 := left_ne_zero_of_mul kappa_theta_bound
  have zero_lin_term_eq_one : theta_series_zero_linear_term M τ a ≠ 0 := right_ne_zero_of_mul kappa_theta_bound
  have hQ : ∀ e e' : even_indexed_pair_type g M, ∑ j, ∑ k, B j k *
      (rational_point_lattice_term {j} M τ 0 e.1 * rational_point_lattice_term {k} M τ 0 e'.1) = 0 := by
    intro e e'
    obtain ⟨hb, h_tau_commutes⟩ := hR a e e'
    have h := h_tau_commutes τ hτ
    dsimp only at h
    obtain ⟨h1, h2⟩ := h
    simp only [eval_even_pair] at h2
    set r := fun c => aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M τ))
      (R a e e' c) with hr
    have homogeneous_scaling_identity : ∀ c, aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) fun b =>
        κ * theta_series_zero_linear_term M τ b) (R a e e' c) = κ ^ 3 * r c := by
      intro c
      rw [show (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) fun b => κ * theta_series_zero_linear_term M τ b) =
        fun v => κ ^ (v.elim 0 fun _ => 1) * v.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M τ) from
          funext fun o => by cases o <;> simp]
      exact weighted_homogeneous_aeval_scaling_weighted_homogeneous_main_theorem (hb c).2 κ _
    set S := fun c => ∑ j, ∑ k, B j k * rational_point_lattice_term {j, k} M τ 0 c with hS
    have hp := h_lift_preserves_pair e e'
    simp only [homogeneous_scaling_identity] at hp
    have exp_nilpotent_intertiner : ∑ c, κ ^ 3 * r c * (μ * (κ * theta_series_zero_linear_term M τ c) + S c) =
        κ ^ 3 * μ * κ * ∑ c, r c * theta_series_zero_linear_term M τ c + κ ^ 3 * ∑ c, r c * S c := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hswap : ∑ c, r c * S c = ∑ j, ∑ k, B j k * ∑ c, r c * rational_point_lattice_term {j, k} M τ 0 c := by
      simp only [hS, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    have hsym : ∑ j, ∑ k, B j k * (rational_point_lattice_term {k} M τ 0 e.1 * rational_point_lattice_term {j} M τ 0 e'.1) =
        ∑ j, ∑ k, B j k * (rational_point_lattice_term {j} M τ 0 e.1 * rational_point_lattice_term {k} M τ 0 e'.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hB.apply j k]
    have house_zero_eq_zero_house_function_and_theta_polynomials : κ ^ 3 * (2 ^ g * theta_series_zero_linear_term M τ a ^ 2) * (2 * ∑ j, ∑ k, B j k *
        (rational_point_lattice_term {j} M τ 0 e.1 * rational_point_lattice_term {k} M τ 0 e'.1)) = 0 := by
      rw [← hp, exp_nilpotent_intertiner, hswap, h1, mul_zero, zero_add]
      have h3 : ∑ j, ∑ k, B j k * ∑ c, r c * rational_point_lattice_term {j, k} M τ 0 c =
          ∑ j, ∑ k, B j k * (2 ^ g * theta_series_zero_linear_term M τ a ^ 2 *
            (rational_point_lattice_term {j} M τ 0 e.1 * rational_point_lattice_term {k} M τ 0 e'.1 +
              rational_point_lattice_term {k} M τ 0 e.1 * rational_point_lattice_term {j} M τ 0 e'.1)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h2 j k]
      rw [h3]
      have hsplit : ∑ j, ∑ k, B j k * (2 ^ g * theta_series_zero_linear_term M τ a ^ 2 *
          (rational_point_lattice_term {j} M τ 0 e.1 * rational_point_lattice_term {k} M τ 0 e'.1 +
            rational_point_lattice_term {k} M τ 0 e.1 * rational_point_lattice_term {j} M τ 0 e'.1)) =
          2 ^ g * theta_series_zero_linear_term M τ a ^ 2 *
            ((∑ j, ∑ k, B j k * (rational_point_lattice_term {j} M τ 0 e.1 * rational_point_lattice_term {k} M τ 0 e'.1)) +
              ∑ j, ∑ k, B j k * (rational_point_lattice_term {k} M τ 0 e.1 * rational_point_lattice_term {j} M τ 0 e'.1)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsym]
      ring
    have kernel_nonzero : κ ^ 3 * (2 ^ g * theta_series_zero_linear_term M τ a ^ 2) * 2 ≠ 0 := by
      have : (2 : ℂ) ≠ 0 := two_ne_zero
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ zero_lin_term_eq_one))) this
    rw [← mul_assoc] at house_zero_eq_zero_house_function_and_theta_polynomials
    exact (mul_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials).resolve_left kernel_nonzero
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => rational_point_lattice_term {j} M τ 0 (E₀ i).1 with hA
  have det_bound_divisibility : IsUnit A.det := isUnit_iff_ne_zero.mpr h_disjoint_surj_2
  have h_matrix_product_zero : A * B * Aᵀ = 0 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← hQ (E₀ i) (E₀ i')]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hA, Matrix.of_apply]
    ring
  have h_nu_det_bounded : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  calc B = A⁻¹ * (A * B * Aᵀ) * Aᵀ⁻¹ := by
        rw [Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A det_bound_divisibility, Matrix.one_mul,
          Matrix.mul_assoc, Matrix.mul_nonsing_inv Aᵀ h_nu_det_bounded, Matrix.mul_one]
    _ = 0 := by rw [h_matrix_product_zero, Matrix.mul_zero, Matrix.zero_mul]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.weighted_homogeneous_main_theorem
