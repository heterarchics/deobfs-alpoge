import Proofs.gram_determinant_potential

noncomputable section

open Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation.gradient_system_rank

private lemma ker_eval_iff {k N : ℕ} (g : Fin k → complex_vector_main_multivariable_approximation N) (V : complex_vector_main_multivariable_approximation N) :
    V ∈ LinearMap.ker (Matrix.of g).mulVecLin ↔ ∀ a, g a ⬝ᵥ V = 0 := by
  simp [funext_iff, Matrix.mulVec]

private lemma rank_of_independent_mul_vec_lin {k N : ℕ} (g : Fin k → complex_vector_main_multivariable_approximation N) (hg : LinearIndependent ℂ g) :
    Module.finrank ℂ (LinearMap.range (Matrix.of g).mulVecLin) = k := by
  have h := LinearIndependent.rank_matrix (M := Matrix.of g) hg
  simpa [Matrix.rank] using h

theorem surjective_of_independent_mul_vec_lin {k N : ℕ} (g : Fin k → complex_vector_main_multivariable_approximation N) (hg : LinearIndependent ℂ g) :
    Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [rank_of_independent_mul_vec_lin g hg, Module.finrank_fin_fun]

theorem nullity_of_independent_mul_vec_lin {k N : ℕ} (g : Fin k → complex_vector_main_multivariable_approximation N) (hg : LinearIndependent ℂ g) :
    Module.finrank ℂ (LinearMap.ker (Matrix.of g).mulVecLin) = N - k := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.of g).mulVecLin
  rw [rank_of_independent_mul_vec_lin g hg, Module.finrank_fin_fun] at h
  omega

theorem independent_rows_have_nonsingular_submatrix {k N : ℕ} (g : Fin k → complex_vector_main_multivariable_approximation N) (hg : LinearIndependent ℂ g) :
    ∃ β : Fin k → Fin N, (Matrix.of fun a b => g a (β b)).det ≠ 0 := by
  let c : Fin N → Fin k → ℂ := fun l a => g a l
  have h_deformation : Submodule.span ℂ (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨v, rfl⟩ := surjective_of_independent_mul_vec_lin g hg w
    have : (Matrix.of g).mulVecLin v = ∑ l, v l • c l := by
      ext a
      simp [Matrix.mulVec, dotProduct, c, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  obtain ⟨κ, a, -, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' ℂ c
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, homogeneous_submodule_as_span, h_deformation, finrank_top, Module.finrank_fin_fun]
  let e : κ ≃ Fin k := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent ℂ (Matrix.of fun a' b => g a' ((a ∘ e.symm) b)).col := by
    have := hli.comp e.symm e.symm.injective
    convert this using 1
    funext b a'
    rfl
  rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hcols
  exact hcols

theorem independent_of_nonsingular_submatrix {k N : ℕ} (g : Fin k → complex_vector_main_multivariable_approximation N) (β : Fin k → Fin N)
    (h : (Matrix.of fun a b => g a (β b)).det ≠ 0) : LinearIndependent ℂ g := by
  have hrows : LinearIndependent ℂ (Matrix.of fun a b => g a (β b)).row := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact h
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ β)
  convert hrows using 1
  funext a b
  rfl

variable {N n : ℕ} (C : Cone N n)

theorem local_independent_eqns_at_point {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) : ∃ μ : Fin C.cone_dim → Fin C.count,
    LinearIndependent ℂ (fun a => braid_vector (C.eqn (μ a)) y) ∧
    ∀ᶠ z in 𝓝 y, (∀ a, MvPolynomial.eval z (C.eqn (μ a)) = 0) → z ∈ C.matrix_factorization_consequence := by
  obtain ⟨μ, hμ, h, hh, h_ideal_vanishes⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hμ, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 y, MvPolynomial.eval z h ≠ 0 :=
    ((MvPolynomial.continuous_eval h).continuousAt).eventually_ne hh
  have h2 : ∀ᶠ z in 𝓝 y, z ≠ 0 := continuousAt_id.eventually_ne hy.1
  filter_upwards [h1, h2] with z hz norm_nonneg_z house_zero_eq_zero_house_function_and_theta_polynomials
  refine ⟨norm_nonneg_z, fun j => ?_⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (h_ideal_vanishes j)
  have := congrArg (MvPolynomial.eval z) hc
  simp only [map_mul, map_sum, house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero, Finset.sum_const_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hz

private lemma eqns_spanned_by_independent_subset {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) : ∃ μ : Fin C.cone_dim → Fin C.count,
    LinearIndependent ℂ (fun a => braid_vector (C.eqn (μ a)) y) ∧ ∀ j, ∃ c : Fin C.cone_dim → ℂ,
      braid_vector (C.eqn j) y = ∑ a, c a • braid_vector (C.eqn (μ a)) y := by
  obtain ⟨μ, hμ, h, hh, h_ideal_vanishes⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hμ, fun j => ?_⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (h_ideal_vanishes j)
  refine ⟨fun a => (MvPolynomial.eval y h)⁻¹ * MvPolynomial.eval y (c a), ?_⟩
  ext i
  have := congrArg (fun p => MvPolynomial.eval y (MvPolynomial.pderiv i p)) hc
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hy.2, zero_mul,
    add_zero] at this
  simp only [braid_vector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, this, inv_mul_cancel_left₀ hh]

private lemma kernel_eq_independent_subset {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) : ∃ μ : Fin C.cone_dim → Fin C.count,
    LinearIndependent ℂ (fun a => braid_vector (C.eqn (μ a)) y) ∧
    LinearMap.ker (Matrix.of fun j => braid_vector (C.eqn j) y).mulVecLin =
      LinearMap.ker (Matrix.of fun a => braid_vector (C.eqn (μ a)) y).mulVecLin := by
  obtain ⟨μ, hμ, hc⟩ := eqns_spanned_by_independent_subset C hy
  refine ⟨μ, hμ, le_antisymm ?_ ?_⟩
  · intro V hV
    rw [ker_eval_iff] at hV ⊢
    exact fun a => hV (μ a)
  · intro V hV
    rw [ker_eval_iff] at hV ⊢
    intro j
    obtain ⟨c, hcj⟩ := hc j
    simp [hcj, sum_dotProduct, smul_dotProduct, hV]

theorem solution_submodule_dimension {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) :
    Module.finrank ℂ (LinearMap.ker (Matrix.of fun j => braid_vector (C.eqn j) y).mulVecLin) = n + 1 := by
  obtain ⟨μ, hμ, heq⟩ := kernel_eq_independent_subset C hy
  rw [heq, nullity_of_independent_mul_vec_lin _ hμ]
  have := C.dim
  omega

theorem tangent_space_via_independent_eqns {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (μ : Fin C.cone_dim → Fin C.count)
    (hμ : LinearIndependent ℂ fun a => braid_vector (C.eqn (μ a)) y) (V : complex_vector_main_multivariable_approximation N) :
    C.busemann_retraction_structure y V ↔ ∀ a, braid_vector (C.eqn (μ a)) y ⬝ᵥ V = 0 := by
  have hle : LinearMap.ker (Matrix.of fun j => braid_vector (C.eqn j) y).mulVecLin ≤
      LinearMap.ker (Matrix.of fun a => braid_vector (C.eqn (μ a)) y).mulVecLin := by
    intro W hW
    rw [ker_eval_iff] at hW ⊢
    exact fun a => hW (μ a)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [solution_submodule_dimension C hy, nullity_of_independent_mul_vec_lin _ hμ]
    have := C.dim
    omega)
  constructor
  · intro hV a
    exact hV (μ a)
  · intro hV
    have hmem : V ∈ LinearMap.ker (Matrix.of fun a => braid_vector (C.eqn (μ a)) y).mulVecLin := (ker_eval_iff _ V).2 hV
    rw [← heq, ker_eval_iff] at hmem
    exact hmem

end bounded_height_framework_2.main_multivariable_approximation.gradient_system_rank
