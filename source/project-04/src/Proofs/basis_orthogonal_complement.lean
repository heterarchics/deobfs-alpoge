import Proofs.dual_basis_determinant

noncomputable section

open Matrix bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.dual_basis_determinant

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.basis_existence_and_orthogonal_complement

private lemma exists_basis_of_finrank_eq {c P : ℕ} (W : Submodule ℂ (complex_vector_main_multivariable_approximation P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → complex_vector_main_multivariable_approximation P, LinearIndependent ℂ s ∧ (∀ i, s i ∈ W) ∧
      Submodule.span ℂ (Set.range s) = W := by
  let b := Module.finBasisOfFinrankEq ℂ W hW
  refine ⟨fun i => (b i : complex_vector_main_multivariable_approximation P), b.linearIndependent.map' W.subtype (Submodule.ker_subtype W),
    fun i => (b i).2, ?_⟩
  have h : Set.range (fun i => (b i : complex_vector_main_multivariable_approximation P)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem exists_spanning_set_of_finrank_eq {c P : ℕ} (W : Submodule ℂ (complex_vector_main_multivariable_approximation P)) (hW : Module.finrank ℂ W = c + 1) :
    ∃ s : Fin (c + 1) → complex_vector_main_multivariable_approximation P, Submodule.span ℂ (Set.range s) = W := by
  obtain ⟨s, -, -, hs⟩ := exists_basis_of_finrank_eq W hW
  exact ⟨s, hs⟩

theorem exists_nonsingular_submatrix_basis_existence_and_orthogonal_complement {c R P : ℕ} (V : Fin R → complex_vector_main_multivariable_approximation P)
    (hV : Module.finrank ℂ (Submodule.span ℂ (Set.range V)) = c + 1) :
    ∃ p : (Fin (c + 1) → Fin R) × (Fin (c + 1) → Fin P), (Matrix.of fun a b => V (p.1 a) (p.2 b)).det ≠ 0 := by
  obtain ⟨s, hli, h_log_sum_bound, -⟩ := exists_basis_of_finrank_eq _ hV
  choose lam is_homogeneous_4 using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_log_sum_bound a)
  obtain ⟨β, hβ⟩ := exists_nonzero_vandermonde_det s hli
  by_contra cubic_diophantine_bound_for_helper_fn
  simp only [not_exists, not_not] at cubic_diophantine_bound_for_helper_fn
  apply hβ
  have hM : (Matrix.of fun a b => s a (β b)) = Matrix.of lam * Matrix.of (fun i b => V i (β b)) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← is_homogeneous_4 a]
    simp [Finset.sum_apply]
  rw [hM, ← Matrix.det_transpose, Matrix.transpose_mul, cauchy_binet_formula_dual_basis_determinant]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h : (Matrix.of fun a b => (Matrix.of (fun i b => V i (β b)))ᵀ a (p b)) =
      (Matrix.of fun a b => V (p a) (β b))ᵀ := by
    ext a b; simp
  rw [h, Matrix.det_transpose, show (Matrix.of fun a b => V (p a) (β b)).det = 0 from cubic_diophantine_bound_for_helper_fn (p, β), mul_zero]

theorem exists_indep_orthogonal_complement {c P : ℕ} (W : Submodule ℂ (complex_vector_main_multivariable_approximation P)) (hW : Module.finrank ℂ W = c + 1)
    (a e : complex_vector_main_multivariable_approximation P) (he : e ∈ W) (hae : a ⬝ᵥ e = 1) :
    ∃ f : Fin c → complex_vector_main_multivariable_approximation P, LinearIndependent ℂ f ∧ ∀ j, f j ∈ W ∧ a ⬝ᵥ f j = 0 := by
  let φ : W →ₗ[ℂ] ℂ :=
    { toFun := fun w => a ⬝ᵥ (w : complex_vector_main_multivariable_approximation P)
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun r x => by simp [dotProduct_smul] }
  have hrange : LinearMap.range φ = ⊤ := by
    refine eq_top_iff.2 fun t _ => ⟨t • ⟨e, he⟩, ?_⟩
    simp [φ, dotProduct_smul, hae]
  have hk : Module.finrank ℂ (LinearMap.ker φ) = c := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, hW] at h
    omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker φ) hk
  refine ⟨fun j => ((b j : W) : complex_vector_main_multivariable_approximation P), ?_, fun j => ⟨(b j : W).2, ?_⟩⟩
  · exact (b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)).map' W.subtype
      (Submodule.ker_subtype W)
  · have h := (b j).2
    rw [LinearMap.mem_ker] at h
    exact h

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.basis_existence_and_orthogonal_complement
