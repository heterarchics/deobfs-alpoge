module
public import Proofs.theta_series_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Function

variable {g : ℕ}

private def scaled_rational_to_integer (D : ℕ) (galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) :
    (Fin g × Fin g) ⊕ Fin g → ℤ :=
  Sum.elim (fun p => ((D : ℚ) * galois_representation_structure_sigma_decomposition_and_lattice.1 p.1 p.2).num) fun j => ((D : ℚ) * galois_representation_structure_sigma_decomposition_and_lattice.2 j).num

private def hermitian_matrix_from_real (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun j k =>
    (((D : ℝ) * (t (Sum.inl (j, k)) + t (Sum.inl (k, j))) : ℝ) : ℂ) + if j = k then Complex.I else 0

private def scaled_vector_from_real (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) : Fin g → ℂ :=
  fun j => (((D : ℝ) * t (Sum.inr j) : ℝ) : ℂ)

private lemma constructed_matrix_is_hermitian (D : ℕ) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    symmetric_positive_definite_imag (hermitian_matrix_from_real D t) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases h : j = k
    · subst h; rfl
    · simp [hermitian_matrix_from_real, h, Ne.symm h, add_comm]
  · have hasFDeriv_im_of_hasDerivAt : (hermitian_matrix_from_real D t).map Complex.im = 1 := by
      ext j k
      by_cases h : j = k <;> simp [hermitian_matrix_from_real, Matrix.one_apply, h]
    rw [hasFDeriv_im_of_hasDerivAt]
    exact Matrix.PosDef.one

private lemma gaussian_sum_formula {D : ℕ} {galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)}
    (hA : galois_representation_structure_sigma_decomposition_and_lattice.1.IsSymm) (hAD : ∀ j k, ((D : ℚ) * galois_representation_structure_sigma_decomposition_and_lattice.1 j k).den = 1)
    (h_denominator_one : ∀ j, ((D : ℚ) * galois_representation_structure_sigma_decomposition_and_lattice.2 j).den = 1) (t : (Fin g × Fin g) ⊕ Fin g → ℝ) :
    archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 (hermitian_matrix_from_real D t) (scaled_vector_from_real D t) =
      Complex.exp (-(Real.pi * ∑ j, (galois_representation_structure_sigma_decomposition_and_lattice.1 j j : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i, (scaled_rational_to_integer D galois_representation_structure_sigma_decomposition_and_lattice i : ℝ) * t i : ℝ) : ℂ)) := by
  have hA' : ∀ j k, (((D : ℚ) * galois_representation_structure_sigma_decomposition_and_lattice.1 j k).num : ℂ) = (D : ℂ) * (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) := fun j k => by
    have h := congrArg (fun q : ℚ => (q : ℂ)) (Rat.coe_int_num_of_den_eq_one (hAD j k))
    push_cast at h
    exact h
  have hv' : ∀ j, (((D : ℚ) * galois_representation_structure_sigma_decomposition_and_lattice.2 j).num : ℂ) = (D : ℂ) * (galois_representation_structure_sigma_decomposition_and_lattice.2 j : ℂ) := fun j => by
    have h := congrArg (fun q : ℚ => (q : ℂ)) (Rat.coe_int_num_of_den_eq_one (h_denominator_one j))
    push_cast at h
    exact h
  have hsymm : ∑ j, ∑ k, (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) * (t (Sum.inl (k, j)) : ℂ) =
      ∑ j, ∑ k, (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hA.apply]
  have hτ : ∑ j, ∑ k, (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) * hermitian_matrix_from_real D t j k =
      2 * (D : ℂ) * ∑ j, ∑ k, (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) +
        Complex.I * ∑ j, (galois_representation_structure_sigma_decomposition_and_lattice.1 j j : ℂ) := by
    simp only [hermitian_matrix_from_real, Matrix.of_apply, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    have e1 : ∑ j, ∑ k, (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) * ((D : ℂ) * (t (Sum.inl (j, k)) : ℂ)) =
        (D : ℂ) * ∑ j, ∑ k, (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ j, ∑ k, (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) * ((D : ℂ) * (t (Sum.inl (k, j)) : ℂ)) =
        (D : ℂ) * ∑ j, ∑ k, (galois_representation_structure_sigma_decomposition_and_lattice.1 j k : ℂ) * (t (Sum.inl (j, k)) : ℂ) := by
      rw [← hsymm]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have eval_rename_sum_inr_eq_aeval_map : ∑ j, (galois_representation_structure_sigma_decomposition_and_lattice.1 j j : ℂ) * Complex.I = Complex.I * ∑ j, (galois_representation_structure_sigma_decomposition_and_lattice.1 j j : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    ring
  rw [archimedean_factor, ← Complex.exp_add, hτ]
  congr 1
  push_cast
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, scaled_rational_to_integer, Sum.elim_inl,
    Sum.elim_inr, hA', hv', scaled_vector_from_real]
  push_cast
  have f1 : ∑ x, ∑ y, (D : ℂ) * (galois_representation_structure_sigma_decomposition_and_lattice.1 x y : ℂ) * (t (Sum.inl (x, y)) : ℂ) =
      (D : ℂ) * ∑ x, ∑ y, (galois_representation_structure_sigma_decomposition_and_lattice.1 x y : ℂ) * (t (Sum.inl (x, y)) : ℂ) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have f2 : ∑ x, (galois_representation_structure_sigma_decomposition_and_lattice.2 x : ℂ) * ((D : ℂ) * (t (Sum.inr x) : ℂ)) =
      ∑ x, (D : ℂ) * (galois_representation_structure_sigma_decomposition_and_lattice.2 x : ℂ) * (t (Sum.inr x) : ℂ) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [f1, f2]
  linear_combination ((Real.pi : ℂ) * ∑ j, (galois_representation_structure_sigma_decomposition_and_lattice.1 j j : ℂ)) * Complex.I_mul_I

theorem main_result_15 : conditional_uniqueness := by
  intro h_g_d_c g D c hD hsupp hsum
  classical
  let S := Function.support c
  let F : S → ((Fin g × Fin g) ⊕ Fin g → ℤ) := fun x => scaled_rational_to_integer D x.1
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hF : Injective F := by
    rintro ⟨⟨A, v⟩, hx⟩ ⟨⟨A', v'⟩, hy⟩ h
    obtain ⟨-, hA, boolean_component_weight⟩ := hsupp _ hx
    obtain ⟨-, hA', hv'⟩ := hsupp _ hy
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · ext j k
      have h1 := congrArg (fun n : ℤ => (n : ℚ)) (congrFun h (Sum.inl (j, k)))
      simp only [F, scaled_rational_to_integer, Sum.elim_inl] at h1
      rw [Rat.coe_int_num_of_den_eq_one (hA j k), Rat.coe_int_num_of_den_eq_one (hA' j k)] at h1
      exact mul_left_cancel₀ hD' h1
    · funext j
      have h1 := congrArg (fun n : ℤ => (n : ℚ)) (congrFun h (Sum.inr j))
      simp only [F, scaled_rational_to_integer, Sum.elim_inr] at h1
      rw [Rat.coe_int_num_of_den_eq_one (boolean_component_weight j), Rat.coe_int_num_of_den_eq_one (hv' j)] at h1
      exact mul_left_cancel₀ hD' h1
  let w : S → ℂ := fun x => c x * Complex.exp (-(Real.pi * ∑ j, (x.1.1 j j : ℂ)))
  let c' : ((Fin g × Fin g) ⊕ Fin g → ℤ) → ℂ := extend F w 0
  have key : ∀ t : (Fin g × Fin g) ⊕ Fin g → ℝ,
      (fun n => c' n * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) =
      extend F (fun x : S => c x * archimedean_factor x.1.1 x.1.2 (hermitian_matrix_from_real D t)
        (scaled_vector_from_real D t)) 0 := by
    intro t
    funext n
    by_cases hn : ∃ x, F x = n
    · obtain ⟨x, rfl⟩ := hn
      obtain ⟨hs, hA, boolean_component_weight⟩ := hsupp _ x.2
      simp only [c', hF.extend_apply, w]
      rw [gaussian_sum_formula hs hA boolean_component_weight]
      ring
    · simp [c', extend_apply' _ _ _ hn]
  have hsum' : ∀ t : (Fin g × Fin g) ⊕ Fin g → ℝ,
      HasSum (fun n => c' n * Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    rw [key t, hasSum_extend_zero hF]
    refine (hasSum_subtype_iff_of_support_subset (s := S) fun x hx => ?_).2
      (hsum _ _ (constructed_matrix_is_hermitian D t)).2
    exact left_ne_zero_of_mul hx
  have hnorm : Summable fun n => ‖c' n‖ := by
    have h0 := (hsum _ (scaled_vector_from_real D 0) (constructed_matrix_is_hermitian D 0)).1
    have hc0 : c' = extend F (fun x : S => c x * archimedean_factor x.1.1 x.1.2
        (hermitian_matrix_from_real D 0) (scaled_vector_from_real D 0)) 0 := by
      rw [← key 0]
      funext n
      simp
    have hn : (fun n => ‖c' n‖) = extend F (fun x : S => ‖c x * archimedean_factor x.1.1 x.1.2
        (hermitian_matrix_from_real D 0) (scaled_vector_from_real D 0)‖) 0 := by
      funext n
      rw [hc0, apply_extend norm]
      congr 1
      funext m
      simp
    rw [hn, summable_extend_zero hF]
    exact h0.subtype S
  have hc' := h_g_d_c _ c' hnorm hsum'
  funext galois_representation_structure_sigma_decomposition_and_lattice
  by_contra h
  have h1 := congrFun hc' (F ⟨galois_representation_structure_sigma_decomposition_and_lattice, h⟩)
  simp only [c', hF.extend_apply, w, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero,
    or_false] at h1
  exact h h1

end bounded_height_framework.gaussian_theta_transformations
