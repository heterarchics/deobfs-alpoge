import Proofs.transition_matrix_construction

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Complex
open almost_complex_lattice_automorphic.group_action_analytic_solution (twisted_discriminant)
variable {D : data_bundle_almost_complex_lattice_automorphic} {N m e e' : ℕ} {s : good_tuple_structure_polynomial_representation_and_determinant_solvers N} {ι κ : Type}

theorem matrix_entrywise_bounded_analytic.map_submodule_by_linear [Fintype κ] {A : (Fin N → ℂ) → Matrix ι κ ℂ} {x : (Fin N → ℂ) → κ → ℂ} (a : matrix_entrywise_bounded_analytic s m e A) (b : ∀ i, compatible_subring_structure s m e' (x · i))
    (l : m ≤ 3) (c : Fintype.card κ ≤ s.b) (i : ι) : compatible_subring_structure s m (e + e' + 2) fun v => (A v *ᵥ x v) i :=
  .height_sum_le_bounded_arithmetic_instances_3 _ l (c.trans (compatible_subring_structure.slice_u _)) fun k => (a i k).mul (b k)
theorem matrix_entrywise_bounded_analytic.c_i_nonzero {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b) : matrix_entrywise_bounded_analytic s m 0 fun _ => M :=
  .const l fun i j => by rw [pow_zero, pow_one]; exact h i j
section
variable (hn : Fintype.card (Fin D.n) ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (l : m ≤ 3) {x : (Fin N → ℂ) → vec_2 D.n ℂ}
include hn hc l
theorem ad_D_L_continuous (a : ∀ i, compatible_subring_structure s m e (x · i)) : matrix_entrywise_bounded_analytic s m (e + 2) fun v => ad D.L ℂ (x v) := fun j k =>
  (compatible_subring_structure.height_sum_le_bounded_arithmetic_instances_3 Finset.univ l (hn.trans (compatible_subring_structure.slice_u _)) fun i => (a i).mul (matrix_entrywise_bounded_analytic.c_i_nonzero (M := (D.L.c i).map Int.cast) l (hc i) j k)).congr
    fun v _ => Matrix.sum_apply _ _ _ _
theorem e2_continuity (a : ∀ i, compatible_subring_structure s m e (x · i)) : matrix_entrywise_bounded_analytic s m (3 * e + 14) (fun v => D.e2 (x v)) ∧ matrix_entrywise_bounded_analytic s m (3 * e + 14) fun v => D.e2 (-x v) := by
  have h : ∀ x : (Fin N → ℂ) → vec_2 D.n ℂ, (∀ i, compatible_subring_structure s m (e + 1) (x · i)) → matrix_entrywise_bounded_analytic s m (3 * e + 14) fun v => D.e2 (x v) := fun x a =>
    ((((matrix_entrywise_bounded_analytic.one_2 l).add (ad_D_L_continuous hn hc l a)).add (((ad_D_L_continuous hn hc l a).mul (ad_D_L_continuous hn hc l a) l hn).submatrix_2 (c := 2⁻¹) (by norm_num))).mono le_rfl
      (by omega)).congr fun v _ => by rw [data_bundle_almost_complex_lattice_automorphic.e2, sq]
  exact ⟨h _ fun i => (a i).mono le_rfl e.le_succ, h _ fun i => ((a i).submatrix_2 (c := -1) (by norm_num)).congr fun v _ => (neg_one_mul _).symm⟩
theorem constant_function_trivial_ad_span_at_levels_3_and_sb6 : matrix_entrywise_bounded_analytic s m 3 (fun _ => transpose_relation D.L ℂ) ∧ matrix_entrywise_bounded_analytic s m (s.b + 6) fun _ => (transpose_relation D.L ℂ)⁻¹ := by
  have a : matrix_entrywise_bounded_analytic s m 3 fun _ => transpose_relation D.L ℂ := fun i j => (compatible_subring_structure.height_sum_le_bounded_arithmetic_instances_3 Finset.univ l (hn.trans (compatible_subring_structure.slice_u _)) fun r =>
    (matrix_entrywise_bounded_analytic.c_i_nonzero (M := (D.L.c i).map Int.cast) l (hc i)).mul (matrix_entrywise_bounded_analytic.c_i_nonzero (M := (D.L.c j).map Int.cast) l (hc j)) l hn r r).congr
      fun v _ => by simp [transpose_relation, trace, Matrix.mul_apply]
  refine ⟨a, (((a.val_adjugate l hn).submatrix_2 (c := (transpose_relation D.L ℂ).det⁻¹) ?_).mono le_rfl (by omega)).congr fun _ _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']⟩
  have d : (transpose_relation D.L ℂ).det = ((transpose_relation D.L ℤ).det : ℂ) := (Int.cast_det _).symm
  have n := M_nonsingular (R := ℂ) D.mem
  rw [d] at n ⊢
  rw [norm_inv, norm_intCast]
  exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n))).trans one_le_two
theorem pairwise_R_Rprime_smoothness {σ τ : (Fin N → ℂ) → decision_tree_structure D (Fin N)} (a : matrix_entrywise_bounded_analytic s m e σ) (b : matrix_entrywise_bounded_analytic s m e τ) :
    matrix_entrywise_bounded_analytic s m (2 * e + 4) (fun v => R (σ v) (τ v)) ∧ matrix_entrywise_bounded_analytic s m (2 * e + 4) fun v => R' (σ v) (τ v) := by
  have u : matrix_entrywise_bounded_analytic s m (2 * e + 4) fun v => filter_mul_step (σ v) (τ v) := fun i p =>
    ((ad_D_L_continuous hn hc l (x := fun v => (τ v)ᵀ p.1) fun i => b i p.1).map_submodule_by_linear (x := fun v => (σ v)ᵀ p.2) (fun i => a i p.2) l hn i).mono le_rfl
      (by omega)
  exact ⟨((a.growth_from_cols b).mono le_rfl (by omega)).growth_from_cols u, (((b.submatrix_2 (by norm_num)).growth_from_cols (a.submatrix_2 (by norm_num))).mono le_rfl (by omega)).growth_from_cols
    fun i p => u i p.swap⟩
end

theorem main_smoothness_estimates (K : galois_descent_framework.matrix_inverse_data D) {s : good_tuple_structure_polynomial_representation_and_determinant_solvers K.N} {t : Fin K.N → (Fin K.N → ℂ) → ℂ} {ε Ψ : sq_matrix D.n ℂ} (iterated_growth : 16 ≤ s.b) (n : D.n ≤ s.b)
    (n' : K.N ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (hA : ∀ i p, ‖K.A p i‖ ≤ s.b ∧ ‖K.B i p‖ ≤ s.b)
    (he : ∀ i j, ‖ε i j‖ ≤ s.b ∧ ‖Ψ i j‖ ≤ s.b) (co : ∀ p, compatible_subring_structure s 3 0 (· p)) (ht : ∀ b, compatible_subring_structure s 3 2 (t b))
    (hd : compatible_subring_structure s 3 (4 * s.b) fun v => (twisted_discriminant t v).det⁻¹) : matrix_entrywise_bounded_analytic s 2 3 (twisted_discriminant t) ∧ matrix_entrywise_bounded_analytic s 0 (300 * s.b) (dominates_via K t ε) ∧ matrix_entrywise_bounded_analytic s 0 (300 * s.b) (extended_transition_def K t ε Ψ) ∧
      (∀ r, matrix_entrywise_bounded_analytic s 0 (300 * s.b) fun v => saturation_set K t ε Ψ v r) ∧ matrix_entrywise_bounded_analytic s 0 (300 * s.b) fun v => (dominates_via K t ε v)ᵀ * transpose_relation D.L ℂ * dominates_via K t ε v := by
  have hn : Fintype.card (Fin D.n) ≤ s.b := (Fintype.card_fin _).trans_le n
  have hN : Fintype.card (Fin K.N) ≤ s.b := (Fintype.card_fin _).trans_le n'
  have l : 1 ≤ 3 := by omega
  have p_adic_prime_nonzero : 0 ≤ 3 := by omega
  obtain ⟨k, k'⟩ := constant_function_trivial_ad_span_at_levels_3_and_sb6 hn hc l
  have p : matrix_entrywise_bounded_analytic s 1 (2 * s.b) fun _ => term_soudpy K := (k'.mul (matrix_entrywise_bounded_analytic.c_i_nonzero (M := K.Aᵀ) l fun i j => (hA i j).1) l hn).mono le_rfl (by omega)
  have B := matrix_entrywise_bounded_analytic.c_i_nonzero (M := K.B) l fun i j => (hA i j).2
  have E := matrix_entrywise_bounded_analytic.c_i_nonzero (M := ε) l fun i j => (he i j).1
  have j : matrix_entrywise_bounded_analytic s 2 3 (twisted_discriminant t) := fun b q => (ht b).shift_deriv q
  have delta_x_expansion_sum := j.mono one_le_two le_rfl
  have j' : matrix_entrywise_bounded_analytic s 1 (6 * s.b) fun v => (twisted_discriminant t v)⁻¹ := fun a b => (((hd.mono l le_rfl).mul (delta_x_expansion_sum.val_adjugate l hN a b)).mono le_rfl
    (by omega)).congr fun v _ => by simp only [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have c : ∀ q, compatible_subring_structure s 1 (7 * s.b) fun v => ((2 : ℂ) • matrix_map_subtype K t v) q := fun q => (((compatible_subring_structure.height_sum_le_bounded_arithmetic_instances_3 Finset.univ l (hN.trans (compatible_subring_structure.slice_u _))
    fun i => j.shift_deriv j' l n' i i q).submatrix_2 (c := 2) (by norm_num)).mono le_rfl (by omega)).congr
      fun v _ => by rw [Pi.smul_apply, smul_eq_mul, matrix_map_subtype, Finset.sum_apply]
  obtain ⟨h1, h2⟩ := e2_continuity hn hc l (x := etale_and_subring K t) (p.map_submodule_by_linear c l hN)
  obtain ⟨h3, h4⟩ := e2_continuity hn hc l (x := fun v => K.B *ᵥ v) (B.map_submodule_by_linear (fun q => (co q).mono l le_rfl) l hN)
  have g : matrix_entrywise_bounded_analytic s 1 (37 * s.b) (e2_product_positive K t) := (h3.mul h1 l hn).mono le_rfl (by omega)
  have g' : matrix_entrywise_bounded_analytic s 1 (37 * s.b) (e2_product_negative K t) := (h2.mul h4 l hn).mono le_rfl (by omega)
  obtain ⟨r, r'⟩ := pairwise_R_Rprime_smoothness hn hc l (e := 44 * s.b) ((g.mul (p.mul delta_x_expansion_sum.transpose_2 l hN) l hn).mono le_rfl (by omega))
    ((g.mul (B.mul j' l hN) l hn).mono le_rfl (by omega))
  have G : matrix_entrywise_bounded_analytic s 1 (2 * (44 * s.b) + 4) (dominates_via K t ε) := r.growth_from_cols (E.mono le_rfl (by omega))
  have G' : matrix_entrywise_bounded_analytic s 0 (164 * s.b) (extended_transition_def K t ε Ψ) := fun i => i.rec (((r'.transpose_2.mul k l hn).mul ((g.mul (matrix_entrywise_bounded_analytic.c_i_nonzero (M := Ψ) l
    fun i j => (he i j).2) l hn).mul g' l hn) l hn).mono zero_le_one (by omega)) (E.mono zero_le_one (by omega))
  exact ⟨j, G.mono zero_le_one (by omega), G'.mono le_rfl (by omega), fun q => (G'.mul (G.shift_deriv (j'.mono zero_le_one le_rfl) p_adic_prime_nonzero n' q)
    p_adic_prime_nonzero hn).mono le_rfl (by omega), ((G.transpose_2.mul k l hn).mul G l hn).mono zero_le_one (by omega)⟩

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
