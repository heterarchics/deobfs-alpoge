import Proofs.adjoint_trace_form
import Proofs.orbit_map_structural_axioms

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Finset
variable {n : ℕ} {L : structure_alt_jac n}

theorem weight_mult_additive {R : Type} [CommRing R] {k u v : Fin n → R} {a b : R} (h : ad L R k *ᵥ u = a • u) (h' : ad L R k *ᵥ v = b • v) :
    ad L R k *ᵥ ad L R u *ᵥ v = (a + b) • ad L R u *ᵥ v := by
  rw [twisted_discriminant, h, h', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, add_smul]

section
variable {e f k : Fin n → ℝ} (h0 : ad L ℝ e *ᵥ f = k) (h2 : ad L ℝ k *ᵥ f = (2 : ℝ)⁻¹ • f) (c2 : ad L ℝ f ^ 3 = 0)
include h0 h2 c2
theorem algebraic_fixed_point {v : Fin n → ℝ} {ν : ℝ} (v0 : v ≠ 0) (a : ad L ℝ e *ᵥ v = 0) (b : ad L ℝ k *ᵥ v = ν • v) :
    ∃ z : ℤ, (0 : ℝ) ≤ z ∧ (z : ℝ) ≤ 2 ∧ -4 * ν = z := by
  have t1 := weight_mult_additive h2 b
  have t2 := weight_mult_additive h2 t1
  have s1 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ v = ν • v := by rw [twisted_discriminant, h0, a, b, mulVec_zero, add_zero]
  have s2 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = (2⁻¹ + ν + ν) • ad L ℝ f *ᵥ v := by
    rw [twisted_discriminant, h0, s1, t1, mulVec_smul, ← add_smul]
  have cancellation_mod_three : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v =
      (2⁻¹ + (2⁻¹ + ν) + (2⁻¹ + ν + ν)) • ad L ℝ f *ᵥ ad L ℝ f *ᵥ v := by
    rw [twisted_discriminant, h0, s2, t2, mulVec_smul, ← add_smul]
  have z : ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c2, zero_mulVec]
  have := congrArg (fun u => ad L ℝ e *ᵥ ad L ℝ e *ᵥ u) cancellation_mod_three
  simp only [z, mulVec_zero, mulVec_smul, s2, s1] at this
  rcases smul_eq_zero.1 this.symm with h | h
  · exact ⟨2, by norm_num, by norm_num, by push_cast; linarith⟩
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by norm_num, by push_cast; linarith⟩
  · exact ⟨0, by norm_num, by norm_num, by rw [(smul_eq_zero.1 h).resolve_right v0]; simp⟩
theorem eigenvalue_integer_bound_and_nonvanishing (h1 : ad L ℝ k *ᵥ e = -(2 : ℝ)⁻¹ • e) (c1 : ad L ℝ e ^ 3 = 0) {x : Fin n → ℝ} {m : ℝ} (x0 : x ≠ 0)
    (b : ad L ℝ k *ᵥ x = (-m / 4) • x) : m ≤ 2 ∧ (∃ z : ℤ, m = z) ∧ (m < 0 → ad L ℝ e *ᵥ x ≠ 0) := by
  by_cases a1 : ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, total_scale, h⟩ := algebraic_fixed_point h0 h2 c2 x0 a1 b
    exact ⟨by linarith, ⟨z, by linarith⟩, fun _ _ => by linarith⟩
  refine And.imp_right (fun h => ⟨h, fun _ => a1⟩) ?_
  by_cases a2 : ad L ℝ e *ᵥ ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, total_scale, h⟩ := algebraic_fixed_point h0 h2 c2 a1 a2 (weight_mult_additive h1 b)
    exact ⟨by linarith, z - 2, by push_cast; linarith⟩
  · obtain ⟨z, z0, total_scale, h⟩ := algebraic_fixed_point h0 h2 c2 a2 (by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c1, zero_mulVec])
      (weight_mult_additive h1 (weight_mult_additive h1 b))
    exact ⟨by linarith, z - 4, by push_cast; linarith⟩
end

theorem cross_terms_vanish_in_sum_product {ι : Type} [Fintype ι] {u w : ι → Fin n → ℝ} (h : ∀ i j, i ≠ j → ad L ℝ (u i) *ᵥ w j = 0) :
    ad L ℝ (∑ i, u i) *ᵥ ∑ j, w j = ∑ i, ad L ℝ (u i) *ᵥ w i := by
  rw [ad_finset_sum, sum_mulVec]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_sum]
  exact sum_eq_single i (fun j _ m => h i j m.symm) fun m => (m (mem_univ i)).elim
theorem ad_of_product_acts_trivially {u w z : Fin n → ℝ} (h : ad L ℝ u *ᵥ z = 0) (h' : ad L ℝ w *ᵥ z = 0) : ad L ℝ (ad L ℝ u *ᵥ w) *ᵥ z = 0 := by
  have := twisted_discriminant (L := L) u w z
  rwa [h, h', mulVec_zero, mulVec_zero, add_zero, eq_comm] at this

theorem rational_basis_decomposition_theorem : N.rational_basis_decomposition := by
  classical
  intro D ι _ e y hy o m x x0 hm
  have wronskian_growth_bound : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ hy).1
  have hθ : parabolic_automorphism_structure D.L (N.coefficient_true_branch D y) := left_mult_matrix_is_invertible wronskian_growth_bound
  have sq : ∀ v, N.coefficient_true_branch D y *ᵥ N.coefficient_true_branch D y *ᵥ v = v := fun v => by
    rw [mulVec_mulVec, show N.coefficient_true_branch D y * N.coefficient_true_branch D y = 1 from left_mult_involution wronskian_growth_bound, one_mulVec]
  obtain ⟨one_le_I_one, -, positive_definite_preserved_by, k_times_Co_le⟩ := o
  simp only [N.commutator_x] at one_le_I_one positive_definite_preserved_by hm
  generalize N.coefficient_true_branch D y = θ at *
  have d_dx2 : ∀ i j, ad D.L ℝ (θ *ᵥ e i) *ᵥ θ *ᵥ e j = 0 := fun i j => by rw [← hθ.commutator_x, (one_le_I_one i j).1, mulVec_zero]
  have algebraic_extension_formally_etale : ∀ i j, i ≠ j → ad D.L ℝ (θ *ᵥ e i) *ᵥ e j = 0 := fun i j h => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, (one_le_I_one j i).2 h.symm, neg_zero]
  have kf' : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ θ *ᵥ e i = -(2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [← mulVec_smul, ← positive_definite_preserved_by, hθ.commutator_x, hθ.commutator_x, sq]
  have star_pair_index : ∀ u w z : Fin D.n → ℝ, ad D.L ℝ (ad D.L ℝ u *ᵥ w) *ᵥ z = -(ad D.L ℝ (ad D.L ℝ w *ᵥ u) *ᵥ z) := fun u w z => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie u w, ad_negation_simultaneous_diagonalization_lie, neg_mulVec]
  have kf : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ θ *ᵥ e i = (2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [star_pair_index, kf', neg_smul, neg_neg]
  have ad_cubic_identity : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ e i = (2 : ℝ)⁻¹ • e i := fun i => by
    rw [star_pair_index, positive_definite_preserved_by, neg_smul, neg_neg]
  have scalar_coefficient_map : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ x = (-m i / 4) • x := fun i => by
    have := hm i
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec] at this
    linear_combination (norm := module) (-(4 : ℝ)⁻¹) • this
  refine ⟨?_, fun i => (eigenvalue_integer_bound_and_nonvanishing rfl (kf i) (by simpa only [sum_empty, sum_singleton, zero_add] using k_times_Co_le ∅ {i} (by simp))
    (positive_definite_preserved_by i) (by simpa only [sum_empty, sum_singleton, add_zero] using k_times_Co_le {i} ∅ (by simp)) x0 (scalar_coefficient_map i)).2⟩
  let u : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then e i else θ *ᵥ e i
  let w : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then θ *ᵥ e i else e i
  have z : ∀ i j, i ≠ j → (ad D.L ℝ (u i) *ᵥ u j = 0 ∧ ad D.L ℝ (w i) *ᵥ u j = 0) ∧
      ad D.L ℝ (u i) *ᵥ w j = 0 ∧ ad D.L ℝ (w i) *ᵥ w j = 0 := fun i j h => by
    simp only [u, w]
    split_ifs <;> simp only [(one_le_I_one i j).1, (one_le_I_one i j).2 h, d_dx2 i j, algebraic_extension_formally_etale i j h, and_self]
  have d := disjoint_filter_filter_not univ univ fun i => 0 ≤ m i
  refine (eigenvalue_integer_bound_and_nonvanishing (e := ∑ i, u i) (f := ∑ i, w i) (cross_terms_vanish_in_sum_product fun i j h => (z i j h).2.1) ?_ ?_ ?_ ?_ x0 ?_).1
  · rw [cross_terms_vanish_in_sum_product fun i j h => ad_of_product_acts_trivially (z i j h).2.1 (z i j h).2.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [kf i, ad_cubic_identity i]
  · rw [sum_ite, add_comm]; exact k_times_Co_le _ _ d.symm
  · rw [cross_terms_vanish_in_sum_product fun i j h => ad_of_product_acts_trivially (z i j h).1.1 (z i j h).1.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [positive_definite_preserved_by i, kf' i]
  · rw [sum_ite]; exact k_times_Co_le _ _ d
  · rw [ad_finset_sum, sum_mulVec, ← sum_neg_distrib, sum_div, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs with h
    · rw [abs_of_nonneg h, scalar_coefficient_map]
    · rw [abs_of_neg (not_le.1 h), star_pair_index, scalar_coefficient_map, ← neg_smul, neg_div 4 (-m i)]

end almost_complex_lattice_automorphic.L
