import Mathlib
import Proofs.uniformization_admissibility
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses

namespace symplectic_negation_and_lattice_identities
variable {g : ℕ}

lemma neg_matrix_inv {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [det_neg]; intro hu; apply h
      rw [isUnit_iff_ne_zero] at hu ⊢; exact right_ne_zero_of_mul hu
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

def symplectic_neg (γ : multiplicative_submultiplicative g) : multiplicative_submultiplicative g :=
  ⟨-γ.1, by
    have h := γ.2
    rw [SymplecticGroup.mem_iff] at h ⊢
    simp only [transpose_neg, neg_mul, mul_neg, neg_neg]; exact h⟩

lemma neg_int_matrix_map_cast (A : matrix_over g ℤ) : (-A).map (Int.cast : ℤ → ℂ) = -(A.map (Int.cast : ℤ → ℂ)) := by
  ext i j; simp

lemma den_neg_antisymmetric (A : matrix_over g ℤ) (τ : triplet_structure g) : den (-A) τ = -den A τ := by
  unfold den; rw [neg_int_matrix_map_cast]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, neg_add]

lemma action_neg_invariant (A : matrix_over g ℤ) (τ : triplet_structure g) : multiplicative_action_instance (-A) τ = multiplicative_action_instance A τ := by
  unfold multiplicative_action_instance; rw [den_neg_antisymmetric, neg_matrix_inv, neg_int_matrix_map_cast]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, ← neg_add, neg_mul_neg]

lemma rel_dvd_of_dvd {N d : ℕ} {A B : matrix_over g ℤ} (h : approx_mod_integer N A B) (hd : d ∣ N) : approx_mod_integer d A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)

lemma shift (M : ℕ) (hM : 0 < M) (A : matrix_over g ℤ) (hA : approx_mod_integer (2 * M ^ 2) A 1) (c : separating_model_data g M) :
    ∃ k : topologically_generates g → ℤ, A.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (((c i : ℕ) : ℤ) : ℂ) / M) =
      fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
  choose q hq using hA
  have omega1_relation : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA' : ∀ i j, (A i j : ℂ) = (((1 : matrix_over g ℤ) i j : ℤ) : ℂ) + 2 * (M : ℂ) ^ 2 * (q i j : ℂ) := by
    intro i j
    have h := hq i j
    rw [Matrix.sub_apply] at h
    have h' : A i j = (1 : matrix_over g ℤ) i j + 2 * (M : ℤ) ^ 2 * q i j := by push_cast at h; linarith
    rw [h']; push_cast; ring
  refine ⟨fun i => ∑ j, q i j * ((c j : ℕ) : ℤ), ?_⟩
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hA', add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, (((1 : matrix_over g ℤ) i j : ℤ) : ℂ) * ((((c j : ℕ) : ℤ) : ℂ) / M) = (((c i : ℕ) : ℤ) : ℂ) / M := by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end symplectic_negation_and_lattice_identities

open symplectic_negation_and_lattice_identities in
theorem theta_transformation_proportionality (analyticity_derivative : theta_analyticity_and_derivative) (commutator_relation : commutator_relation_e_d) (commutator_relation_2 : commutator_relation_h_d) {g M : ℕ} (hM : 0 < M) (two_dvd_m : 2 ∣ M)
    (γ : multiplicative_submultiplicative g) (hγ : approx_mod_integer (2 * M ^ 2) γ.1 1) (v : upper_triangle_function g) (boolean_component_weight : v ∈ transcendence_flatness_framework g) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : separating_model_data g M,
      base_scale_factor (sym v) (fun i => ((c i : ℕ) : ℂ) / M) = κ * base_scale_factor (sym (extend_action γ v)) (fun i => ((c i : ℕ) : ℂ) / M) ∧
      den γ.1 (sym v) *ᵥ tau_shifted_sum (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        κ • tau_shifted_sum (sym (extend_action γ v)) (fun i => ((c i : ℕ) : ℂ) / M) := by
  have h4 : (4 : ℕ) ∣ 2 * M ^ 2 := by
    obtain ⟨k, rfl⟩ := two_dvd_m; exact ⟨2 * k ^ 2, by ring⟩
  obtain ⟨κ, hκ, h⟩ := commutator_relation_2 g γ (rel_dvd_of_dvd hγ h4) v boolean_component_weight
  refine ⟨κ, hκ, fun c => ?_⟩
  have hx : (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M := by
    funext i; simp
  obtain ⟨k, hk⟩ := shift M hM γ.1 hγ c
  obtain ⟨h1, h2⟩ := h (fun i => ((c i : ℕ) : ℂ) / M)
  obtain ⟨e1, e2⟩ := commutator_relation g M (sym (extend_action γ v)) (fun i => ((c i : ℕ) : ℤ)) k hM
  have hs : coord_is_special ℂ γ *ᵥ (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
    rw [hx]; exact hk
  rw [hs] at h1 h2
  rw [e1, ← hx] at h1
  rw [e2, ← hx] at h2
  exact ⟨h1, h2⟩

namespace symplectic_negation_and_lattice_identities
variable {g : ℕ}

lemma spanning_set_has_nonsingular_det {ι : Type} (w : ι → Fin g → ℂ)
    (hw : Submodule.span ℂ (Set.range w) = ⊤) : ∃ y : Fin g → ι, (of fun j a => w (y a) j).det ≠ 0 := by
  obtain ⟨κ, a, -, exists_integer_valued_element_sharing_kernel, hli⟩ := exists_linearIndependent' ℂ w
  rw [hw] at exists_integer_valued_element_sharing_kernel
  let b := Module.Basis.mk hli exists_integer_valued_element_sharing_kernel.ge
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨a ∘ e.symm, ?_⟩
  have h_ring_extension : LinearIndependent ℂ (fun i => w (a (e.symm i))) := hli.comp e.symm e.symm.injective
  have hu : IsUnit (of fun i => w (a (e.symm i))) := linearIndependent_rows_iff_isUnit.1 h_ring_extension
  have h : (of fun j a' => w ((a ∘ e.symm) a') j) = (of fun i => w (a (e.symm i)))ᵀ := by ext; rfl
  rw [h, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma span_or_orthogonal_complement {ι : Type} (w : ι → Fin g → ℂ) :
    Submodule.span ℂ (Set.range w) = ⊤ ∨ ∃ ξ : Fin g → ℂ, ξ ≠ 0 ∧ ∀ i, w i ⬝ᵥ ξ = 0 := by
  rcases eq_or_ne (Submodule.span ℂ (Set.range w)) ⊤ with h | h
  · exact Or.inl h
  · right
    obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfx : ∀ x, f x = x ⬝ᵥ fun j => f fun k => if j = k then 1 else 0 := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [dotProduct, smul_eq_mul]
    refine ⟨fun j => f fun k => if j = k then 1 else 0, ?_, fun i => ?_⟩
    · intro h0; apply rational_in_zmultiples_implies_zero
      refine LinearMap.ext fun x => ?_
      rw [hfx, h0, dotProduct_zero]; rfl
    · rw [← hfx]; exact hf (Submodule.subset_span ⟨i, rfl⟩)

lemma real_decomposition_of_complex_vector_symplectic_negation_and_lattice_identities (τ : triplet_structure g) (hτ : τ ∈ symm_implies g) (ξ : Fin g → ℂ) :
    ∃ η₁ η₂ : Fin g → ℝ, ∀ j, ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j = ξ j := by
  set Y := τ.map im
  set X := τ.map re
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.2 hτ.2.det_pos.ne'
  set η₂ : Fin g → ℝ := -(Y⁻¹ *ᵥ fun j => (ξ j).im)
  have h_le_y_prime : Y *ᵥ η₂ = -(fun j => (ξ j).im) := by
    simp only [η₂, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨fun j => (ξ j).re + (X *ᵥ η₂) j, η₂, fun j => ?_⟩
  have hasFDeriv_re_of_hasDerivAt : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).re = (X *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.re_sum, X]
  have hasFDeriv_im_of_hasDerivAt : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).im = (Y *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.im_sum, Y]
  apply Complex.ext
  · rw [sub_re, hasFDeriv_re_of_hasDerivAt, ofReal_re]; ring
  · rw [sub_im, hasFDeriv_im_of_hasDerivAt, h_le_y_prime, ofReal_im]; simp

lemma J_matrix_sum_elim {R : Type} [CommRing R] (u : Fin g ⊕ Fin g → R) :
    Matrix.J (Fin g) R *ᵥ u = Sum.elim (fun j => -u (.inr j)) (fun j => u (.inl j)) := by
  funext i
  cases i <;> simp [Matrix.J, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

lemma eq_complex_dot (τ : triplet_structure g) (z : fin_g_coproduct g → ℝ) : theta_series_sum_theta_series_lie_algebra τ z = base_scale_factor τ (fun i => ((z i : ℝ) : ℂ)) := by
  unfold theta_series_sum_theta_series_lie_algebra base_scale_factor positive_definite_endomorphism
  dsimp only
  congr 1; funext n
  congr 1
  have hu : (fun j => ((n j : ℤ) : ℂ) + -((z (.inr j) : ℝ) : ℂ)) = fun j => ((n j : ℤ) : ℂ) - ((z (.inr j) : ℝ) : ℂ) := by
    funext j; ring
  rw [hu]
  have h2 : (fun j => -((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ)) =
      -((fun j => ((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ))) := by
    simp [dotProduct]
  rw [h2]; ring

end symplectic_negation_and_lattice_identities

namespace symplectic_negation_and_lattice_identities
variable {g : ℕ}

lemma has_deriv_at_theta_shift_symplectic_negation_and_lattice_identities (analyticity_derivative : theta_analyticity_and_derivative) (M : ℕ) (v : upper_triangle_function g) (boolean_component_weight : v ∈ transcendence_flatness_framework g) (c : separating_model_data g M) (η : fin_g_coproduct g → ℝ) :
    HasDerivAt (fun t : ℝ => box_sum_over_finite_set M (sym v) (0 + t • η) c)
      (-(2 * Real.pi * I) * ((fun i => ((η i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ
        (fromRows (sym v) (1 : triplet_structure g) *ᵥ tau_shifted_sum (sym v) (fun i => ((c i : ℕ) : ℂ) / M)))) 0 := by
  set τ := sym v
  set neg_twice_imag_part : fin_g_coproduct g → ℝ := fun i => ((c i : ℕ) : ℝ) / M with hxr
  set witt_index_inr_inr_inr_inl : topologically_generates g → ℂ := fun i => ((c i : ℕ) : ℂ) / M with hxc
  set eta_castAdd_zero : topologically_generates g → ℂ := fun i => ((η i : ℝ) : ℂ) with h_coeff_eq_10
  set a : ℝ := neg_twice_imag_part ⬝ᵥ J (Fin g) ℝ *ᵥ η with ha
  set K : ℂ := 2 * Real.pi * I * (-(a : ℂ) / 2) with hK
  obtain ⟨-, hv'⟩ := analyticity_derivative g
  obtain ⟨hA, -, hD, -⟩ := hv' v boolean_component_weight witt_index_inr_inr_inr_inl
  have hd : DifferentiableAt ℂ (base_scale_factor τ) witt_index_inr_inr_inr_inl :=
    (hA.comp (analyticAt_const.prod analyticAt_id) : AnalyticAt ℂ (fun y => base_scale_factor τ y) witt_index_inr_inr_inr_inl).differentiableAt
  have h_hom_bound : HasDerivAt (fun t : ℝ => witt_index_inr_inr_inr_inl + t • eta_castAdd_zero) eta_castAdd_zero 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eta_castAdd_zero).const_add witt_index_inr_inr_inr_inl
  have h_log_height_bound_2 : HasDerivAt (fun t : ℝ => base_scale_factor τ (witt_index_inr_inr_inr_inl + t • eta_castAdd_zero)) (fderiv ℂ (base_scale_factor τ) witt_index_inr_inr_inr_inl eta_castAdd_zero) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 h_hom_bound (by simp)
  have hph : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * K)) K 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const K).cexp
  have H := hph.mul h_log_height_bound_2
  have h_sum_elim_eq : (fun t : ℝ => box_sum_over_finite_set M τ (0 + t • η) c) =
      fun t : ℝ => exp ((t : ℂ) * K) * base_scale_factor τ (witt_index_inr_inr_inr_inl + t • eta_castAdd_zero) := by
    funext t
    simp only [box_sum_over_finite_set, lower_tail_sup, eq_complex_dot]
    congr 1
    · unfold ex; congr 1
      rw [zero_add, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hxr, ← ha, hK]
      push_cast; ring
    · congr 1; funext i
      simp [hxc, h_coeff_eq_10]
  rw [h_sum_elim_eq]
  convert H using 1
  rw [hD]
  have hB : eta_castAdd_zero ⬝ᵥ J (Fin g) ℂ *ᵥ witt_index_inr_inr_inr_inl = -(a : ℂ) := by
    rw [ha, J_matrix_sum_elim, J_matrix_sum_elim]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h_coeff_eq_10, hxc, hxr]
    push_cast
    rw [← sub_eq_zero]
    simp only [mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro j _; ring
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hB]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, zero_smul, add_zero, smul_eq_mul, hK]
  ring

lemma mem_open_map_mul (τ : triplet_structure g) (hτ : τ.IsSymm) (η₁ η₂ : Fin g → ℝ) (w : Fin g → ℂ) :
    (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ (fromRows τ (1 : triplet_structure g) *ᵥ w) =
      -(w ⬝ᵥ fun j => ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) := by
  have e : (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) =
      Sum.elim (fun j => ((η₁ j : ℝ) : ℂ)) (fun j => ((η₂ j : ℝ) : ℂ)) := by
    funext i; cases i <;> rfl
  have hf : fromRows τ (1 : triplet_structure g) *ᵥ w = Sum.elim (τ *ᵥ w) w := by
    funext i; cases i <;> simp [mulVec, dotProduct, Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [e, hf, J_matrix_sum_elim]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hd : ∀ p q r s : Fin g → ℂ, Sum.elim p q ⬝ᵥ Sum.elim r s = p ⬝ᵥ r + q ⬝ᵥ s := by
    intro p q r s; simp [dotProduct, Fintype.sum_sum_type]
  rw [hd, dotProduct_mulVec, ← mulVec_transpose, hτ.eq]
  simp only [dotProduct]
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro j _; ring

lemma exists_nonsingular_matrix (relation_degree_field : pushout_property) (analyticity_derivative : theta_analyticity_and_derivative) {M : ℕ} (hM : 0 < M) (two_dvd_m : 2 ∣ M) (v : upper_triangle_function g) (boolean_component_weight : v ∈ transcendence_flatness_framework g) :
    ∃ y : Fin g → separating_model_data g M, (of fun j a => tau_shifted_sum (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 := by
  rcases span_or_orthogonal_complement (fun c : separating_model_data g M => tau_shifted_sum (sym v) (fun i => ((c i : ℕ) : ℂ) / M)) with h | ⟨ξ, hξ, hw⟩
  · exact spanning_set_has_nonsingular_det _ h
  · exfalso
    have hτ : sym v ∈ symm_implies g := boolean_component_weight
    obtain ⟨η₁, η₂, hη⟩ := real_decomposition_of_complex_vector_symplectic_negation_and_lattice_identities (sym v) hτ ξ
    have neg_varpi_le_xi : (fun j => ((η₁ j : ℝ) : ℂ) - (sym v *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) = ξ := funext hη
    have hF := (relation_degree_field g M hM two_dvd_m (sym v) hτ).2.2.1 0 (Sum.elim η₁ η₂) 0 (fun c => by
      have := has_deriv_at_theta_shift_symplectic_negation_and_lattice_identities analyticity_derivative M v boolean_component_weight c (Sum.elim η₁ η₂)
      rw [mem_open_map_mul (sym v) hτ.1, neg_varpi_le_xi, hw c] at this
      simpa using this)
    apply hξ
    funext j
    rw [← hη j]
    have h1 : η₁ = 0 := funext fun k => by simpa using congrFun hF (.inl k)
    have h2 : η₂ = 0 := funext fun k => by simpa using congrFun hF (.inr k)
    subst h1 h2
    simp [mulVec, dotProduct]

end symplectic_negation_and_lattice_identities

theorem determinant_nonvanishing_from_hypotheses : determinant_property_from_hypotheses := by
  intro relation_degree_field analyticity_derivative commutator_relation commutator_relation_2 g M hM two_dvd_m
  refine ⟨fun v boolean_component_weight => symplectic_negation_and_lattice_identities.exists_nonsingular_matrix relation_degree_field analyticity_derivative hM two_dvd_m v boolean_component_weight, ?_⟩
  intro γ ε hε hγ v boolean_component_weight c₀ c
  have theta_diff_on : ∀ τ : triplet_structure g, rational_theta_series M τ c₀ = base_scale_factor τ (fun i => ((c₀ i : ℕ) : ℂ) / M) := by
    intro τ; unfold rational_theta_series; rw [(analyticity_derivative g).1]; congr 1; funext i; push_cast; rfl
  rcases hε with rfl | rfl
  · have hγ' : approx_mod_integer (2 * M ^ 2) γ.1 1 := by simpa using hγ
    obtain ⟨κ, -, h⟩ := theta_transformation_proportionality analyticity_derivative commutator_relation commutator_relation_2 hM two_dvd_m γ hγ' v boolean_component_weight
    rw [theta_diff_on, theta_diff_on, (h c₀).1, (h c).2, smul_smul]
    congr 1; push_cast; ring
  · have hγ' : approx_mod_integer (2 * M ^ 2) (symplectic_negation_and_lattice_identities.symplectic_neg γ).1 1 := by
      intro i j
      have h0 := hγ i j
      have e : ((symplectic_negation_and_lattice_identities.symplectic_neg γ).1 - 1) i j = -((γ.1 - (-1 : ℤ) • 1) i j) := by
        simp [symplectic_negation_and_lattice_identities.symplectic_neg, Matrix.sub_apply]; ring
      rw [e]; exact (dvd_neg).2 h0
    obtain ⟨κ, -, h⟩ := theta_transformation_proportionality analyticity_derivative commutator_relation commutator_relation_2 hM two_dvd_m (symplectic_negation_and_lattice_identities.symplectic_neg γ) hγ' v boolean_component_weight
    have hact : extend_action (symplectic_negation_and_lattice_identities.symplectic_neg γ) v = extend_action γ v := by
      unfold extend_action; show restrict_upper (multiplicative_action_instance (-γ.1) (sym v)) = restrict_upper (multiplicative_action_instance γ.1 (sym v)); rw [symplectic_negation_and_lattice_identities.action_neg_invariant]
    have hden : den (symplectic_negation_and_lattice_identities.symplectic_neg γ).1 (sym v) = -den γ.1 (sym v) := symplectic_negation_and_lattice_identities.den_neg_antisymmetric γ.1 (sym v)
    rw [hact, hden] at h
    have h2 := (h c).2
    rw [neg_mulVec] at h2
    have h3 : den γ.1 (sym v) *ᵥ tau_shifted_sum (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        -(κ • tau_shifted_sum (sym (extend_action γ v)) (fun i => ((c i : ℕ) : ℂ) / M)) := by rw [← h2, neg_neg]
    rw [theta_diff_on, theta_diff_on, (h c₀).1, h3, smul_neg, smul_smul, ← neg_smul]
    congr 1; push_cast; ring

end theta_series_lie_algebra.good_uniformization_hypotheses
