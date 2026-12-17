import Proofs.algebraic_group_decomposition
import Proofs.orbit_map_structural_axioms

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_degree
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic

section
variable {n : ℕ} (L : structure_alt_jac n) {R S : Type} [CommRing R] [CommRing S]
def ad_linear_map_simultaneous_diagonalization_lie (R : Type) [CommRing R] : vec_2 n R →ₗ[R] sq_matrix n R := Fintype.linearCombination R fun i => (L.c i).map Int.cast
theorem ad_additive_adjoint_structure_constants (x y : vec_2 n R) : ad L R (x + y) = ad L R x + ad L R y := map_add (ad_linear_map_simultaneous_diagonalization_lie L R) x y
theorem ad_subtractive_simultaneous_diagonalization_lie (x y : vec_2 n R) : ad L R (x - y) = ad L R x - ad L R y := map_sub (ad_linear_map_simultaneous_diagonalization_lie L R) x y
theorem ad_smul_linear_bilinear_symplectic_bounds (c : R) (x : vec_2 n R) : ad L R (c • x) = c • ad L R x := map_smul (ad_linear_map_simultaneous_diagonalization_lie L R) c x
theorem ad_trivial_kernel : ad L R 0 = 0 := map_zero (ad_linear_map_simultaneous_diagonalization_lie L R)
theorem map_ad_map (φ : R →+* S) (x : vec_2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem ad_L_mul_map_ring_hom (φ : R →+* S) (x y : vec_2 n R) : ad L S (φ ∘ x) *ᵥ (φ ∘ y) = φ ∘ (ad L R x *ᵥ y) :=
  funext fun i => by rw [← map_ad_map]; exact (φ.map_mulVec _ _ i).symm
theorem b_antisymmetric (x y : vec_2 n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring
theorem twisted_discriminant (x y : vec_2 n R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have h : ∀ i j, (L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast =
      ∑ k, (L.c i k j : R) • (L.c k).map Int.cast := fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    simp only [map_sub, map_mul, map_sum, map_zsmul] at this
    simp only [Int.cast_smul_eq_zsmul]
    exact this
  have e : ∀ x y : vec_2 n R, ad L R x * ad L R y = ∑ i, ∑ j, (x i * y j) • ((L.c i).map Int.cast * (L.c j).map Int.cast) :=
    fun x y => by simp only [ad, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [e, e, Finset.sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [mul_comm (y _), ← Finset.sum_sub_distrib, ← smul_sub, h, Finset.smul_sum, smul_smul]
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  simp only [mul_right_comm]

theorem ad_L_bracket_in_submodule {U U' : nat_le_mul_class n} {W : Submodule ℝ (vec_2 n ℝ)} (h : ∀ a ∈ U, ∀ b ∈ U', int_to_rat_coe (ad L ℚ a *ᵥ b) ∈ W) {x y : vec_2 n ℝ}
    (hx : x ∈ real_span_lie U) (hy : y ∈ real_span_lie U') : ad L ℝ x *ᵥ y ∈ W :=
  by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine (Submodule.span_le (p := W.comap (ad L ℝ (int_to_rat_coe a)).mulVecLin)).2 ?_ hy
    rintro _ ⟨b, hb, rfl⟩
    have e : ad L ℝ (int_to_rat_coe a) *ᵥ int_to_rat_coe b = int_to_rat_coe (ad L ℚ a *ᵥ b) := ad_L_mul_map_ring_hom L (Rat.castHom ℝ) a b
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, e]
    exact h a ha b hb
  | zero => rw [ad_trivial_kernel, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ a b => rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem a b
  | smul _ _ _ a => rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact W.smul_mem _ a
theorem integral_form_monotone {U U' : nat_le_mul_class n} (h : U ≤ U') : real_span_lie U ≤ real_span_lie U' := Submodule.span_mono (Set.image_mono h)
theorem coe_mem_real_span {U : nat_le_mul_class n} {x : vec_2 n ℚ} (h : x ∈ U) : int_to_rat_coe x ∈ real_span_lie U := Submodule.subset_span ⟨x, h, rfl⟩
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} {u ξ η : vec_2 D.n ℂ} {a b : ℂ} {N : ℕ} {v : sq_matrix D.n ℤ}

theorem cartan_element_in_center (h : y ∈ D.X) : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h
theorem membership_gives_decomposition (h : D.good_sequence_properties U y) : D.compatible_tau_lie U y :=
  ⟨h.1, h.2.1, fun _ hx => ad_L_bracket_in_submodule D.L (fun a u b w => coe_mem_real_span (h.2.1 a u b w)) h.2.2 (coe_mem_real_span hx)⟩
theorem commutator_in_span_toR (h : D.compatible_tau_lie U y) (hx : x ∈ real_span_lie U) : ad D.L ℝ y *ᵥ x ∈ real_span_lie U :=
  (Submodule.span_le (p := (real_span_lie U).comap (ad D.L ℝ y).mulVecLin)).2 (Set.forall_mem_image.2 h.2.2) hx

theorem kernel_membership_iff_stability (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (h : D.good_sequence_properties U y) (hx : D.compatible_tau_lie U x) : x ∈ D.shifted_set U y := by
  have n1 := membership_gives_decomposition h
  have shift_two := (le_H_plus_one_times_pi D U y n1).2.2.2.1
  obtain ⟨a, a1, a2⟩ := (le_H_plus_one_times_pi D U x hx).2.2.1
  have z : ∀ a ∈ U, ∀ b ∈ D.exists_commute U, ad D.L ℚ a *ᵥ b = 0 := fun a u b w =>
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w a) u
  have s : real_span_lie (U ⊔ D.exists_commute U) ≤ real_span_lie U ⊔ real_span_lie (D.exists_commute U) := Submodule.span_le.2 (Set.forall_mem_image.2 fun c w => by
    obtain ⟨p, p1, q, q_bracket_bound, rfl⟩ := Submodule.mem_sup.1 w
    exact Submodule.mem_sup.2 ⟨_, coe_mem_real_span p1, _, coe_mem_real_span q_bracket_bound, funext fun i => (Rat.cast_add _ _).symm⟩)
  refine (((galois_gl_finite_fiber_3 D U y n1).2.1 (U ⊔ D.exists_commute U) ⟨h.1, fun c w c' w' => ?_, fun c w => ?_⟩ fun c w =>
    ⟨w.1, integral_form_monotone le_sup_left w.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun c w => ⟨?_, w.2⟩))).ge ⟨hx.1, ?_⟩
  · obtain ⟨p, p1, q, q_bracket_bound, rfl⟩ := Submodule.mem_sup.1 w
    obtain ⟨p', p2, q', pm_identity, rfl⟩ := Submodule.mem_sup.1 w'
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, z p p1 q' pm_identity, b_antisymmetric _ q p', z p' p2 q q_bracket_bound, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup (h.2.1 p p1 p' p2) (shift_two.2.1 q q_bracket_bound q' pm_identity)
  · obtain ⟨p, p1, q, q_bracket_bound, e⟩ := Submodule.mem_sup.1 (s (coe_mem_real_span w))
    rw [← e, mulVec_add]
    exact add_mem (integral_form_monotone le_sup_left (commutator_in_span_toR n1 p1)) (integral_form_monotone le_sup_right (commutator_in_span_toR shift_two q_bracket_bound))
  · obtain ⟨p, p1, q, q_bracket_bound, e⟩ := Submodule.mem_sup.1 (s w.1)
    obtain ⟨t, rfl⟩ := w.2
    have pm_identity : ad D.L ℝ y *ᵥ q = 0 := ad_L_bracket_in_submodule D.L (W := ⊥) (fun a u b w => by
      rw [z a u b w]; exact funext fun _ => Rat.cast_zero) h.2.2 q_bracket_bound
    have := congrArg (fun c => ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ c)) e
    simp only [mulVec_add, pm_identity, add_zero, mulVecLin_apply] at this
    rw [mulVec_mulVec t, mulVec_mulVec t, ← pow_three, (cartan_element_in_center h.1).1, neg_mulVec] at this
    exact neg_mem_iff.1 (this ▸ commutator_in_span_toR n1 (commutator_in_span_toR n1 p1))
  · rw [← sub_add_sub_cancel x a y]
    exact add_mem (integral_form_monotone le_sup_right a2) (integral_form_monotone le_sup_left (sub_mem a1 h.2.2))

def prod_X_sub_C (N : ℕ) (v : sq_matrix D.n ℂ) : sq_matrix D.n ℂ := (N : ℂ) • 1 - v

theorem vec_single_of_vanishing (v : sq_matrix D.n ℤ) {R : Type} [CommRing R] (x : vec_2 D.n R) :
    v.map Int.cast *ᵥ x = ∑ j, x j • fun i => (((v *ᵥ Pi.single j 1) i : ℤ) : R) := by
  ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem orthogonal_complement_in_kernel (h : D.projection_structure_step_filtration_projection U N v) (e : prod_X_sub_C N (v.map Int.cast) *ᵥ ξ = 0) : ξ ∈ cons_bit U := by
  rw [prod_X_sub_C, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, vec_single_of_vanishing] at e
  rw [← (cons_bit U).smul_mem_iff (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.2 h.1.ne'), e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span 
    ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]⟩)

theorem complement_brackets_span_zero (h : D.projection_structure_step_filtration_projection U N v) (hy : D.compatible_tau_lie U y) (hx : x ∈ real_span_lie U) : prod_X_sub_C N (v.map Int.cast) *ᵥ unit_conjugate x = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, r = (N : ℝ) • x - v.map Int.cast *ᵥ x := ⟨_, rfl⟩
  have r1 : r ∈ real_span_lie U := by
    rw [hr, vec_single_of_vanishing]
    exact sub_mem (Submodule.smul_mem _ _ hx) (sum_mem fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat]⟩))
  have r2 : ∀ z ∈ real_span_lie U, r ⬝ᵥ transpose_relation D.L ℝ *ᵥ z = 0 := fun z hz => (Submodule.span_le (p := LinearMap.ker
    ((dotProductBilin ℝ ℝ r).comp (transpose_relation D.L ℝ).mulVecLin))).2 (Set.forall_mem_image.2 fun c w => by
      have e : r = ∑ j, x j • int_to_rat_coe ((N : ℚ) • cast_vec_int_to_rat (Pi.single j 1) - cast_vec_int_to_rat (v *ᵥ Pi.single j 1)) := by
        rw [hr, vec_single_of_vanishing]; ext i; simp [int_to_rat_coe, cast_vec_int_to_rat, mul_sub, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), mul_comm]
      change r ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe c = 0
      rw [e, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      have := (h.2 (Pi.single j 1)).2 c w
      generalize (N : ℚ) • cast_vec_int_to_rat (Pi.single j 1) - cast_vec_int_to_rat (v *ᵥ Pi.single j 1) = t at this ⊢
      simp only [dotProduct, mulVec, int_to_rat_coe, transpose_relation, of_apply] at this ⊢
      exact_mod_cast this) hz
  have height_zero_real : r = 0 := by_contra fun e => ((cartan_element_in_center hy.1).2.dotProduct_mulVec_pos e).ne' (by
    rw [neg_mulVec, ← mulVec_mulVec, dotProduct_neg, star_trivial, r2 _, neg_zero]
    rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem r1 (Submodule.smul_mem _ _ (commutator_in_span_toR hy (commutator_in_span_toR hy r1))))
  rw [prod_X_sub_C, sub_mulVec, smul_mulVec, one_mulVec]
  ext i
  have := congrFun (hr.symm.trans height_zero_real) i
  simp only [mulVec, dotProduct, unit_conjugate, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_apply, Pi.zero_apply] at this ⊢
  exact_mod_cast this

theorem ad_map_eq (y : vec_2 D.n ℝ) : D.embed_right_real y = ofRealHom.mapMatrix (ad D.L ℝ y) := (map_ad_map D.L ofRealHom y).symm

theorem commutes_with_integer_scalar (property_N : almost_complex_lattice_automorphic.N.structural_axioms) (hx : x ∈ D.X) (h : D.good_matrix_predicate (v.map Int.cast) x) :
    prod_X_sub_C N (v.map Int.cast) * D.embed_right_real x = D.embed_right_real x * prod_X_sub_C N (v.map Int.cast) := by
  have e : ofRealHom.mapMatrix (v.map (Int.cast : ℤ → ℝ)) = v.map Int.cast := by ext i j; simp
  have := congrArg ofRealHom.mapMatrix (((property_N D).2.2 x hx).2.2.1 (v.map Int.cast) ((congrArg (D.good_matrix_predicate · x) e).mpr h))
  rw [map_mul, map_mul, e, ← ad_map_eq] at this
  rw [prod_X_sub_C, sub_mul, mul_sub, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def p_adic_condition (y : vec_2 D.n ℝ) (a : ℂ) (u : vec_2 D.n ℂ) : Prop := D.embed_right_real y *ᵥ u = a • u

theorem uniform_ball (h : y ∈ D.X) : D.embed_right_real y * (D.embed_right_real y * D.embed_right_real y) = -D.embed_right_real y := by
  rw [← pow_three, ad_map_eq, ← map_pow, (cartan_element_in_center h).1, map_neg]
theorem pm_eigenvalue_relations (h : y ∈ D.X) : D.embed_right_real y * D.pm y = -I • D.pm y ∧ D.pm y * D.embed_right_real y = -I • D.pm y ∧
    D.embed_right_real y * D.filter_add_step y = I • D.filter_add_step y := by
  simp only [pm, filter_add_step, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, mul_neg, mul_assoc, uniform_ball h]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> first | ring1 | linear_combination (1 / 2) * I_mul_I
theorem pm_shifts_eigenvalue (h : y ∈ D.X) (u : vec_2 D.n ℂ) : p_adic_condition y (-I) (D.pm y *ᵥ u) := by
  rw [p_adic_condition, mulVec_mulVec, (pm_eigenvalue_relations h).1, smul_mulVec]
theorem shifts_eigenvalue (h : y ∈ D.X) (u : vec_2 D.n ℂ) : p_adic_condition y I (D.filter_add_step y *ᵥ u) := by
  rw [p_adic_condition, mulVec_mulVec, (pm_eigenvalue_relations h).2.2, smul_mulVec]
theorem p_adic_condition.smul (h : p_adic_condition y a u) (c : ℂ) : p_adic_condition y a (c • u) := by rw [p_adic_condition, mulVec_smul, h, smul_comm]
theorem p_adic_condition.neg_2 (h : p_adic_condition y a u) : p_adic_condition y a (-u) := by rw [p_adic_condition, mulVec_neg, h, smul_neg]
theorem p_adic_condition.pm (h : p_adic_condition y a u) (e : I * a = a * a) : D.pm y *ᵥ u = 0 := by
  rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h, smul_smul, smul_smul, e,
    sub_self, smul_zero]
theorem p_adic_condition.shift (h : p_adic_condition y a ξ) : D.embed_right_real y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.embed_right_real y + a • ad D.L ℂ ξ := by
  rw [← ad_smul_linear_bilinear_symplectic_bounds, ← h, embed_right_real, twisted_discriminant, add_sub_cancel]
theorem p_adic_condition.commutator_x (h : p_adic_condition y a ξ) (h' : p_adic_condition y b u) : p_adic_condition y (a + b) (ad D.L ℂ ξ *ᵥ u) := by
  rw [p_adic_condition, mulVec_mulVec, h.shift, add_mulVec, ← mulVec_mulVec, h', mulVec_smul, smul_mulVec, add_smul, add_comm]
theorem p_adic_condition.integrable_zero_2 (hy : y ∈ D.X) (k : ℤ) (h : p_adic_condition y a u) (e : a = k * I) (e' : k - k ^ 3 ≠ 0) : u = 0 := by
  have := congrArg (· *ᵥ u) (uniform_ball hy)
  simp only [← mulVec_mulVec, neg_mulVec, show D.embed_right_real y *ᵥ u = a • u from h, mulVec_smul, smul_smul] at this
  rw [eq_neg_iff_add_eq_zero, ← add_smul] at this
  refine (smul_eq_zero.1 this).resolve_left fun z => mul_ne_zero (Int.cast_ne_zero.2 e') I_ne_zero ?_
  rw [e] at z
  push_cast
  linear_combination z - k ^ 3 * I * I_mul_I
theorem zero_eigenvec_exists (y : vec_2 D.n ℝ) : p_adic_condition y 0 (unit_conjugate y) :=
  (self_eq_neg.1 (b_antisymmetric D.L (unit_conjugate y) (unit_conjugate y))).trans (zero_smul ℂ (unit_conjugate y)).symm

theorem three_way_shifted_sum (hy : y ∈ D.X) {ζ : vec_2 D.n ℂ} (h1 : p_adic_condition y (-I) ξ) (h2 : p_adic_condition y (-I) η) (h3 : p_adic_condition y (-I) ζ) :
    ad D.L ℂ ξ * (ad D.L ℂ η * ad D.L ℂ ζ) = 0 := ext_iff_mulVec.2 fun u => by
  have h0 : p_adic_condition y 0 ((1 + D.embed_right_real y * D.embed_right_real y) *ᵥ u) := by
    rw [p_adic_condition, mulVec_mulVec, mul_add, uniform_ball hy, mul_one, add_neg_cancel, zero_mulVec, zero_smul]
  have e : u = (1 + D.embed_right_real y * D.embed_right_real y) *ᵥ u + D.pm y *ᵥ u + D.filter_add_step y *ᵥ u := by
    rw [← add_mulVec, ← add_mulVec, show 1 + D.embed_right_real y * D.embed_right_real y + D.pm y + D.filter_add_step y = 1 by rw [data_bundle_almost_complex_lattice_automorphic.pm, filter_add_step, sq]; module,
      one_mulVec]
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e]
  simp only [mulVec_add]
  rw [(h1.commutator_x (h2.commutator_x (h3.commutator_x h0))).integrable_zero_2 hy (-3) (by push_cast; ring) (by norm_num),
    (h1.commutator_x (h2.commutator_x (h3.commutator_x (pm_shifts_eigenvalue hy u)))).integrable_zero_2 hy (-4) (by push_cast; ring) (by norm_num),
    (h1.commutator_x (h2.commutator_x (h3.commutator_x (shifts_eigenvalue hy u)))).integrable_zero_2 hy (-2) (by push_cast; ring) (by norm_num), add_zero, add_zero]

theorem e2_additive_on_fixed_points (hy : y ∈ D.X) (h1 : p_adic_condition y (-I) ξ) (h2 : p_adic_condition y (-I) η) : D.e2 (ξ + η) = D.e2 ξ * D.e2 η := by
  have c := twisted_discriminant D.L η ξ
  rw [(h2.commutator_x h1).integrable_zero_2 hy (-2) (by push_cast; ring) (by norm_num), ad_trivial_kernel, eq_comm, sub_eq_zero] at c
  simp only [e2, ad_additive_adjoint_structure_constants, sq, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, c,
    three_way_shifted_sum hy h1 h1 h2, three_way_shifted_sum hy h1 h2 h2, mul_zero, smul_zero]
  module
theorem e2_product_one (hy : y ∈ D.X) (h : p_adic_condition y (-I) ξ) : D.e2 (-ξ) * D.e2 ξ = 1 ∧ D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [← e2_additive_on_fixed_points hy h.neg_2 h, ← e2_additive_on_fixed_points hy h h.neg_2, neg_add_cancel, add_neg_cancel]
  simp [e2, ad_trivial_kernel]
theorem e2_action_expansion (ξ u : vec_2 D.n ℂ) :
    D.e2 ξ *ᵥ u = u + ad D.L ℂ ξ *ᵥ u + (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ u) := by
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem e2_action_on_analytic_geometry_and_lie_algebra (h : p_adic_condition y (-I) ξ) : D.e2 ξ *ᵥ unit_conjugate y = unit_conjugate y + I • ξ := by
  have e : ad D.L ℂ ξ *ᵥ unit_conjugate y = I • ξ := (b_antisymmetric _ _ _).trans ((congrArg Neg.neg h).trans (by rw [neg_smul, neg_neg]))
  rw [e2_action_expansion, e, mulVec_smul, self_eq_neg.1 (b_antisymmetric D.L ξ ξ), smul_zero, smul_zero, add_zero]

end almost_complex_lattice_automorphic.transcendence_degree
