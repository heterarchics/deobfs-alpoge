import Proofs.smoothness_elimination_density
import Proofs.congruence_subgroup_action
import Proofs.equivariant_homomorphism
import Proofs.galois_span_factorization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.triangular_group_structure
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
open W (integrality_conditions_main)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {l m n : ℕ}

def c (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
theorem int_matrix_to_rat_mul_galois_matrix_arithmetic (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) : c (A * B) = c A * c B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem int_matrix_to_rat_add (A B : Matrix (Fin m) (Fin n) ℤ) : c (A + B) = c A + c B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem closed_under_sub (A B : Matrix (Fin m) (Fin n) ℤ) : c (A - B) = c A - c B := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem int_matrix_to_rat_smul (k : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) : c (k • A) = (k : ℚ) • c A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem int_matrix_to_rat_one : c (1 : sq_matrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem mod_four_characterization {N : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} (h : congruent_mod_n N A B) : ∃ R, A = B + (N : ℤ) • R := by
  choose R hR using h
  exact ⟨of R, sub_eq_iff_eq_add'.1 (Matrix.ext hR)⟩
theorem congruent_mod_n_iff_zmod_eq {N : ℕ} {A B : sq_matrix n ℤ} : congruent_mod_n N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem matrix_product_composition_filtered_ring_approximation (α : Matrix (Fin l) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) (y : vec_2 n ℝ) : integrality_conditions_main (α * β) y = integrality_conditions_main α (integrality_conditions_main β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem identity_matrix_action_padic_centralizer_bound (y : vec_2 n ℝ) : integrality_conditions_main (1 : sq_matrix n ℚ) y = y := (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)
theorem exists_rational_diagonalization {M : ℕ} (d : 3 ∣ M) {A : sq_matrix D.n ℤ} (g : congruent_mod_n M A 1) (h : D.Hom D (c A)) : ∃ γ ∈ D.tag_of M, ∀ y, multiplicative_action_instance γ y = integrality_conditions_main (c A) y := by
  have e : map_to_real_x (c A) = A.map (Int.cast : ℤ → ℝ) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have d0 : A.det ≠ 0 := fun z => by
    have := congrArg det (congruent_mod_n_iff_zmod_eq.1 (approx_cong_of_dvd d g))
    rw [← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact zero_ne_one this
  have r : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (A.map (Int.cast : ℤ → ℝ)) := ⟨⟨((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 d0)).isUnit, e ▸ hom_equivariance_of_ad h⟩,
    e ▸ (h.2 : ∀ y ∈ D.X, map_to_real_x (c A) *ᵥ y ∈ D.X)⟩
  have k := congrArg det (parabolic_automorphism_structure.transpose_relation r.1.2 (mul_nonsing_inv _ r.1.1))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (M_nonsingular D.mem)] at k
  have u : IsUnit A.det := IsUnit.of_mul_eq_one A.det (Int.cast_injective (α := ℝ) (by
    rw [Int.cast_mul, Int.cast_det, Int.cast_one]; exact k))
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : sq_matrix D.n ℤ →+* sq_matrix D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨A, A⁻¹, mul_nonsing_inv _ u, nonsing_inv_mul _ u⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm
    (Set.image_subset_iff.2 r.2) fun x hx => ⟨_, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (mul_nonsing_inv _ r.1.1)).trans (one_mulVec x))⟩⟩, g⟩, fun y => (congrArg (· *ᵥ y) e).symm⟩
  rw [map_mul, map_mul, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map]
  exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))

variable (D D') in
structure integral_inverse_pair (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (α' : Matrix (Fin D.n) (Fin D'.n) ℚ) (q : ℕ) : Prop where
  hom : D.Hom D' α ∧ D'.Hom D α'
  inv : α * α' = 1 ∧ α' * α = 1
  den : ∃ (a a' : ℕ), ∃ A A', c A = (a : ℚ) • α ∧ c A' = (a' : ℚ) • α' ∧ q = a * a'
variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ} {q : ℕ}
theorem integral_inverse_pair.symm (h : integral_inverse_pair D D' α α' q) : integral_inverse_pair D' D α' α q :=
  ⟨h.hom.symm, h.inv.symm, let ⟨a, a', A, A', e, e', f⟩ := h.den; ⟨a', a, A', A, e', e, f.trans (mul_comm _ _)⟩⟩
theorem exists_integral_inverse (h : D.matroid_isomorphism D' α) {N : ℕ} (d : ∀ i k, (α i k).den ∣ N) : ∃ α', integral_inverse_pair D D' α α' (N ^ 2 * (transpose_relation D.L ℤ).det.natAbs) := by
  have sj := (equiv_implies_bijective_and_image_containment h).2
  obtain ⟨n, L, y₀, p⟩ := D
  obtain ⟨n', L', a_unit_element, p'⟩ := D'
  obtain ⟨rk, rfl : n = n', h⟩ := h
  change sq_matrix n ℚ at α
  have u : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (rk.symm.trans (rank_eq_finrank_span_cols _)))))
  have i := mul_nonsing_inv α u
  have i' := nonsing_inv_mul α u
  have a : ∀ x, ad L' ℚ (α *ᵥ x) = α * ad L ℚ x * α⁻¹ := fun x => by
    rw [show α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α from h.1 x, mul_assoc, i, mul_one]
  have k : αᵀ * (transpose_relation L' ℚ * α) = transpose_relation L ℚ := matrix_bilinear_form_injective fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, a, a, mul_assoc α, mul_assoc α,
      trace_mul_comm]
    simp only [mul_assoc, i', mul_one]
    rw [← mul_assoc α⁻¹, i', one_mul]
  choose A hA using fun i k => show ∃ z : ℤ, (z : ℚ) = N * α i k from let ⟨t, e⟩ := d i k
    ⟨(α i k).num * t, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩
  have eA : c (of A) = (N : ℚ) • α := Matrix.ext hA
  obtain ⟨s, hs⟩ : (transpose_relation L ℤ).det ∣ (transpose_relation L ℤ).det.natAbs := Int.dvd_natAbs.2 dvd_rfl
  refine ⟨α⁻¹, ⟨h, fun x => ?_, fun x hx => ?_⟩, ⟨i, i'⟩, N, N * (transpose_relation L ℤ).det.natAbs, _, s • ((transpose_relation L ℤ).adjugate * ((of A)ᵀ * transpose_relation L' ℤ)),
    eA, ?_, by rw [sq, mul_assoc]⟩
  · have := a (α⁻¹ *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at this
    show α⁻¹ * ad L' ℚ x = ad L ℚ (α⁻¹ *ᵥ x) * α⁻¹
    rw [this, ← mul_assoc, ← mul_assoc, i', one_mul]
  · obtain ⟨y, hy, rfl⟩ := sj hx
    exact Set.mem_of_eq_of_mem ((matrix_product_composition_filtered_ring_approximation α⁻¹ α y).symm.trans (by rw [i', identity_matrix_action_padic_centralizer_bound])) hy
  have matrix_right_inverse : αᵀ * c (transpose_relation L' ℤ) = c (transpose_relation L ℤ) * α⁻¹ := by
    rw [show c (transpose_relation L ℤ) = αᵀ * (c (transpose_relation L' ℤ) * α) from k.symm, mul_assoc, mul_assoc, i, mul_one]
  show c (s • ((transpose_relation L ℤ).adjugate * ((of A)ᵀ * transpose_relation L' ℤ))) = ((N * (transpose_relation L ℤ).det.natAbs : ℕ) : ℚ) • α⁻¹
  rw [int_matrix_to_rat_smul, int_matrix_to_rat_mul_galois_matrix_arithmetic, int_matrix_to_rat_mul_galois_matrix_arithmetic, show c (of A)ᵀ = (N : ℚ) • αᵀ from congrArg transpose eA, smul_mul_assoc, matrix_right_inverse, mul_smul_comm, ← mul_assoc, ← int_matrix_to_rat_mul_galois_matrix_arithmetic,
    adjugate_mul, int_matrix_to_rat_smul, int_matrix_to_rat_one, smul_mul_assoc, one_mul, Nat.cast_mul, ← Int.cast_natCast (transpose_relation L ℤ).det.natAbs, hs, Int.cast_mul]
  module

theorem move (fn : homomorphism_compatibility) (b : integral_inverse_pair D D' α α' q) {C : D.galois_descent_data_approximation_admissibility} (C' : D'.galois_descent_data_approximation_admissibility) {M L : ℕ} (p : 0 < M) (d : 3 ∣ M) (h_zero_smul : 0 < L) (dvd_map : q * M ∣ L)
    {σ : ℂ ≃+* ℂ} (z : σ (C'.ζ M) = C'.ζ M) {y y' u} (m : C.is_Galois_equivariant_pair σ y y' u) (g : congruent_mod_n L (u L) 1) :
    matrix_quadratic_form_bounds.F.filtered_module_data D'.X (C'.θ M) σ (integrality_conditions_main α y) (integrality_conditions_main α y') := by
  have w := C.wf _ _ _ _ m
  obtain ⟨x, v, m', g'⟩ := (C'.ex M σ p d z).1 _ (b.hom.1.2 y w.1)
  obtain ⟨β, J, ⟨t, A, B, t0, hA, hB, l⟩, rfl⟩ := fn D D' C C' σ α y y' x u v b.hom.1 m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have triangular_action_conditions := Nat.mul_pos t0 h_zero_smul
  have c1 : congruent_mod_n L (u' (t * L)) 1 := by
    have := approx_cong_mul (congruent_mod_N_refl (A := u' (t * L))) (relation_M_transitive (relation_M_symmetric (w.2.2.2.1 _ _ triangular_action_conditions (dvd_mul_left L t))) g)
    rw [mul_one] at this
    exact relation_M_transitive (relation_M_symmetric this) (approx_cong_of_dvd (dvd_mul_left _ _) (e _ triangular_action_conditions))
  obtain ⟨T, e1⟩ := mod_four_characterization c1
  have e2 := relation_M_transitive (relation_M_symmetric ((C'.wf _ _ _ _ m').2.2.2.1 M _ triangular_action_conditions (((dvd_mul_left M q).trans dvd_map).mul_left t))) g'
  obtain ⟨R', g_inverse_lipschitz⟩ := mod_four_characterization (commutativity_of_invertible_product (e _ triangular_action_conditions))
  obtain ⟨R, eventually_property_c_at_top⟩ := mod_four_characterization (l _ triangular_action_conditions)
  generalize v (t * L) = V at e2 eventually_property_c_at_top
  have bounded_height_and_index_main_implication : V * A * u' (t * L) - ((t * L : ℕ) : ℤ) • (R * u' (t * L) + B * R') = B := by
    rw [eventually_property_c_at_top, Matrix.add_mul, Matrix.mul_assoc B, g_inverse_lipschitz, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  generalize R * u' (t * L) + B * R' = Y at bounded_height_and_index_main_implication
  have nonzero_weight_existence_main_implication_chains_2 : c V * α * c (u' (t * L)) - (L : ℚ) • c Y = β := smul_right_injective _ (Nat.cast_ne_zero.2 t0.ne' : (t : ℚ) ≠ 0) (by
    have := congrArg c bounded_height_and_index_main_implication
    rw [closed_under_sub, int_matrix_to_rat_mul_galois_matrix_arithmetic, int_matrix_to_rat_mul_galois_matrix_arithmetic, int_matrix_to_rat_smul, show c A = _ from hA, show c B = _ from hB, Matrix.mul_smul, Matrix.smul_mul, Int.cast_natCast,
      Nat.cast_mul, mul_smul, ← smul_sub] at this
    exact this)
  obtain ⟨a, a', A₀, A₁, f_i_nonzero, f1, rfl⟩ := b.den
  obtain ⟨k, hk⟩ := dvd_map
  have h_weight_2 : c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁))) = β * α' := by
    rw [← nonzero_weight_existence_main_implication_chains_2, e1]
    simp only [int_matrix_to_rat_add, closed_under_sub, int_matrix_to_rat_smul, int_matrix_to_rat_mul_galois_matrix_arithmetic, int_matrix_to_rat_one, f_i_nonzero, f1, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, b.inv.1, hk]
    push_cast
    module
  obtain ⟨γ, g1, g2⟩ := exists_rational_diagonalization d (relation_M_transitive (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl) e2) (by
    rw [h_weight_2]
    exact ⟨fun x => by rw [Matrix.mul_assoc, b.hom.2.1, ← Matrix.mul_assoc, J.1, Matrix.mul_assoc, mulVec_mulVec], fun x hx =>
      Set.mem_of_eq_of_mem (matrix_product_composition_filtered_ring_approximation β α' x) (J.2 _ (b.hom.2.2 x hx))⟩ :
        D'.Hom D' (c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁)))))
  have h1 := b.hom.1.2 y' w.2.1
  obtain ⟨h0, h2, s, s0, hs⟩ := (C'.ex M σ p d z).2 _ _ _ m' g'
  obtain ⟨s', s1, hs'⟩ := ((C'.base M p d).1.sep _ h1 _ h2).2 ⟨γ, g1, ((g2 (integrality_conditions_main α y')).trans (by
    rw [h_weight_2, ← matrix_product_composition_filtered_ring_approximation, Matrix.mul_assoc, b.inv.2, Matrix.mul_one]; rfl)).symm⟩
  exact ⟨h0, h1, s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul]; exact (eq_inv_smul_iff₀ s1).2 (hs'.symm.trans hs)⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.triangular_group_structure
