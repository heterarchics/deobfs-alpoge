import Proofs.transcendence_predicate_chain
import Proofs.algebraic_common_denominator

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
open Matrix Polynomial almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.H Complex
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound transcendental_witness)
variable {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {δ : sq_matrix D.n ℚ}
theorem ramification_property_of_sequence {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) (sp : fast_growing_bounds_algebraic.basis_existence_decomposition.subvariety_rank_equivalence ℱ) (relation_B_unique : fast_growing_bounds_algebraic.basis_existence_decomposition.lie_bound_existence ℱ) (sep : fast_growing_bounds_algebraic.basis_existence_decomposition.uniqueness_via_bilinear_form ℱ) : fast_growing_bounds_algebraic.M.diagonal_matrix_factorization (fast_growing_bounds_algebraic.iterate_99 ℱ) := fun D c 𝔱 R fin2_to_int_embedding => by
  classical
  have b := fin2_to_int_embedding.2.1
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have := fin2_to_int_embedding.1.2.1.1
  obtain ⟨δ₀, ⟨⟨h1, h2, h3⟩, -, s, -⟩, sq, t, P, hP⟩ := sep D 𝔱 c R ⟨fin2_to_int_embedding.1.1, fin2_to_int_embedding.1.2.1⟩ (fin2_to_int_embedding.roundtrip sp).2.2.1 ⟨b.1, fun a =>
    (b.2.1 a).trans (forall₂_congr fun a' _ => by rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero])⟩
  have f₀ := level3_fixes_c b.1.2.2 h3
  have variable_in_iterated_poly_has_degree_one := b.1.1
  have i := mul_nonsing_inv _ h2.isUnit
  have h4 := (property_N D c b.1.1 δ₀⁻¹ (L.parabolic_automorphism_structure.action_preserves_membership h1.1 i) (isUnit_nonsing_inv_det _ h2.isUnit).ne_zero (level3_fixes_c b.1.2.2 fun a m => by
    rw [← h3 a m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec, h3 a m])).1.2.2
  have al : ∀ b ∈ exists_root_at_places δ₀, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (ℱ (ℱ R)) b := fun b m => by
    have e : Polynomial.aeval b δ₀.charpoly = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero δ₀.minpoly_dvd_charpoly (mem_complex_roots_iff_minpoly_root.1 m)
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, eval_charpoly] at e
    obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine (relation_B_unique _ (Fin D.n) (show 65536 ≤ ℱ R by omega) ((Fintype.card_fin _).trans_le (by omega))).2 (δ₀.map (algebraMap ℚ ℂ)) b x
      (fun i j => fast_growing_bounds_algebraic.M.prop_implies_succ (sq i j)) x0 ?_
    rw [sub_mulVec, sub_eq_zero] at e
    rw [← e]; ext; simp [mulVec_diagonal]
  have hN : ∀ p (v : transcendental_witness p), p.Prime → ¬ p ∣ Nat.factorial (ℱ (ℱ (ℱ R))) → ∀ t ∈ exists_root_at_places δ₀ ∪ Finset.image₂ (fun x y => (x - y)⁻¹) (exists_root_at_places δ₀) (exists_root_at_places δ₀), t ∈ v.V :=
    fun p v hp n => have l := not_le.1 (mt hp.dvd_factorial.2 n)
      Finset.forall_mem_union.2 ⟨fun t m => fast_growing_bounds_algebraic.M.ab_apply_lt_bound (fast_growing_bounds_algebraic.M.dense_algebraic_membership (al t m)) hp v, Finset.forall_mem_image₂.2 fun x m y m' =>
        fast_growing_bounds_algebraic.M.ab_apply_lt_bound (fast_growing_bounds_algebraic.M.dense_algebraic_membership (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (isomorphism_property_F.bounded_sub_F (al x m) (al y m')))) hp v⟩
  have := isomorphism_property_F.bounded_factorial_instance (ℱ (ℱ (ℱ R))) le_rfl
  refine ⟨Nat.factorial (ℱ (ℱ (ℱ R))), δ₀, by omega, ⟨Nat.factorial_pos _, h1, δ₀⁻¹, h4, mul_eq_one_comm.1 i, i, fun k l => ⟨fast_growing_bounds_algebraic.M.factorial_times_rational_is_integer (sq k l).up,
    fast_growing_bounds_algebraic.M.factorial_times_rational_is_integer (isomorphism_property_F.matrix_inv sq (mul_eq_one_comm.1 i) ((Fintype.card_fin _).trans_le (by omega)) (by omega) l k).up⟩⟩, f₀,
    fun p v m δ hp n ⟨⟨j, u⟩, double_submodule_via_product, _, triple_product_of_t_minus_one_is_zero⟩ => ⟨level3_fixes_c b.1.2.2 double_submodule_via_product, fun σ E k f q => ?_⟩⟩
  obtain ⟨hS, hD⟩ := Finset.forall_mem_union.1 (hN p v hp n)
  obtain ⟨Q, rfl⟩ := t δ ⟨u.2.1, (isUnit_det_of_right_inverse (right_inv_2 u)).ne_zero, double_submodule_via_product⟩
  have cm : ∀ t ∈ v.V, C t ∈ (mapRingHom v.V.subtype).range := fun t m => ⟨C ⟨t, m⟩, map_C _⟩
  have : ∀ r : ℂ → ℂ, ∃ R : v.V[X], R.map v.V.subtype = Lagrange.interpolate (exists_root_at_places δ₀) id fun b => if r b ∈ v.V then r b else 0 :=
    fun r => show _ ∈ (mapRingHom v.V.subtype).range from Lagrange.interpolate_apply (exists_root_at_places δ₀) id _ ▸ sum_mem fun x m =>
      mul_mem (cm _ (by split_ifs <;> simp [*])) (prod_mem fun y m' => have := Finset.mem_of_mem_erase m'
        mul_mem (cm _ (Finset.forall_mem_image₂.1 hD x m y this)) (sub_mem ⟨X, map_X _⟩ (cm _ (hS y this))))
  choose R hR using fun w : Fin 3 => this fun b => p * aeval b Q / p ^ (2 - w : ℕ)
  have it : ∀ R : v.V[X], v.V.subtype.mapMatrix (aeval k R) * E = E * aeval (le_pow_base_bound δ₀) (R.map v.V.subtype) := fun R => by
    induction R using Polynomial.induction_on with
    | C a => ext; simp [algebraMap_eq_diagonal, diagonal_map, mul_comm]
    | add _ _ a a' => simp only [map_add, Polynomial.map_add, Matrix.add_mul, Matrix.mul_add, a, a']
    | monomial j a h =>
      rw [pow_succ', mul_left_comm, map_mul, map_mul, Polynomial.map_mul, map_mul (aeval (le_pow_base_bound δ₀)), Matrix.mul_assoc, h, map_X, aeval_X, aeval_X,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, q]
      rfl
  refine ⟨of fun a a' => aeval k (R (σ.w a)) a a', show (p : ℂ) • (E * le_pow_base_bound _) = v.V.subtype.mapMatrix (_ * _) * E from mulVec_injective
    (funext ((complex_roots_split_minpoly s).ext (f := mulVecLin _) (f' := mulVecLin _) fun b m z e => funext fun a => ?_))⟩
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e1 : le_pow_base_bound (aeval δ₀ Q) *ᵥ z = _ := aeval_eigenvector_rat e Q
  have e2 := congrFun (congrArg (· *ᵥ z) (it (R (σ.w a)))) a
  simp only [← mulVec_mulVec, aeval_eigenvector_matrix_eigenvalue_integrality (A := le_pow_base_bound δ₀) e, hR, coe_aeval_eq_eval, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    show eval b _ = _ from Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) m] at e2
  rw [mulVecLin_apply, mulVecLin_apply, smul_mulVec, ← mulVec_mulVec, e1, mulVec_smul, map_mul,
    RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  erw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  refine Eq.trans ?_ (congrArg (_ * ·) e2).symm
  by_cases n : (E *ᵥ z) a = 0
  · simp [n]
  obtain ⟨κ, matrix_right_inverse, matrix_left_inverse⟩ := log_base_ratio variable_in_iterated_poly_has_degree_one f (hP ▸ aeval_eigenvector_matrix_eigenvalue_integrality (A := le_pow_base_bound δ₀) e P) n
  have := triple_product_of_t_minus_one_is_zero z κ _ (fun q => n (by rw [q, mulVec_zero]; rfl)) (by
    rw [L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ← matrix_right_inverse, mul_smul, ← aeval_eigenvector_matrix_eigenvalue_integrality (A := le_pow_base_bound δ₀) e P, ← hP]; rfl) e1
  have v0 := (Valuation.pos_iff v.V.valuation).2 p0
  have w := (σ.w a).2
  rw [if_pos ((v.V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_mul, map_pow, this, ← zpow_one_add₀ v0.ne', ← zpow_natCast, ← zpow_sub₀ v0.ne']
    exact zpow_le_one₀ v0 v.lt.le (by omega)))]
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]
  field_simp
end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
