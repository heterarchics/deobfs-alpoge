import Proofs.shimura_period_map
import Proofs.skew_form_symplectic_map

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S
open matrix_quadratic_form_bounds (matrix_over anti_commutes_with_J)
open theta_series_lie_algebra (submodule_of_sub make_tuple low seminorm_axioms is_product_function neighborhood_structure)
variable {n g r : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} {D : theta_structure_torus_fourier_theta_series n} {ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} {K K' : Type} [Field K] [CharZero K] [Field K']
  [CharZero K'] {c c' : K} {a a' : matrix_over g K} {v v' : is_product_function g r K} {S S' : neighborhood_structure r K} {x y : vec_2 n K}

theorem as_sum_smul (x : vec_2 n K) : rank_in_subset ρ K x = ∑ i, x i • map_int_poly_to_rat K (ρ (Pi.single i 1)) := rfl
theorem rho_map_coe_rat (x : vec_2 n ℚ) : rank_in_subset ρ ℚ x = ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact (as_sum_smul x).trans (Finset.sum_congr rfl fun i _ => (ρ.map_smul _ _).symm)
theorem rho_map_commutes_linear_map (φ : K →ₗ[ℚ] ℚ) (x : vec_2 n K) : (rank_in_subset ρ K x).map φ = ρ (φ ∘ x) := by
  rw [← rho_map_coe_rat, as_sum_smul, as_sum_smul]
  exact (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul_rational_matrix_special_eigenspace_transform φ _ _)
theorem rho_map_commutes_ring_hom (f : K →+* K') (x : vec_2 n K) : (rank_in_subset ρ K x).map f = rank_in_subset ρ K' (f ∘ x) := by ext; simp [as_sum_smul, map_int_poly_to_rat, Matrix.sum_apply]
theorem rho_map_rat_cast_eq (x : vec_2 n ℚ) : rank_in_subset ρ K (bounded_of_le K x) = map_int_poly_to_rat K (ρ x) := (rho_map_commutes_ring_hom (Rat.castHom K) x).symm.trans (by rw [rho_map_coe_rat]; rfl)
theorem is_degenerate_iff_all_functionals {G : ℕ} {A : matrix_over G K} : anti_commutes_with_J A ↔ ∀ φ : K →ₗ[ℚ] ℚ, anti_commutes_with_J (A.map φ) := by
  have e : ∀ φ : K →ₗ[ℚ] ℚ, (Aᵀ * J (Fin G) K + J (Fin G) K * A).map φ = (A.map φ)ᵀ * J (Fin G) ℚ + J (Fin G) ℚ * A.map φ := fun φ => by
    rw [Matrix.map_add _ φ.map_add, show J (Fin G) K = map_int_poly_to_rat K (J (Fin G) ℚ) from (map_j_ideal (Rat.castHom K)).symm, map_mul_coe_commute, right_mul_map_phi_commutes]; rfl
  exact ⟨fun h φ => (e φ).symm.trans (by rw [h, Matrix.map_zero _ φ.map_zero]),
    fun h => matrix_eq_of_map_linear_eq fun φ => (e φ).trans ((h φ).trans (Matrix.map_zero _ φ.map_zero).symm)⟩
theorem zero_is_symplectic {G : ℕ} : anti_commutes_with_J (0 : matrix_over G K) := by simp [anti_commutes_with_J]
theorem mk_apply_off_diag (i j) : submodule_of_sub c a v S (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inl i))) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inr j))) = S i j := by simp [submodule_of_sub, theta_series_lie_algebra.fromBlocks_2]
variable (M : seminorm_axioms)
include M
theorem tuple_eq_iff : submodule_of_sub c a v S = submodule_of_sub c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.1
theorem mk_diagonal_entry : theta_series_lie_algebra.submatrix_top_left_sum_type (submodule_of_sub c a v S) = a := ((M g r).1 K c c 0 a a v v S S).2.2.1
theorem tuple_add : submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 K c c' 1 a a' v v' S S').1
theorem mk_zero_x : submodule_of_sub (0 : K) (0 : matrix_over g K) (0 : is_product_function g r K) 0 = 0 := by simpa using tuple_add (c := (0 : K)) (c' := 0) (a := (0 : matrix_over g K)) (a' := 0) (v := (0 : is_product_function g r K)) (v' := 0) (S := 0) (S' := 0) M
theorem tuple_smul (t : K) : t • submodule_of_sub c a v S = submodule_of_sub (t * c) (t • a) (t • v) (t • S) := by
  simpa [mk_zero_x M] using ((M g r).1 K 0 c t 0 a 0 v 0 S).1
theorem mk_neg_x : -submodule_of_sub c a v S = submodule_of_sub (-c) (-a) (-v) (-S) := by simpa using tuple_smul (c := c) (a := a) (v := v) (S := S) M (-1)
namespace rho_structure
variable (P : rho_structure 𝔲 D ρ)
include P
omit M in
theorem rho_map_injective : Function.Injective (rank_in_subset ρ K) := (injective_iff_map_eq_zero _).2 fun x h => vec_eq_of_map_linear_eq_zero fun φ =>
  P.inj (by rw [← rho_map_commutes_linear_map, h, Matrix.map_zero _ φ.map_zero, map_zero])
theorem ex (x : vec_2 n K) : ∃ c a v S, anti_commutes_with_J a ∧ S.IsSymm ∧ rank_in_subset ρ K x = submodule_of_sub c a v S := by
  choose t ht using fun i => ((P.height_range_card _).2 ⟨Pi.single i 1, rfl⟩).2
  refine ⟨-∑ i, x i * t i, ((M g r).2.1 K _ _).1 ⟨is_degenerate_iff_all_functionals.2 fun φ => rho_map_commutes_linear_map φ x ▸ ((P.height_range_card _).2 ⟨_, rfl⟩).1, fun j => ?_⟩⟩
  have : ∀ i, map_int_poly_to_rat K (ρ (Pi.single i 1)) *ᵥ low K g j = (t i : K) • low K g j := fun i => funext fun p => by
    have := congrArg (Rat.cast : ℚ → K) (congrFun (ht i j) p)
    by_cases e : p = .inl (Fin.natAdd g j) <;> simpa [low, map_int_poly_to_rat, e, -Rat.cast_inj] using this
  rw [as_sum_smul, sum_mulVec, neg_neg, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
theorem surj_onto_image (c : K) (h : anti_commutes_with_J a) (v : is_product_function g r K) (h' : S.IsSymm) : ∃ x, rank_in_subset ρ K x = submodule_of_sub c a v S := by
  obtain ⟨p, q⟩ := ((M g r).2.1 K _ c).2 ⟨a, v, S, h, h', rfl⟩
  generalize submodule_of_sub c a v S = A at p q
  obtain ⟨Λ, l⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inj)
  refine ⟨∑ i, ∑ j, A i j • bounded_of_le K (Λ (single i j 1)), matrix_eq_of_map_linear_eq fun φ => ?_⟩
  obtain ⟨x, e⟩ := (P.height_range_card (A.map φ)).1 ⟨is_degenerate_iff_all_functionals.1 p φ, φ (-c), fun j => funext fun i => by
    have := congrArg φ (congrFun (q j) i)
    by_cases e : i = .inl (Fin.natAdd g j) <;> simpa [low, e] using this⟩
  rw [rho_map_commutes_linear_map, ← e, ← show Λ (ρ x) = x from LinearMap.congr_fun l x, e, matrix_eq_sum_single (A.map φ)]
  refine congrArg ρ (funext fun k => ?_)
  simp only [map_sum, Function.comp, Finset.sum_apply, Pi.smul_apply, bounded_of_le, smul_eq_mul, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, ← mul_one (φ _), ← smul_eq_mul (φ _), ← smul_single, map_smul]; simp [mul_comm]
omit M in
theorem rho_ad_bracket_antisymmetry (x y : vec_2 n K) : rank_in_subset ρ K (ad D.L K x *ᵥ y) = rank_in_subset ρ K x * rank_in_subset ρ K y - rank_in_subset ρ K y * rank_in_subset ρ K x := by
  have : ∀ u, rank_in_subset ρ K (ad D.L K (bounded_of_le K u) *ᵥ y) = rank_in_subset ρ K (bounded_of_le K u) * rank_in_subset ρ K y - rank_in_subset ρ K y * rank_in_subset ρ K (bounded_of_le K u) := fun u =>
    matrix_eq_of_map_linear_eq fun φ => by
      rw [rho_map_commutes_linear_map, Matrix.map_sub _ φ.map_sub, rho_map_rat_cast_eq, map_mul_coe_commute, right_mul_map_phi_commutes, rho_map_commutes_linear_map, ← P.commutator_x, ← map_mulVec_rational_matrix]
      exact congrArg (fun A => ρ (φ ∘ (A *ᵥ y))) (map_ad_map (Rat.castHom K) u).symm
  rw [show x = ∑ i, x i • bounded_of_le K (Pi.single i 1) from funext fun j => by simp [bounded_of_le, Pi.single_apply, apply_ite (Rat.cast : ℚ → K)]]
  simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, sum_mulVec, smul_mulVec, map_sum, map_smul, this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
theorem closure_transfer_across_spans (e : rank_in_subset ρ K x = submodule_of_sub c a v S) : anti_commutes_with_J a ∧ S.IsSymm := by
  obtain ⟨_, _, _, _, p, q, e'⟩ := P.ex M x
  obtain ⟨-, rfl, -, rfl⟩ := (tuple_eq_iff M).1 (e.symm.trans e')
  exact ⟨p, q⟩
theorem rho_ad_bracket_decomposition_formula (e : rank_in_subset ρ K x = submodule_of_sub c a v S) (e' : rank_in_subset ρ K y = submodule_of_sub c' a' v' S') : rank_in_subset ρ K (ad D.L K x *ᵥ y) =
    submodule_of_sub 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (make_tuple v v' + (2 * c') • S - (2 * c) • S') := by
  rw [P.rho_ad_bracket_antisymmetry, e, e', ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.2.2.2 (P.closure_transfer_across_spans M e).1 (P.closure_transfer_across_spans M e').1]
theorem scaled_matrix_entry : rank_in_subset ρ K (bounded_of_le K D.w) = submodule_of_sub (-1) 0 0 0 := by
  rw [rho_map_rat_cast_eq, P.w, theta_series_lie_algebra.central_element, mk_neg_x M]
  exact (map_ring_hom_special_eigenspace_transform_2 (Rat.castHom K) _ _ _ _).trans (by simp)
theorem lift_zero_mem {k : ℕ} (e : rank_in_subset ρ K x = submodule_of_sub c a v S) :
    x ∈ G D K k ↔ (r = 0 ∨ 0 = k * c) ∧ 0 = (k : K) • a ∧ v = (k : K) • v ∧ (2 : K) • S = (k : K) • S := by
  rw [group_G_membership, ← P.rho_map_injective.eq_iff, W, P.rho_ad_bracket_decomposition_formula M (P.scaled_matrix_entry M) e, map_smul, e, tuple_smul M, tuple_eq_iff M]; simp [make_tuple]
theorem g_at_base : x ∈ G D K 0 ↔ ∃ c a, rank_in_subset ρ K x = submodule_of_sub c a 0 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨rfl, rfl⟩ : v = 0 ∧ S = 0 := by simpa using (P.lift_zero_mem M e).1 h
    exact ⟨c, a, e⟩,
  fun ⟨_, _, e⟩ => (P.lift_zero_mem M e).2 (by simp)⟩
theorem submatrix_is_type_A : x ∈ G D K 1 ↔ ∃ v, rank_in_subset ρ K x = submodule_of_sub 0 0 v 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    exact ⟨v, e.trans ((tuple_eq_iff M).2 (by simpa [two_smul, eq_comm] using (P.lift_zero_mem M e).1 h))⟩,
  fun ⟨_, e⟩ => (P.lift_zero_mem M e).2 (by simp)⟩
theorem pair_with_shift : x ∈ G D K 2 ↔ ∃ S, rank_in_subset ρ K x = submodule_of_sub 0 0 0 S := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨p, q, t, -⟩ := (P.lift_zero_mem M e).1 h
    exact ⟨S, e.trans ((tuple_eq_iff M).2 ⟨by simpa using p, by simpa using q.symm, by simpa [two_smul] using t, rfl⟩)⟩,
  fun ⟨_, e⟩ => (P.lift_zero_mem M e).2 (by simp)⟩
end rho_structure
theorem quarter_min : theta_functoriality := fun _ _ _ _ _ _ P _ _ _ => ⟨P.rho_map_injective, fun _ => ⟨fun ⟨x, e⟩ => e ▸ P.ex M x, fun ⟨c, _, v, _, p, q, e⟩ => e ▸ P.surj_onto_image M c p v q⟩,
  P.rho_ad_bracket_antisymmetry, fun _ => P.g_at_base M, fun _ => P.submatrix_is_type_A M, fun _ => P.pair_with_shift M⟩
end automorphic_transfer_framework.analytic_matrix_symplectic
