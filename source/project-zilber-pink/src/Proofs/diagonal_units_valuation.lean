import Proofs.valuation_height_bound_2
import Proofs.unit_separated_ring

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
open Matrix filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)

section parameter_conditions
variable {W K : Type} [CommRing W] [Field K] {n : ℕ} {ι : W →+* K} {σ₀ : W →+* W} {σ : K →+* K} {π z : K} {Δ γ : decision_tree_structure n W} {μ η : (decision_tree_structure n K)ˣ}
variable (n K) in
def bounded_degree_ideal_bounds : Subgroup (decision_tree_structure n K)ˣ where
  carrier := {g | ∃ d, g.1 = diagonal d}
  one_mem' := ⟨_, rfl⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [Units.val_mul, a, b, diagonal_mul_diagonal]⟩
  inv_mem' := fun ⟨_, a⟩ => ⟨_, by rw [coe_units_inv, a, inv_diagonal]⟩
theorem diagonal_subgroup_stable_under_sigma (x) (h : x ∈ bounded_degree_ideal_bounds K n) : units_map_matrix σ x ∈ bounded_degree_ideal_bounds K n := let ⟨_, a⟩ := h; ⟨_, by rw [units_map_matrix_coe, a, diagonal_map (map_zero σ)]⟩
theorem over_implies (ϖ : Kˣ) {w : ℤ} (h : |w| ≤ 1) : ϖ.1 ^ (1 - w).toNat = ϖ.1 * (ϖ ^ (-w)).1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 h).2), sub_eq_add_neg, _root_.zpow_one_add, Units.val_mul]
theorem conjugation_simplification_valuation_matrix_and_height_bound {h x : (decision_tree_structure n K)ˣ} {b : decision_tree_structure n K} (e : h.1⁻¹ * b * h.1.map σ = x.1) : (h * x * (units_map_matrix σ h)⁻¹).1 = b := by
  rw [Units.val_mul, Units.val_mul, ← e, ← units_map_matrix_coe, ← coe_units_inv, mul_assoc, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
theorem equivalence_of_matrix_equations (hμ : Δ.map ι = π • μ⁻¹.1) (p0 : π ≠ 0) (b h : (decision_tree_structure n K)ˣ) (g : (decision_tree_structure n W)ˣ) :
    b.1 * h.1.map σ * (Δ * g.1).map ι = π • h.1 ↔ h⁻¹ * b * units_map_matrix σ h = (units_map_matrix ι g)⁻¹ * μ := by
  rw [Matrix.map_mul, hμ, smul_mul_assoc, mul_smul_comm, (smul_right_injective _ p0).eq_iff, ← units_map_matrix_coe, ← units_map_matrix_coe, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, Units.val_inj, mul_assoc h⁻¹, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, _root_.mul_inv_rev, inv_inv]
theorem commute_under_fixed_vector (hι : Function.Injective ι) (hσ : σ.comp ι = ι.comp σ₀) (hμ : Δ.map ι = π • μ⁻¹.1) (hγ : γ.map ι = z • η⁻¹.1) (hz : σ z = z)
    {g g' : (decision_tree_structure n W)ˣ} (E : η⁻¹ * ((units_map_matrix ι g)⁻¹ * μ) * units_map_matrix σ η = (units_map_matrix ι g')⁻¹ * μ) : Δ * g'.1 * γ = γ.map σ₀ * (Δ * g.1) :=
  Matrix.map_injective hι (by
    simp only [Matrix.map_mul, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds hσ, hμ, hγ, map_sum_smul_commutes, hz, smul_mul_assoc, mul_smul_comm, smul_comm z π]
    exact congrArg (fun x : (decision_tree_structure n K)ˣ => π • z • x.1) (show μ⁻¹ * units_map_matrix ι g' * η⁻¹ = units_map_matrix σ η⁻¹ * (μ⁻¹ * units_map_matrix ι g) by
      rw [← inv_inv (units_map_matrix ι g'), ← _root_.mul_inv_rev, ← E, map_inv]; group))
theorem ring_equiv_map_roundtrip (τ : K ≃+* K) (x : (decision_tree_structure n K)ˣ) : units_map_matrix τ.toRingHom (units_map_matrix τ.symm.toRingHom x) = x :=
  Units.ext (Matrix.ext fun _ _ => τ.apply_symm_apply _)
end parameter_conditions

variable {n l p N : ℕ} {H : graded_structure n l} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' : Type} [CommRing R] [CommRing R'] {A : Subring R} {A' : Subring R'}
theorem G_map_ring_hom (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : ∀ a ∈ A, φ a ∈ A') {g : sq_matrix n R} (hg : g ∈ algebraic_group_decomposition.G H Λ A) : g.map φ ∈ algebraic_group_decomposition.G H Λ A' :=
  (sup_le (algebraic_group_decomposition.t_upper_bound fun ν u a b => Submonoid.mem_comap.2 (by
      rw [algebraic_group_decomposition.phi_map_matrix_commutes]; exact algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T ν (h _ a) (h _ b))))
    (algebraic_group_decomposition.upper_monotone_in_level fun i a b c d => Submonoid.mem_comap.2 (by rw [algebraic_group_decomposition.map_x_component φ h2]; exact algebraic_group_decomposition.root_elem_in_group_G a b (h _ d))) :
      _ ≤ (algebraic_group_decomposition.G H Λ A').comap φ.mapMatrix) hg
theorem G_is_in_domain (γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H R) {g : sq_matrix n R} (hg : g ∈ algebraic_group_decomposition.G H Λ A) : weight_condition_and_lattice_diff H Λ g :=
  ⟨γ.G_is_in_domain hg, fun i j e => by_contra fun z => e ((γ.group_G_le_weight_submonoid hg).2 i j z)⟩
theorem G_map_subring_top {φ : R →+* R'} (hφ : Function.Injective φ) (γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H R) (h : ∀ a ∈ A', ∃ b, φ b = a) {g : (sq_matrix n R')ˣ}
    (hg : g.1 ∈ algebraic_group_decomposition.G H Λ A') : ∃ k : (sq_matrix n R)ˣ, weight_condition_and_lattice_diff H Λ k.1 ∧ units_map_matrix φ k = g := by
  have : algebraic_group_decomposition.G H Λ A' ≤ (algebraic_group_decomposition.G H Λ ⊤).map φ.mapMatrix := sup_le (algebraic_group_decomposition.t_upper_bound fun ν u a b => by
    obtain ⟨x, hx⟩ := h _ a
    obtain ⟨y, hy⟩ := h _ b
    exact ⟨H.nat_poly_bound_growth_bound_predicates ν (Units.mkOfMulEqOne x y (hφ (by rw [map_mul, hx, hy, map_one, u.mul_inv]))), algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T ν trivial trivial),
      (algebraic_group_decomposition.phi_map_matrix_commutes φ ν _).trans (congrArg _ (Units.ext hx))⟩) (algebraic_group_decomposition.upper_monotone_in_level fun i a b c d => by
    obtain ⟨x, rfl⟩ := h _ d
    exact ⟨_, algebraic_group_decomposition.root_elem_in_group_G a b trivial, algebraic_group_decomposition.map_x_component φ γ.two i x⟩)
  obtain ⟨k, a, e⟩ := this hg
  obtain ⟨k, rfl⟩ := (γ.G_is_in_domain a).1
  exact ⟨k, G_is_in_domain γ a, Units.ext e⟩
variable (Λ A) in
def g_subgroup_of_units (γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H R) : Subgroup (sq_matrix n R)ˣ where
  carrier := {g | g.1 ∈ algebraic_group_decomposition.G H Λ A}
  one_mem' := (algebraic_group_decomposition.G H Λ A).one_mem
  mul_mem' := (algebraic_group_decomposition.G H Λ A).mul_mem
  inv_mem' := fun h => let ⟨_, a, b, _⟩ := γ.G_has_inverses h; Eq.mpr (congrArg (· ∈ algebraic_group_decomposition.G H Λ A) (Units.inv_eq_of_mul_eq_one_right b)) a
variable (H) in
def torus_element (ν : Fin l → ℤ) (u : Rˣ) : (sq_matrix n R)ˣ :=
  ⟨H.nat_poly_bound_growth_bound_predicates ν u, H.nat_poly_bound_growth_bound_predicates (-ν) u, by rw [algebraic_group_decomposition.add_apply_2]; simp [graded_structure.nat_poly_bound_growth_bound_predicates], by rw [algebraic_group_decomposition.add_apply_2]; simp [graded_structure.nat_poly_bound_growth_bound_predicates]⟩
theorem torus_element_additive (ν μ) (u : Rˣ) : torus_element H (ν + μ) u = torus_element H ν u * torus_element H μ u := Units.ext (algebraic_group_decomposition.add_apply_2 ν μ u).symm
theorem torus_element_commutes_with_ring_map (φ : R →+* R') (ν) (u : Rˣ) : units_map_matrix φ (torus_element H ν u) = torus_element H ν (Units.map φ u) := Units.ext (algebraic_group_decomposition.phi_map_matrix_commutes φ ν u)
theorem down_lemma {φ : R →+* R'} (hφ : Function.Injective φ) (k : IsUnit (transpose_relation H.L R).det) {η : (sq_matrix n R')ˣ} (a : weight_condition_and_lattice_diff H Λ η.1) {γ' : sq_matrix n R}
    (e' : γ'.map φ = (p : R') ^ N • η.1) : ∃ γ : sq_matrix n R, γ.map φ = (p : R') ^ N • η⁻¹.1 ∧ p_adic_field_data p H Λ N γ := by
  obtain ⟨γ, e⟩ : ∃ γ : sq_matrix n R, γ.map φ = (p : R') ^ N • η⁻¹.1 := ⟨(transpose_relation H.L R)⁻¹ * (γ'ᵀ * transpose_relation H.L R), by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, e', ring_hom_map_identity_matrix, transpose_smul, smul_mul_assoc, transpose_times_L_equals_L_times_inverse a, mul_smul_comm, ← mul_assoc,
      ← ring_hom_map_identity_matrix φ, ← Matrix.map_mul, nonsing_inv_mul _ k, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul, coe_units_inv]⟩
  have b := action_inverse_id a
  rw [← coe_units_inv] at b
  refine ⟨γ, e, fun x => Matrix.map_injective hφ ?_, ⟨γ', Matrix.map_injective hφ ?_⟩, fun i j z => b.2 i j fun t => z (hφ ?_)⟩
  · simp only [map_sum_smul_commutes, Matrix.map_mul, ← map_ad_map, ← phi_mul_vec_compat, e, smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc, mul_smul_comm, b.1.2, map_pow, map_natCast]
  · simp only [map_sum_smul_commutes, Matrix.map_mul, e, e', smul_mul_smul_comm, Units.inv_mul, map_pow, map_natCast, two_mul, pow_add, map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [map_zero, ← map_apply (f := φ), e, Matrix.smul_apply, t, smul_zero]
theorem sigma_mem_W_iff (e : Loc p) (a : e.K) : e.σ a ∈ e.W ↔ a ∈ e.W :=
  (e.valuation_power_set_bound _).trans ((iff_of_eq (congrArg (· ≤ 1) ((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1))).trans (e.valuation_power_set_bound _).symm)
theorem diagonal_matrix_identity (e : Loc p) : (weight_condition_commute_frobenius p e.H e.μ e.W).map e.W.subtype = (p : e.K) • (torus_element e.H e.μ e.ϖ)⁻¹.1 := by
  rw [map_weight_support_and_adic_conditions_4, weight_condition_commute_frobenius, ← e.hϖ]
  refine (congrArg diagonal (funext fun i => ?_)).trans (diagonal_smul _ _)
  rw [over_implies _ (wt_mu_dot_product_bound e.toapprox_condition_A i), ← dotProduct_neg]; rfl
theorem ring_hom_fixes_element (e : Loc p) (ν) : units_map_matrix e.σ.toRingHom (torus_element e.H ν e.ϖ) = torus_element e.H ν e.ϖ :=
  (torus_element_commutes_with_ring_map _ ν _).trans (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
