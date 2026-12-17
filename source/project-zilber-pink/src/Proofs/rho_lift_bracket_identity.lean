import Proofs.automorphic_transfer_hypotheses_2
import Proofs.complexify_linear_map
import Proofs.block_diagonal_reindex
import Proofs.lie_algebra_bilinear_form

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.main_rank_bound
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S automorphic_transfer_framework.L automorphic_transfer_framework.complexification_eigenspace_projection augmented_filter_structure theta_series_lie_algebra.LT.block_matrix_bilinear
open transfer_structure_congruence.subspace_data_structure (vec_concat block_diag_add_function_class_preservation_and_block_diagonal_maps pairing_commutes_with_scalar_mul sum_embedding_map_commutes sum_embedding_injective block_diag_zero block_diag_mul_vec)
open matrix_quadratic_form_bounds (triplet_structure matrix_over)
open theta_series_lie_algebra (submodule_of_sub submatrix_top_left_sum_type is_block_upper_triangular map_finset_sum_matrix combine_integrals)
open theta_series_lie_algebra.axiom_dimension_formula (add_add_lie_algebra_decomposition sub_sub_2 smul_lie_algebra_decomposition block_diag_pred_iff block_diag_low_eigenvalue_split block_diag_injective_lie_algebra_decomposition)
open Sum (inl inr)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem group_hom_ext_on_dense {M S : Type} [SetLike S M] {s : S} {x y : M} (h : x = y) (m : y ∈ s) : x ∈ s := h ▸ m
theorem image_membership_annihilator_equiv {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ theta_series_lie_algebra.span_rational_set ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  let ε := Fintype.equivFin ι
  have k : ∀ {R : Type} (x : ι → R), (x ∘ ε.symm) ∘ ε = x := fun x => funext fun i => congrArg x (ε.symm_apply_apply i)
  have := span_rational_characterization (U := U.comap (LinearMap.funLeft ℚ ℚ ε)) (y := y ∘ ε.symm)
  refine ⟨fun h φ => group_hom_ext_on_dense (k (φ ∘ y)).symm (this.1 ?_ φ), fun h => group_hom_ext_on_dense (k y).symm ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε.symm))).2 ?_ h
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε.symm, (group_hom_ext_on_dense (s := U) (k x) u :), rfl⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε))).2 ?_
      (this.2 fun φ => (group_hom_ext_on_dense (k (φ ∘ y)) (h φ) :))
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε, u, rfl⟩

variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ ν : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
  {P : Matrix (Fin B.transfer_structure_transfer_structure_and_integral_closure.n) (Fin n) ℚ} {E₂ : data_bundle_almost_complex_lattice_automorphic} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n}
def point_satisfies_conditions : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] matrix_over ((g + g) + (r + r)) ℚ where
  toFun x := map_finset_sum_matrix (e.ρ (x ∘ inl)) (e.ρ (x ∘ inr))
  map_add' x y := by rw [add_add_lie_algebra_decomposition, ← map_add, ← map_add]; rfl
  map_smul' c x := by rw [smul_lie_algebra_decomposition, ← map_smul, ← map_smul]; rfl
variable (P e₂) in
def rho_lift_mul : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] vec_2 E₂.n ℚ where
  toFun x := vec_concat e₂ (H e P *ᵥ x ∘ inl) (H e P *ᵥ x ∘ inr)
  map_add' x y := by rw [block_diag_add_function_class_preservation_and_block_diagonal_maps, ← mulVec_add, ← mulVec_add]; rfl
  map_smul' c x := by rw [pairing_commutes_with_scalar_mul, ← mulVec_smul, ← mulVec_smul]; rfl
variable (D) in
abbrev k_leq_R_bound (x y : Fin n ⊕ Fin n → ℚ) : Fin n ⊕ Fin n → ℚ :=
  Sum.elim (ad D.L ℚ (x ∘ inl) *ᵥ y ∘ inl) (ad D.L ℚ (x ∘ inr) *ᵥ y ∘ inr)
theorem rho_bracket_identity (x y : Fin n ⊕ Fin n → ℚ) : point_satisfies_conditions e (k_leq_R_bound D x y) = ⁅point_satisfies_conditions e x, point_satisfies_conditions e y⁆ :=
  (congrArg₂ map_finset_sum_matrix ((e.commutator_x _).2.2 _) ((e.commutator_x _).2.2 _)).trans (by rw [← sub_sub_2, ← blockDiag_mul_block_matrix_bilinear, ← blockDiag_mul_block_matrix_bilinear]; rfl)

variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem exists_functional_vanishing : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ affine_set D μ₀, e.α *ᵥ (φ ∘ μ) = 0 ∧ ∃ v S, e.ρ (φ ∘ μ) = submodule_of_sub (-1) 0 v S := by
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ₗ LinearMap.mulLeft ℚ (2 * I), fun μ m => show e.α *ᵥ (φ ∘ ((2 * I) • μ)) = 0 ∧ ∃ v S, e.ρ (φ ∘ ((2 * I) • μ)) = _ from ?_⟩
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := (e.pt μ _).1 ⟨m, rfl⟩
  constructor
  · rw [← map_mulVec_rational_matrix, mulVec_smul, mul_smul, show I • map_int_poly_to_rat ℂ e.α *ᵥ μ = _ from matrix_right_inverse.symm]
    exact funext fun i => by simp [φ, unit_conjugate]
  · rw [← complexify_map_composition, map_smul, show (2 * I) • cast_to_complex e.ρ μ = _ from matrix_left_inverse.symm, (a.l.complex_conjugation_axioms_2 g r _ k.1).2.2.1, map_commutes_with_congruence_construction]
    refine ⟨_, _, congrFun₂ (congrArg₂ submodule_of_sub ?_ (Matrix.ext fun i j => by simp [φ, theta_series_lie_algebra.real_cast_bound_at_level])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem M_of {w d x y z : vec_2 n ℚ} {c : ℚ} (w_of_WEx_identity : e.α *ᵥ w = 0) (W_cubed_zero : ∃ v S, e.ρ w = submodule_of_sub (-1) 0 v S) (q : ∃ v S, e.ρ d = submodule_of_sub c 0 v S)
    (hx : x = d + c • w) (hy : y = x + (-1 : ℚ) • ad D.L ℚ w *ᵥ x) (hz : z = y + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ y) :
    e.ρ z = 0 ∧ e.α *ᵥ z = e.α *ᵥ d := by
  obtain ⟨v₀, S₀, W_cubed_zero⟩ := W_cubed_zero
  obtain ⟨v, S, q⟩ := q
  have M := (a.l.seminorm_axioms_2 g r).1 ℚ
  have st : ∀ (t : ℚ) x v S, e.ρ x = submodule_of_sub 0 0 v S →
      e.ρ (x + t • ad D.L ℚ w *ᵥ x) = submodule_of_sub 0 0 (v + t • v) (S + t • (theta_series_lie_algebra.make_tuple v₀ v + (2 : ℚ) • S)) := fun t x v S q => by
    rw [map_add, map_smul, (e.commutator_x w).2.2, q, W_cubed_zero, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [matrix_quadratic_form_bounds.anti_commutes_with_J]) (by simp [matrix_quadratic_form_bounds.anti_commutes_with_J]),
      (M _ _ _ _ _ _ _ _ _).1]; simp
  have := st (-2⁻¹) y _ _ (hy ▸ st (-1) x (v + c • v₀) (S + c • S₀) (by
    rw [hx, map_add, map_smul, q, W_cubed_zero, (M _ _ _ _ _ _ _ _ _).1]; simp))
  refine ⟨hz ▸ this.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    simp only [hz, hy, hx, mulVec_add e.α, mulVec_smul e.α, scaled_commutator_identity, w_of_WEx_identity, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show theta_series_lie_algebra.make_tuple v₀ 0 = 0 by simp [theta_series_lie_algebra.make_tuple], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
omit e in
theorem exists_preimage_under_map (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {T : triplet_structure (g + r)} (h : T ∈ theta_series_lie_algebra.extended_siegel_domain g r) {A} (u : A ∈ theta_series_lie_algebra.pair_well_formed g 𝔲) :
    ∃ Z ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T, ∃ φ : ℂ →ₗ[ℚ] ℚ, (theta_series_lie_algebra.to_onnf_abbrev Z - theta_series_lie_algebra.to_onnf_abbrev T).map φ = A := by
  have M := a.l.seminorm_axioms_2 g r
  obtain ⟨S, s, rfl⟩ := (M.2.2.1 𝔲 A).1 u
  obtain ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, -⟩ := (a.l.orbit_decomposition_axioms_2 g r).2.1 _ h.2 (theta_series_lie_algebra.abs_ev T) (theta_series_lie_algebra.at_5 T + map_int_poly_to_rat ℂ S)
    (((a.l.orbit_decomposition_axioms_2 g r).1 T h).2.1.add ((witt_trunc_lift S s).map _))
  generalize theta_series_lie_algebra.scaled_y0 _ _ _ = Z at integer_matrix_one total_scale power_p_minus_one_in_closure four_vector_interleave
  replace total_scale : theta_series_lie_algebra.delta_i Z = theta_series_lie_algebra.delta_i T := total_scale
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, (theta_series_lie_algebra.to_onnf_abbrev Z - theta_series_lie_algebra.to_onnf_abbrev T).map φ = submodule_of_sub 0 0 0 (φ (2 * I) • S) := fun φ => by
    rw [(a.l.complex_conjugation_axioms_2 g r _ integer_matrix_one).2.2.1, (a.l.complex_conjugation_axioms_2 g r _ h).2.2.1, total_scale, power_p_minus_one_in_closure, four_vector_interleave, sub_eq_add_neg (submodule_of_sub _ _ _ _), ← neg_one_smul ℂ (submodule_of_sub _ _ _ _),
      (M.1 ℂ _ _ _ _ _ _ _ _ _).1, map_commutes_with_congruence_construction, ← map_smul_rational_matrix_special_eigenspace_transform]
    simp only [neg_mul, one_mul, neg_smul, one_smul, add_neg_cancel, map_zero, Matrix.map_zero _ φ.map_zero]
    congr 2
    module
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one ℚ (show (2 * I : ℂ) ≠ 0 by simp)
  exact ⟨Z, ⟨integer_matrix_one, theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.2 fun φ => (M.2.2.1 𝔲 _).2 ⟨_, 𝔲.smul_mem _ s, k φ⟩⟩, φ, by rw [k, f, one_smul]⟩
omit e in
theorem tau_difference_formula {T T' Z Z' : triplet_structure (g + r)} (h : combine_integrals T T' ∈ theta_series_lie_algebra.extended_siegel_domain _ _) (h' : combine_integrals Z Z' ∈ theta_series_lie_algebra.extended_siegel_domain _ _) (φ : ℂ →ₗ[ℚ] ℚ) :
    (theta_series_lie_algebra.to_onnf_abbrev (combine_integrals Z Z') - theta_series_lie_algebra.to_onnf_abbrev (combine_integrals T T')).map φ = map_finset_sum_matrix ((theta_series_lie_algebra.to_onnf_abbrev Z - theta_series_lie_algebra.to_onnf_abbrev T).map φ) ((theta_series_lie_algebra.to_onnf_abbrev Z' - theta_series_lie_algebra.to_onnf_abbrev T').map φ) := by
  rw [pairing_additivity a.l.complex_conjugation_axioms_2 _ _ h, pairing_additivity a.l.complex_conjugation_axioms_2 _ _ h', sub_sub_2, blockDiag_map_block_matrix_bilinear _ φ.map_zero]

variable (p : ∀ x, B.ρ (P *ᵥ x) = submatrix_top_left_sum_type (e.ρ x))
include p
theorem lift_concat {x y t w : vec_2 n ℚ} {c : ℚ} (w_of_WEx_identity : e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = submodule_of_sub (-1) 0 v S) (h : e.ρ x = e.ρ t)
    (k : H e P *ᵥ y = H e P *ᵥ t) (l : ∀ j, e.ρ (x - y) *ᵥ theta_series_lie_algebra.low ℚ g j = c • theta_series_lie_algebra.low ℚ g j) {x₁ x₂ x₃} (h₁ : x₁ = x - y + -c • w)
    (h₂ : x₂ = x₁ + (-1 : ℚ) • ad D.L ℚ w *ᵥ x₁) (h₃ : x₃ = x₂ + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ x₂) : t = x - x₃ := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := (H_kernel_characterization e (R := ℚ) (x := y - t)).1 ((mulVec_sub _ _ _).trans (sub_eq_zero.2 k))
  rw [matrix_map_rat_cast_rat, mulVec_sub, sub_eq_zero] at matrix_right_inverse matrix_left_inverse
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.seminorm_axioms_2 g r).2.1 ℚ _ (-c)).1 ⟨(e.commutator_x (x - y)).1.1, by simpa only [neg_neg] using l⟩
  obtain rfl : b = 0 := (of_eq_b a (-c) b v S).symm.trans (by rw [← q, ← p, mulVec_sub, matrix_right_inverse, map_sub, p, p, h, sub_self])
  obtain ⟨s1, s2⟩ := M_of e a w_of_WEx_identity.1 w_of_WEx_identity.2 ⟨v, S, q⟩ h₁ h₂ h₃
  exact sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, map_sub, s1, h, sub_zero, sub_self])
    (by rw [mulVec_sub, mulVec_sub, s2, mulVec_sub, matrix_left_inverse, sub_sub_cancel, sub_self]))
variable (q : transfer_structure_congruence.is_product_embedding (E := E₂) e₂)
include q
theorem rho_lift_bracket_product (x y : Fin n ⊕ Fin n → ℚ) : rho_lift_mul e P e₂ (k_leq_R_bound D x y) = ad E₂.L ℚ (rho_lift_mul e P e₂ x) *ᵥ rho_lift_mul e P e₂ y :=
  have h : ∀ x y, H e P *ᵥ ad D.L ℚ x *ᵥ y = ad B.E.L ℚ (H e P *ᵥ x) *ᵥ H e P *ᵥ y := fun x y => by
    rw [mulVec_mulVec, ad_D_commutes_with_H_over_Q e a p, mulVec_mulVec]
  (congrArg₂ (vec_concat e₂) (h _ _) (h _ _)).trans ((congrArg (· *ᵥ _) (q.1 ℚ _ _)).trans (block_diag_mul_vec _ _ (_, _))).symm
theorem iterate_R_ge_two {𝔥} {G : nat_le_mul_class E₂.n} (m : μ ∈ affine_set D μ₀) (m' : ν ∈ affine_set D μ₀) : paired_relation_structure B B e₂ 𝔥 G (e.σ μ) (e.σ ν) ↔ (∀ A ∈ 𝔥, is_block_upper_triangular A) ∧
    E₂.Sub G ∧ ∀ φ : ℂ →ₗ[ℚ] ℚ, point_satisfies_conditions e (φ ∘ Sum.elim μ ν) ∈ 𝔥 ∧ rho_lift_mul e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := sigma_mu_properties_complexification_eigenspace_projection e a p m
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ := sigma_mu_properties_complexification_eigenspace_projection e a p m'
  have b := ((a.l.pair_product_compat g r g r).1 _ _).1.2 ⟨k.1, l.1⟩
  have h1 : theta_series_lie_algebra.to_onnf_abbrev (combine_integrals (e.σ μ).1 (e.σ ν).1) ∈ theta_series_lie_algebra.cons_bit 𝔥 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, point_satisfies_conditions e (φ ∘ Sum.elim μ ν) ∈ 𝔥 := by
    rw [pairing_additivity a.l.complex_conjugation_axioms_2 _ _ b, matrix_right_inverse, l1, ← smul_lie_algebra_decomposition, Submodule.smul_mem_iff _ (by simp)]
    exact theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.trans (forall_congr' fun φ => by rw [blockDiag_map_block_matrix_bilinear _ φ.map_zero, complexify_map_composition, complexify_map_composition]; rfl)
  have h2 : transfer_structure_congruence.probability_x e₂ (B.shifted_value (e.σ μ)) (B.shifted_value (e.σ ν)) ∈ real_span_lie G ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, rho_lift_mul e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
    rw [← LT.A.maps_into_submodule, show unit_conjugate (transfer_structure_congruence.probability_x e₂ _ _) = vec_concat e₂ (unit_conjugate _) (unit_conjugate _) from sum_embedding_map_commutes _ _ ofReal, matrix_left_inverse, choice_q_H_pi_bound, ← pairing_commutes_with_scalar_mul,
      Submodule.smul_mem_iff _ I_ne_zero, lie_algebra_galois_descent]
    exact forall_congr' fun φ => by rw [show φ ∘ vec_concat e₂ _ _ = vec_concat e₂ (φ ∘ _) (φ ∘ _) from sum_embedding_map_commutes _ _ φ, map_mulVec_rational_matrix, map_mulVec_rational_matrix]; rfl
  have x : ∀ z ∈ B.X r, B.shifted_value z ∈ B.E.X := fun z k => (B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨b, h.1, h1.2 fun φ => (h.2.2 φ).1⟩,
    (q.2.1 _ _).2 ⟨x _ k, x _ l⟩, h.2.1, h2.2 fun φ => (h.2.2 φ).2⟩⟩

theorem one_2 {G} (m : μ ∈ affine_set D μ₀) (t : structure_main_conditions D G) (ne : (box_sum_over_finite_set D μ₀ μ G).Nonempty) :
    ∃ 𝔥 G₂, truncation_cone_approximation 𝔲 𝔥 ∧ {z | paired_relation_structure B B e₂ 𝔥 G₂ (e.σ μ) z} = e.σ '' box_sum_over_finite_set D μ₀ μ G := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 (g + g) (r + r)).2.1
  have M := (a.l.pair_product_compat g r g r).1
  let 𝔨 : matrix_quadratic_form_bounds.Lie ((g + g) + (r + r)) := { G.map (point_satisfies_conditions e) with
    lie_mem' := by
      rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
      exact ⟨_, t.1 x u y v, rho_bracket_identity e x y⟩ }
  have pa : ∀ A ∈ 𝔨 ⊓ 𝔭, is_block_upper_triangular A := fun A u => (p1 A).1 u.2
  have pp : ∀ ν ∈ affine_set D μ₀, ∀ φ : ℂ →ₗ[ℚ] ℚ, point_satisfies_conditions e (φ ∘ Sum.elim μ ν) ∈ 𝔭 := fun ν m' φ => by
    have k := (sigma_mu_properties_complexification_eigenspace_projection e a p m).1
    have l := (sigma_mu_properties_complexification_eigenspace_projection e a p m').1
    exact (((iterate_R_ge_two e a p q (G := ⊤) m m').1 ⟨(p2 _ ((M _ _).1.2 ⟨k.1, l.1⟩)).1, (q.2.1 _ _).2
      ⟨(B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.mapsTo k.1.2, k.2⟩, (B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.mapsTo l.1.2, l.2⟩⟩,
      fun _ _ _ _ => trivial, mem_real_span_top⟩).2.2 φ).1
  refine ⟨𝔨 ⊓ 𝔭, (G ⊓ 𝔭.toSubmodule.comap (point_satisfies_conditions e)).map (rho_lift_mul e P e₂), fun T T' h Z u Z' u' => ?_, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
  · have b := (M _ _).1.2 ⟨u.1, u'.1⟩
    refine ⟨b, pa, (Submodule.sub_mem_iff_left _ h.2.2).1 (theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.2 fun φ =>
      ⟨?_, theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.1 (sub_mem (p2 _ b).1.2.2 (p2 _ h.1).1.2.2) φ⟩)⟩
    obtain ⟨s, c, d⟩ := (e.witt_trunc_lift.2 _).1 (theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.1 u.2 φ)
    obtain ⟨s', c', d'⟩ := (e.witt_trunc_lift.2 _).1 (theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.1 u'.2 φ)
    refine ⟨_, add_mem (t.2 s c).1 (t.2 s' c').2, ?_⟩
    rw [tau_difference_formula a h.1 b, d, d']
    exact congrArg₂ map_finset_sum_matrix (congrArg _ (add_zero s)) (congrArg _ (zero_add s'))
  · have s : ∀ x ∈ (⊤ : nat_le_mul_class n), ∀ y ∈ (⊤ : nat_le_mul_class n), ad D.L ℚ x *ᵥ y ∈ (⊤ : nat_le_mul_class n) := fun _ _ _ _ => trivial
    have m' : μ ∈ h_omega_set D μ₀ ⊤ := ⟨m, lie_algebra_galois_descent.2 fun _ => trivial⟩
    have o := of_closed_U e a p s m'
    obtain ⟨ν, ⟨v, -⟩, rfl⟩ := lift e a p s m' (z := z) ⟨⟨((M _ _).1.1 h.1.1).2, o.1.2.1, theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.2 fun φ => by
      obtain ⟨x, -, k⟩ := (theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.1 h.1.2.2 φ).1
      rw [pairing_additivity a.l.complex_conjugation_axioms_2 _ _ h.1.1, blockDiag_map_block_matrix_bilinear _ φ.map_zero] at k
      exact (image_characterization_via_rho e s).2 ⟨_, trivial, (block_diag_injective_lie_algebra_decomposition k).2⟩⟩, ((q.2.1 _ _).1 h.2.1).2, o.2.2.1, toR_mem_span_toR.2 fun φ => by
      obtain ⟨x, -, k⟩ := toR_mem_span_toR.1 h.2.2.2 φ
      exact (second_component_equals_map_mulVecLin e p).ge ⟨_, trivial, ((sum_embedding_injective ..).1 (k.trans (sum_embedding_map_commutes _ _ φ))).2⟩⟩
    refine ⟨ν, ⟨v, image_membership_annihilator_equiv.2 fun φ => ?_⟩, rfl⟩
    obtain ⟨⟨⟨x, x1, c0_prime_bound⟩, n0_times_c0_cubed_bound⟩, y, ⟨one_le_y_x, h_zero_set_cover⟩, y2⟩ := ((iterate_R_ge_two e a p q m v).1 h).2.2 φ
    obtain ⟨ψ, k⟩ := exists_functional_vanishing e a
    obtain ⟨μ₁, b, c⟩ := ne
    have w := image_membership_annihilator_equiv.1 c ψ
    obtain ⟨-, d, l⟩ := (p1 (point_satisfies_conditions e (x - y))).1 (by rw [map_sub, c0_prime_bound]; exact sub_mem n0_times_c0_cubed_bound h_zero_set_cover)
    have g1 := add_mem (sub_mem x1 one_le_y_x) (G.smul_mem (-d) w)
    have g2 := add_mem g1 (G.smul_mem (-1) (t.1 _ w _ g1))
    refine group_hom_ext_on_dense (funext fun i => ?_) (sub_mem x1 (add_mem g2 (G.smul_mem (-2⁻¹) (t.1 _ w _ g2))))
    rcases i with i | i
    · exact congrFun (lift_concat e a p (k μ m) (block_diag_injective_lie_algebra_decomposition c0_prime_bound).1 ((sum_embedding_injective ..).1 y2).1 ((block_diag_low_eigenvalue_split d).1 l).1 rfl rfl rfl) i
    · exact congrFun (lift_concat e a p (k μ₁ b) (block_diag_injective_lie_algebra_decomposition c0_prime_bound).2 ((sum_embedding_injective ..).1 y2).2 ((block_diag_low_eigenvalue_split d).1 l).2 rfl rfl rfl) i
  · rintro ⟨ν, ⟨v, c⟩, rfl⟩
    refine (iterate_R_ge_two e a p q m v).2 ⟨pa, ?_, fun φ => ⟨⟨⟨_, image_membership_annihilator_equiv.1 c φ, rfl⟩, pp ν v φ⟩, _, ⟨image_membership_annihilator_equiv.1 c φ, pp ν v φ⟩, rfl⟩⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, u', rfl⟩
    exact ⟨_, ⟨t.1 x u.1 y u'.1, (group_hom_ext_on_dense (rho_bracket_identity e x y) (𝔭.lie_mem u.2 u'.2) :)⟩, rho_lift_bracket_product e a p q x y⟩

theorem conjugate_sandwich_eq_id {𝔥} {G₂ : nat_le_mul_class E₂.n} (s : truncation_cone_approximation 𝔲 𝔥) (m : μ ∈ affine_set D μ₀) (m' : ν ∈ affine_set D μ₀) (h : paired_relation_structure B B e₂ 𝔥 G₂ (e.σ μ) (e.σ ν)) :
    ∃ G, structure_main_conditions D G ∧ box_sum_over_finite_set D μ₀ μ G = {μ' ∈ affine_set D μ₀ | paired_relation_structure B B e₂ 𝔥 G₂ (e.σ μ) (e.σ μ')} := by
  refine ⟨𝔥.toSubmodule.comap (point_satisfies_conditions e) ⊓ G₂.comap (rho_lift_mul e P e₂), ⟨fun x u y v => ⟨(group_hom_ext_on_dense (rho_bracket_identity e x y) (𝔥.lie_mem u.1 v.1) :),
    (group_hom_ext_on_dense (rho_lift_bracket_product e a p q x y) (h.2.2.1 _ u.2 _ v.2) :)⟩, fun y b => ?_⟩, Set.ext fun μ' => and_congr_right fun c =>
      image_membership_annihilator_equiv.trans ((iterate_R_ge_two e a p q m c).trans ⟨fun k => k.2.2, fun k => ⟨h.1.2.1, h.2.2.1, k⟩⟩).symm⟩
  have c := (e.witt_trunc_lift.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, z⟩ := ((a.l.seminorm_axioms_2 g r).2.2.1 𝔲 _).1 c
  have h0 : H e P *ᵥ y = 0 := (H_kernel_characterization e (R := ℚ)).2 ⟨B.pi_single_one_degree_bound.1 (by rw [matrix_map_rat_cast_rat, p, z, of_eq_b a, map_zero]), projection_vanishes_on_filtered_component e (k := 1) (D.low b)⟩
  have k := (sigma_mu_properties_complexification_eigenspace_projection e a p m).1.1
  have l := (sigma_mu_properties_complexification_eigenspace_projection e a p m').1.1
  have o : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, T ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) T := fun T u => ⟨u, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨Z, integer_matrix_one, φ, total_scale⟩ := exists_preimage_under_map a e.witt_trunc_lift.1 k c
  obtain ⟨Z', exists_z_prime, φ', h_z_exists_3⟩ := exists_preimage_under_map a e.witt_trunc_lift.1 l c
  have s1 := s _ _ h.1 _ integer_matrix_one _ (o _ l)
  have s2 := s _ _ h.1 _ (o _ k) _ exists_z_prime
  have t1 := theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.1 (sub_mem s1.2.2 h.1.2.2) φ
  have t2 := theta_series_lie_algebra.axiom_dimension_formula.lie_algebra_galois_descent.1 (sub_mem s2.2.2 h.1.2.2) φ'
  rw [tau_difference_formula a h.1.1 s1.1, total_scale, sub_self, Matrix.map_zero _ φ.map_zero, ← e.ρ.map_zero] at t1
  rw [tau_difference_formula a h.1.1 s2.1, h_z_exists_3, sub_self, Matrix.map_zero _ φ'.map_zero, ← e.ρ.map_zero] at t2
  exact ⟨⟨t1, (group_hom_ext_on_dense ((congrArg₂ (vec_concat e₂) h0 (mulVec_zero (H e P))).trans block_diag_zero) G₂.zero_mem :)⟩,
    t2, (group_hom_ext_on_dense ((congrArg₂ (vec_concat e₂) (mulVec_zero (H e P)) h0).trans block_diag_zero) G₂.zero_mem :)⟩

omit e p q in
theorem bijection_correspondence_property_holds : bijection_correspondence_property := fun _ _ _ _ _ _ _ _ e _ m _ _ q =>
  let ⟨_, p⟩ := ex_times_equals e a
  ⟨fun _ => one_2 e a p q m, fun _ _ s _ => conjugate_sandwich_eq_id e a p q s m⟩

end automorphic_transfer_framework.main_rank_bound
