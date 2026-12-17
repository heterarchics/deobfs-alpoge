import Proofs.complexify_linear_map

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S automorphic_transfer_framework.L automorphic_transfer_framework.complexification_eigenspace_projection augmented_filter_structure
open theta_series_lie_algebra (submodule_of_sub submatrix_top_left_sum_type toC is_block_upper_triangular low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def main_existence_statement_automorphic_transfer_framework : Prop := universal_tuple_predicate fun _ D μ₀ g _ _ 𝔲 e => ∀ U : nat_le_mul_class _, ∀ μ₁ ∈ affine_set D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → D.u ≤ U →
  (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ bounded_of_le ℂ x ∈ theta_series_lie_algebra.span_rational_set ℂ (U : Set (vec_2 _ ℚ))) → ∃ l, compatible_tau_lie l (e.σ μ₁) ∧ theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1 ∧
    shifted_set l (e.σ μ₁) = e.σ '' {μ ∈ affine_set D μ₀ | μ - μ₁ ∈ theta_series_lie_algebra.span_rational_set ℂ (U : Set (vec_2 _ ℚ))}

namespace boolean_formula
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ ν : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
  {P : Matrix (Fin B.transfer_structure_transfer_structure_and_integral_closure.n) (Fin n) ℚ} {U : nat_le_mul_class n}

def Z : nat_le_mul_class n where
  carrier := {x | ∀ j, e.ρ x *ᵥ low ℚ g j = 0}
  add_mem' p q j := by rw [map_add, add_mulVec, p j, q j, add_zero]
  zero_mem' j := by rw [map_zero, zero_mulVec]
  smul_mem' c x p j := by rw [map_smul, smul_mulVec, p j, smul_zero]

theorem ad_product_in_annihilator (x y : vec_2 n ℚ) : ad D.L ℚ x *ᵥ y ∈ Z e := fun j => by
  obtain ⟨-, c, p⟩ := (e.commutator_x x).1
  obtain ⟨-, c', q⟩ := (e.commutator_x y).1
  rw [(e.commutator_x x).2.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, p, q, mulVec_smul, mulVec_smul, p, q, smul_comm, sub_self]

theorem u_leq_annihilator : D.u ≤ Z e := fun s h => by
  have := ad_product_in_annihilator e D.w s
  rw [show ad D.L ℚ D.w *ᵥ s = ((2 : ℕ) : ℚ) • s from D.low h] at this
  exact ((Z e).smul_mem_iff (by norm_num)).1 this

theorem poisson_bracket_preservation (φ : ℂ →ₗ[ℚ] ℚ) (μ : vec_2 n ℂ) (x : vec_2 n ℚ) : φ ∘ (ad D.L ℂ μ *ᵥ bounded_of_le ℂ x) = ad D.L ℚ (φ ∘ μ) *ᵥ x := by
  rw [← S.ad_map_linear_eq]
  exact funext fun i => map_dot_product_rational_vector φ _ x

variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3)
include a
theorem difference_in_span_annihilator (m : μ ∈ affine_set D μ₀) (m' : ν ∈ affine_set D μ₀) : μ - ν ∈ cons_bit (Z e) := lie_algebra_galois_descent.2 fun φ j => by
  have k : ∀ μ ∈ affine_set D μ₀, (2 * I) • cast_to_complex e.ρ μ *ᵥ low ℂ g j = -I • low ℂ g j := fun μ m => by
    obtain ⟨k, -, matrix_left_inverse⟩ := (e.pt μ _).1 ⟨m, rfl⟩
    rw [← smul_mulVec, show (2 * I) • cast_to_complex e.ρ μ = _ from matrix_left_inverse.symm]
    exact (((a.l.complex_conjugation_axioms_2 g r _ k.1).2.1 _).2 rfl).2.2 j
  have h : cast_to_complex e.ρ (μ - ν) *ᵥ low ℂ g j = 0 := by
    rw [map_sub, sub_mulVec, smul_right_injective _ (show 2 * I ≠ 0 by simp) ((k μ m).trans (k ν m').symm), sub_self]
  rw [← complexify_map_composition]
  funext i
  have := congrArg φ (congrFun h i)
  simpa [low] using this

theorem split (m : μ ∈ affine_set D μ₀) (s : ∀ x ∈ U, ad D.L ℂ μ *ᵥ bounded_of_le ℂ x ∈ cons_bit U) {d} (h : d ∈ U) (z : d ∈ Z e)
    (k : submatrix_top_left_sum_type (e.ρ d) = 0) : ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  let N : nat_le_mul_class n :=
    { carrier := {w | ∀ x ∈ U, ad D.L ℚ w *ᵥ x ∈ U}
      add_mem' := fun p q x u => by rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem (p x u) (q x u)
      zero_mem' := fun x u => by rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c w p x u => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact U.smul_mem c (p x u) }
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, v₀, S₀, W_cubed_zero⟩ := exponential_integral_bound e a (U := N) ⟨m, (lie_algebra_galois_descent (U := N)).2 fun φ x u => poisson_bracket_preservation φ μ x ▸ lie_algebra_galois_descent.1 (s x u) φ⟩
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.seminorm_axioms_2 g r).2.1 ℚ (e.ρ d) 0).1 ⟨(e.commutator_x d).1.1, fun j => by rw [z j, neg_zero, zero_smul]⟩
  obtain rfl : b = 0 := (of_eq_b a 0 b v S).symm.trans (q ▸ k)
  have M := (a.l.seminorm_axioms_2 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = submodule_of_sub 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = submodule_of_sub 0 0 (v + t • v) (S + t • (theta_series_lie_algebra.make_tuple v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (w_of_EE_identity x u)), by simp only [mulVec_add, mulVec_smul, scaled_commutator_identity, w_of_WEx_identity, ad_zero_simultaneous_diagonalization_lie]; simp, by
      rw [map_add, map_smul, (e.commutator_x w).2.2, q, W_cubed_zero, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [matrix_quadratic_form_bounds.anti_commutes_with_J]) (by simp [matrix_quadratic_form_bounds.anti_commutes_with_J]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := st (-1) _ h v S q
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := st (-2⁻¹) x x1 _ _ n0_times_c0_cubed_bound
  refine ⟨y, one_le_y_x, h_zero_set_cover.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), y2.trans c0_prime_bound⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show theta_series_lie_algebra.make_tuple v₀ 0 = 0 by simp [theta_series_lie_algebra.make_tuple], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]

omit a in
theorem sub_additive {m : ℕ} (x y : vec_2 m ℝ) : unit_conjugate (x - y) = unit_conjugate x - unit_conjugate y := funext fun i => ofReal_sub _ _

theorem functional_existence_from_conditions (p : ∀ x, B.ρ (P *ᵥ x) = submatrix_top_left_sum_type (e.ρ x)) (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ affine_set D μ₀)
    (t : ∀ x ∈ U, ad D.L ℂ μ *ᵥ bounded_of_le ℂ x ∈ cons_bit U) (z : U ≤ Z e) :
    compatible_tau_lie (e.lie_subalgebra_from_embedding U) (e.σ μ) ∧ shifted_set (e.lie_subalgebra_from_embedding U) (e.σ μ) = e.σ '' {ν ∈ affine_set D μ₀ | ν - μ ∈ cons_bit U} := by
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := sigma_mu_properties_complexification_eigenspace_projection e a p m
  have h1 : ∀ ν ∈ cons_bit U, cast_to_complex e.ρ ν ∈ theta_series_lie_algebra.cons_bit (e.lie_subalgebra_from_embedding U).1 := fun ν u =>
    (theta_series_lie_algebra.analytic_coordinate_subalgebra.generator_in_span_modular_pair_constructions (U := (e.lie_subalgebra_from_embedding U).1.toSubmodule)).2 fun φ => by
      rw [complexify_map_composition]; exact (image_characterization_via_rho e s).2 ⟨_, lie_algebra_galois_descent.1 u φ, rfl⟩
  have h2 : ∀ ν ∈ cons_bit U, map_int_poly_to_rat ℂ (H e P) *ᵥ ν ∈ cons_bit (e.lie_subalgebra_from_embedding U).2 := fun ν u => lie_algebra_galois_descent.2 fun φ => by
    rw [map_mulVec_rational_matrix]; exact (second_component_equals_map_mulVecLin e p).ge ⟨_, lie_algebra_galois_descent.1 u φ, rfl⟩
  have h3 : ∀ {x : B.P r}, x ∈ B.X r → B.shifted_value x ∈ B.E.X := fun k => (B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  refine ⟨⟨⟨k.1, fun A h => let ⟨x, _, k⟩ := (image_characterization_via_rho e s).1 h; k ▸ (e.commutator_x x).1, fun A h => ?_⟩, h3 k, ?_, fun x h => ?_⟩,
    Set.ext fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, u, rfl⟩ := (image_characterization_via_rho e s).1 h
    rw [matrix_right_inverse, smul_mul_assoc, mul_smul_comm, ← smul_sub, show toC (e.ρ x) = _ from (complexify_coeq_eq_coeq_map _ x).symm, ← rho_of_ad_bracket]
    exact Submodule.smul_mem _ _ (h1 _ (t x u))
  · rw [second_component_equals_map_mulVecLin e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, ad_D_commutes_with_H_over_Q e a p]⟩
  · obtain ⟨x, u, rfl⟩ := (second_component_equals_map_mulVecLin e p).le h
    rw [← LT.A.maps_into_submodule, mat_vec_mul_commutes_real_embedding, ← ad_complex_lifts_real, matrix_left_inverse, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, show unit_conjugate (int_to_rat_coe ((H e P).mulVecLin x)) = map_int_poly_to_rat ℂ (H e P) *ᵥ bounded_of_le ℂ x from
      (funext fun i => ofReal_ratCast _).trans (map_rational_matrix_mulVec _ x).symm, ← ad_D_commutes_with_H_over_C e a p]
    exact Submodule.smul_mem _ _ (h2 _ (t x u))
  · obtain ⟨u, u1, double_submodule_via_product⟩ := (Submodule.span_le (p := (cons_bit U).map (cast_to_complex e.ρ))).2 (by
      rintro _ ⟨A, k, rfl⟩
      obtain ⟨x, u, rfl⟩ := (image_characterization_via_rho e s).1 k
      exact ⟨_, coeq_mem_span u, complexify_coeq_eq_coeq_map _ x⟩) ((theta_series_lie_algebra.cons_bit _).smul_mem (2 * I)⁻¹ h.1.2)
    obtain ⟨y, one_le_y_x, y2⟩ := map_le_map_mulVecLin _ (second_component_equals_map_mulVecLin e p ▸ (cons_bit _).smul_mem I⁻¹ (LT.A.maps_into_submodule.2 h.2.2))
    rw [eq_inv_smul_iff₀ (by simp), eq_comm] at double_submodule_via_product y2
    rw [sub_eq_iff_eq_add, matrix_right_inverse, ← smul_add, ← map_add] at double_submodule_via_product
    rw [sub_additive, sub_eq_iff_eq_add, matrix_left_inverse, ← smul_add, mulVecLin_apply, ← mulVec_add] at y2
    replace y2 := (eval_commutes_with_reduction_measure_minkowski_constructions e).1 y2
    obtain ⟨c, ⟨c1, c2⟩, abs_le_one_cases⟩ := span_le_iff (U := U ⊓ LinearMap.ker P.mulVecLin)
      (V := ((cons_bit U ⊓ LinearMap.ker (cast_to_complex e.ρ)).map (map_int_poly_to_rat ℂ e.α).mulVecLin).comap (map_int_poly_to_rat ℂ e.α).mulVecLin)
      (fun d u => let ⟨d', b, c, q⟩ := split e a m t u.1 (z u.1) (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
        ⟨_, ⟨coeq_mem_span b, (complexify_coeq_eq_coeq_map _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (map_rational_matrix_mulVec _ d').trans (q ▸ (map_rational_matrix_mulVec _ d).symm)⟩)
      (lie_algebra_galois_descent.2 fun φ => ⟨lie_algebra_galois_descent.1 (sub_mem u1 one_le_y_x) φ, (map_mulVec_rational_matrix φ P _).symm.trans (by
        rw [← add_sub_add_right_eq_sub u y μ, mulVec_sub,
          smul_right_injective _ I_ne_zero ((of_special_T e a p h.1.1 double_submodule_via_product).symm.trans y2.1), sub_self]
        exact funext fun _ => φ.map_zero)⟩)
    have := (e.pt (u + μ - c) x).2 ⟨⟨h.1.1, ((B.prod_card_bound.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = map_int_poly_to_rat ℂ e.α *ᵥ _ by
      rw [mulVec_sub, show map_int_poly_to_rat ℂ e.α *ᵥ c = map_int_poly_to_rat ℂ e.α *ᵥ _ from abs_le_one_cases, ← mulVec_sub]; congr 1; abel)),
      double_submodule_via_product.trans (congrArg _ (show _ = cast_to_complex e.ρ _ by rw [map_sub, show cast_to_complex e.ρ c = 0 from c2, sub_zero]))⟩
    exact ⟨_, ⟨this.1, by rw [show u + μ - c - μ = u - c by abel]; exact sub_mem u1 c1⟩, this.2.symm⟩
  · rintro ⟨ν, ⟨m', u⟩, rfl⟩
    obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := sigma_mu_properties_complexification_eigenspace_projection e a p m'
    refine ⟨⟨j.1, ?_⟩, h3 j, ?_⟩
    · rw [delta_x_expansion_sum, matrix_right_inverse, ← smul_sub, ← map_sub]
      exact Submodule.smul_mem _ _ (h1 _ u)
    · rw [← LT.A.maps_into_submodule, sub_additive, delta_eq_difference, matrix_left_inverse, ← smul_sub, ← mulVec_sub]
      exact Submodule.smul_mem _ _ (h2 _ u)

theorem main_existence_proved_annihilator_submodule_functional : main_existence_statement_automorphic_transfer_framework := fun n D μ₀ _ g r B 𝔲 e U μ m s u t => by
  obtain ⟨P, p⟩ := ex_times_equals e a
  have s' : ∀ x ∈ U ⊓ Z e, ∀ y ∈ U ⊓ Z e, ad D.L ℚ x *ᵥ y ∈ U ⊓ Z e := fun x b y c => ⟨s x b.1 y c.1, ad_product_in_annihilator e x y⟩
  obtain ⟨h1, h2⟩ := functional_existence_from_conditions e a p s' m (fun x b => lie_algebra_galois_descent.2 fun φ =>
    ⟨(lie_algebra_galois_descent (U := U)).1 (t x b.1) φ, by rw [poisson_bracket_preservation]; exact ad_product_in_annihilator e _ x⟩) inf_le_right
  refine ⟨_, h1, fun A h => ?_, h2.trans (congrArg _ (Set.ext fun ν => and_congr_right fun m' =>
    ⟨fun h => (lie_algebra_galois_descent (U := U)).2 fun φ => (lie_algebra_galois_descent.1 h φ).1,
      fun h => lie_algebra_galois_descent.2 fun φ => ⟨(lie_algebra_galois_descent (U := U)).1 h φ, lie_algebra_galois_descent.1 (difference_in_span_annihilator e a m' m) φ⟩⟩))⟩
  obtain ⟨x, b, rfl⟩ := (e.witt_trunc_lift.2 A).1 h
  exact (image_characterization_via_rho e s').2 ⟨x, ⟨u b, u_leq_annihilator e b⟩, rfl⟩
end boolean_formula
end automorphic_transfer_framework
