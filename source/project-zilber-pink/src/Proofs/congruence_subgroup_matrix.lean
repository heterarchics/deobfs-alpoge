import Proofs.local_ring_frobenius_lift
import Proofs.unipotent_weight_pairing
import Proofs.discrete_valuation_conjugate_box

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.torus_integral_analyticity
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open differential_order (graded_hopf_algebra_structure discrete_valuation_structure_root_group_frobenius diagonal_torus_element_root_group_frobenius)
variable {n l k : ℕ} {H : graded_structure n l} {R O : Type} [CommRing R] [CommRing O] {Λ : lie_algebra_basis_structure l} {ρ μ : Fin l → ℤ} {S : Set (Fin l → ℤ)}
  {g g' u w : sq_matrix n R} {y y' : vec_2 n R} {M : sq_matrix n O} {f : O →+* R}
theorem mackey_prime_characteristic : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem inverse_right_mul_eq_one (proper_subgroup_existence : Function.Injective f) : Function.Injective (f.mapMatrix : sq_matrix n O → sq_matrix n R) := fun _ _ h => Matrix.map_injective proper_subgroup_existence h
theorem weight_scaled_matrix_map_ring_hom (f : O →+* R) (h : M ∈ approx_condition_A H O S) : f.mapMatrix M ∈ approx_condition_A H R S := fun i j e => by
  rw [RingHom.mapMatrix_apply, map_apply, h i j e, map_zero]
theorem injective_map_matrix_reflects_congruence (proper_subgroup_existence : Function.Injective f) (h : f.mapMatrix M ∈ approx_condition_A H R S) : M ∈ approx_condition_A H O S := fun i j e =>
  proper_subgroup_existence ((h i j e).trans f.map_zero.symm)
theorem map_matrix_adjoint_commutes (f : O →+* R) (y : vec_2 n O) : f.mapMatrix (ad H.L O y) = ad H.L R (f ∘ y) := by
  ext; simp [ad, Matrix.sum_apply]
theorem integrality_preserved_under_injective_map (proper_subgroup_existence : Function.Injective f) (h : parabolic_automorphism_structure H.L (f.mapMatrix M)) : parabolic_automorphism_structure H.L M :=
  of_commute_condition fun i => sub_eq_zero.1 (inverse_right_mul_eq_one proper_subgroup_existence (by rw [ring_hom_commutes_commutator, h, sub_self, map_zero]))
theorem unit_product (a : is_good_transform H.L g) (b : is_good_transform H.L g') : is_good_transform H.L (g * g') := ⟨a.1.mul b.1, parabolic_automorphism_structure.mul a.2 b.2⟩
theorem invertibility_preserved_under_map (f : O →+* R) (a : is_good_transform H.L M) : is_good_transform H.L (f.mapMatrix M) := ⟨a.1.map _, map_preserves_algebraic_group_decomposition_4 f a.2⟩
theorem stability_inverse (a : is_good_transform H.L g) : ∃ g', is_good_transform H.L g' ∧ g * g' = 1 ∧ g' * g = 1 :=
  let ⟨u, e⟩ := a.1; ⟨u⁻¹.1, ⟨u⁻¹.isUnit, parabolic_automorphism_structure.action_preserves_membership a.2 (e ▸ u.mul_inv)⟩, e ▸ u.mul_inv, e ▸ u.inv_mul⟩
theorem commutes_with_diagonal (h : g ∈ approx_condition_A H R (weight_ker_subgroup Λ μ)) (d : ℤ → R) : (g * diagonal fun i => d (H.wt i ⬝ᵥ μ)) = (diagonal fun i => d (H.wt i ⬝ᵥ μ)) * g := by
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a - H.wt b ∈ weight_ker_subgroup Λ μ
  · rw [show H.wt a ⬝ᵥ μ = H.wt b ⬝ᵥ μ from sub_eq_zero.1 ((sub_dotProduct _ _ μ).symm.trans (differential_order.membership_characterization_root_group_frobenius.1 c).2)]
  · rw [h a b c, mul_zero, mul_zero]

variable (H Λ ρ k) in
def bounded_valuation_data (g : sq_matrix n R) (y : vec_2 n R) : Prop := ad H.L R y ∈ approx_condition_A H R (tower_10_pow_100 Λ ρ k) ∧ g - 1 - ad H.L R y ∈ approx_condition_A H R (tower_10_pow_100 Λ ρ (k + 1))
theorem bounded_valuation_data.sub_2 (h : bounded_valuation_data k H Λ ρ g y) : g - 1 ∈ approx_condition_A H R (tower_10_pow_100 Λ ρ k) := by simpa using add_mem (mem_filter_decreasing h.2 k.le_succ) h.1
theorem bounded_valuation_data.mul (h : bounded_valuation_data k H Λ ρ g y) (h' : bounded_valuation_data k H Λ ρ g' y') : bounded_valuation_data k H Λ ρ (g * g') (y + y') :=
  ⟨by rw [ad_additive_adjoint_structure_constants]; exact add_mem h.1 h'.1, by
    rw [ad_additive_adjoint_structure_constants, show g * g' - 1 - (ad H.L R y + ad H.L R y') = g - 1 - ad H.L R y + (g' - 1 - ad H.L R y') + (g - 1) * (g' - 1) by noncomm_ring]
    exact add_mem (add_mem h.2 h'.2) (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition mackey_prime_characteristic h.sub_2 h'.sub_2) (by omega))⟩
theorem bounded_valuation_data.map {y : vec_2 n O} (h : bounded_valuation_data k H Λ ρ M y) (f : O →+* R) : bounded_valuation_data k H Λ ρ (f.mapMatrix M) (f ∘ y) :=
  ⟨map_matrix_adjoint_commutes f y ▸ weight_scaled_matrix_map_ring_hom f h.1, by have := weight_scaled_matrix_map_ring_hom f h.2; rwa [map_sub, map_sub, map_one, map_matrix_adjoint_commutes] at this⟩
theorem bounded_valuation_data.ex (γ : hypothesis_structure_nonzero_weights H R) (h : parabolic_automorphism_structure H.L g) (e : g - 1 ∈ approx_condition_A H R (tower_10_pow_100 Λ ρ k)) : ∃ y, bounded_valuation_data k H Λ ρ g y := filtered_weight_support_decomposition γ (by simpa using h) e
theorem bounded_valuation_data.relation_B_unique (γ : hypothesis_structure_nonzero_weights H R) (h : bounded_valuation_data k H Λ ρ g y) (h' : bounded_valuation_data k H Λ ρ g y') {i} (hi : H.wt i ∉ tower_10_pow_100 Λ ρ (k + 1)) : y i = y' i :=
  sub_eq_zero.1 (γ.support_function_set (y := y - y') (by have := sub_mem h'.2 h.2; rwa [sub_sub_sub_cancel_left, ← ad_subtractive_simultaneous_diagonalization_lie] at this) hi)
theorem bounded_valuation_data.exp (γ : hypothesis_structure_nonzero_weights H R) (hy : ∀ i, H.wt i ∉ tower_10_pow_100 Λ ρ k → y i = 0) : ∃ u ∈ p_adic_field_data H Λ ⊤ ρ, bounded_valuation_data k H Λ ρ u y :=
  let ⟨u, a, b⟩ := γ.exists_unipotent_decomposition_step hy; ⟨u, a, ad_vanishing_in_weight_support hy, b⟩

variable (H f) in
def image_submonoid : Submonoid (sq_matrix n R) where
  carrier := {g | ∃ M, is_good_transform H.L M ∧ f.mapMatrix M = g}
  one_mem' := ⟨1, ⟨isUnit_one, one_in_subgroup⟩, map_one _⟩
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, unit_product ha hb, map_mul _ _ _⟩
theorem mem_set_has_inverse (h : g ∈ image_submonoid H f) : ∃ g' ∈ image_submonoid H f, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', b, c, d⟩ := stability_inverse a
  exact ⟨_, ⟨M', b, rfl⟩, by rw [← map_mul, c, map_one], by rw [← map_mul, d, map_one]⟩
theorem mem_set_left_cancellation (h : g * g' ∈ image_submonoid H f) (h' : g' ∈ image_submonoid H f) : g ∈ image_submonoid H f := by
  obtain ⟨a, b, c, -⟩ := mem_set_has_inverse h'
  have := mul_mem h b
  rwa [mul_assoc, c, mul_one] at this
theorem mem_set_of_surjective (γ : hypothesis_structure_nonzero_weights H O) (proper_subgroup_existence : Function.Injective f) (h : is_good_transform H.L g) (e : ∀ a b, ∃ y, f y = g a b) : g ∈ image_submonoid H f := by
  choose M hM using e
  obtain rfl : f.mapMatrix (of M) = g := Matrix.ext hM
  obtain ⟨g', -, c, -⟩ := stability_inverse h
  have := congrArg det (parabolic_automorphism_structure.transpose_relation h.2 c)
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, det_ring_hom_coe_int, ← map_intCast f, ← det_ring_hom_coe_int, ← map_mul, ← map_mul] at this
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right ((proper_subgroup_existence this).symm ▸ γ.transpose_relation)), integrality_preserved_under_injective_map proper_subgroup_existence h.2⟩, rfl⟩

section
variable {φ : O →+* O} {ψ : R →+* R} {c : ℚ →+* R} (hψ : ∀ a, ψ (f a) = f (φ a))
include hψ
theorem mem_set_map_matrix (h : g ∈ image_submonoid H f) : ψ.mapMatrix g ∈ image_submonoid H f := by
  obtain ⟨M, a, rfl⟩ := h
  exact ⟨_, invertibility_preserved_under_map φ a, Matrix.ext fun _ _ => (hψ _).symm⟩
omit hψ in
theorem map_matrix_c_idempotent (g : sq_matrix n ℚ) : ψ.mapMatrix (c.mapMatrix g) = c.mapMatrix g :=
  Matrix.ext fun _ _ => congrFun (congrArg DFunLike.coe (Subsingleton.elim (ψ.comp c) c)) _
variable (γ : graded_hopf_algebra_structure H O) (γ₀ : hypothesis_structure_nonzero_weights H ℚ) (proper_subgroup_existence : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
include γ γ₀ proper_subgroup_existence as
omit hψ in
theorem approximate_function (hu : u ∈ p_adic_field_data H Λ ⊤ ρ) (hw : w ∈ image_submonoid H f) (e : ψ.mapMatrix u = w * u) (hk : u - 1 ∈ approx_condition_A H R (tower_10_pow_100 Λ ρ k)) :
    ∃ v ∈ p_adic_field_data H Λ ⊤ ρ, ∃ u₀ ∈ p_adic_field_data H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ approx_condition_A H R (tower_10_pow_100 Λ ρ (k + 1)) := by
  have δ := (γ.map f).tohypothesis_structure_nonzero_weights
  obtain ⟨y, hy⟩ := bounded_valuation_data.ex δ (δ.up_positive_definite_criterion.1 hu).1 hk
  obtain ⟨u', hu', e1, -⟩ := δ.U_has_inverses hu
  obtain ⟨W, hW, rfl⟩ := hw
  have d := sub_mem (hy.map ψ).sub_2 hk
  have w_of_EE_identity := add_mem d (mem_filter_decreasing (product_in_filtration_algebraic_group_decomposition mackey_prime_characteristic d (δ.up_positive_definite_criterion.1 hu').2) (by omega : k ≤ _))
  rw [e, mul_sub, mul_one, add_sub_cancel, sub_sub_sub_cancel_right, sub_mul, mul_assoc, e1, mul_one] at w_of_EE_identity
  obtain ⟨y', hy'⟩ := bounded_valuation_data.ex γ.tohypothesis_structure_nonzero_weights hW.2 (injective_map_matrix_reflects_congruence proper_subgroup_existence (by rw [map_sub, map_one]; exact w_of_EE_identity))
  have : ∀ i, ∃ q b, (H.wt i ∉ tower_10_pow_100 Λ ρ k → q = 0 ∧ b = 0) ∧ (H.wt i ∉ tower_10_pow_100 Λ ρ (k + 1) → y i = f b + c q) := fun i => by
    by_cases h : H.wt i ∈ tower_10_pow_100 Λ ρ k ∧ H.wt i ∉ tower_10_pow_100 Λ ρ (k + 1)
    · have z := (hy'.map f).mul hy
      rw [← e] at z
      have z := bounded_valuation_data.relation_B_unique δ (hy.map ψ) z h.2
      obtain ⟨q, b, a⟩ := as (y i) (y' i) (sub_eq_of_eq_add z)
      exact ⟨q, b, fun a => absurd h.1 a, fun _ => a⟩
    · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun a => by rw [δ.support_function_set hy.1 fun b => h ⟨b, a⟩, map_zero, map_zero, add_zero]⟩
  choose q b h0 h1 using this
  obtain ⟨v, boolean_component_weight, l1⟩ := bounded_valuation_data.exp γ.tohypothesis_structure_nonzero_weights (y := -b) fun i a => neg_eq_zero.2 (h0 i a).2
  obtain ⟨u₀, h_u0_le_u, choice_q_H_pi_bound⟩ := bounded_valuation_data.exp γ₀ (y := -q) fun i a => neg_eq_zero.2 (h0 i a).1
  have := add_mem (((l1.map f).mul hy).mul (choice_q_H_pi_bound.map c)).2 (ad_vanishing_in_weight_support (y := f ∘ (-b) + y + c ∘ (-q)) fun i a => by simp [h1 i a])
  exact ⟨v, boolean_component_weight, u₀, h_u0_le_u, by rwa [sub_add_cancel] at this⟩
theorem peel (hu : u ∈ p_adic_field_data H Λ ⊤ ρ) (hw : w ∈ image_submonoid H f) (e : ψ.mapMatrix u = w * u) :
    ∃ u₀ ∈ p_adic_field_data H Λ ⊤ ρ, u * c.mapMatrix u₀ ∈ image_submonoid H f := by
  have ia : ∀ v ∈ p_adic_field_data H Λ (⊤ : Subring O) ρ, f.mapMatrix v ∈ image_submonoid H f := fun v a => ⟨v, γ.tohypothesis_structure_nonzero_weights.G_is_in_domain (mem_G_of_mem_G_prime a), rfl⟩
  have : ∀ k, ∃ v ∈ p_adic_field_data H Λ ⊤ ρ, ∃ u₀ ∈ p_adic_field_data H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ approx_condition_A H R (tower_10_pow_100 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 1, one_mem _, by rw [map_one, map_one, one_mul, mul_one]; exact ((γ.map f).up_positive_definite_criterion.1 hu).2⟩
    | succ k ih =>
      obtain ⟨v, boolean_component_weight, u₀, h₀, h⟩ := ih
      obtain ⟨v', a, -, b⟩ := mem_set_has_inverse (ia v boolean_component_weight)
      obtain ⟨v₁, hv₁, u₁, h₁, h⟩ := approximate_function γ γ₀ proper_subgroup_existence as (mul_mem (mul_mem (ring_hom_preserves_U_membership f γ.two boolean_component_weight) hu) (ring_hom_preserves_U_membership c γ₀.two h₀))
        (mul_mem (mul_mem (mem_set_map_matrix hψ (ia v boolean_component_weight)) hw) a) (by
          rw [map_mul, map_mul, map_matrix_c_idempotent, e]; simp only [mul_assoc]; rw [← mul_assoc v', b, one_mul]) h
      exact ⟨_, mul_mem hv₁ boolean_component_weight, _, mul_mem h₀ h₁, by simpa only [map_mul, mul_assoc] using h⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : Fin n × Fin n => ((H.wt x.1 - H.wt x.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, boolean_component_weight, u₀, h₀, h⟩ := this B
  obtain ⟨v', a, -, b⟩ := mem_set_has_inverse (ia v boolean_component_weight)
  have z : f.mapMatrix v * u * c.mapMatrix u₀ = 1 := sub_eq_zero.1 (Matrix.ext fun i j => h i j fun a => by
    have := a.2; have := hB (i, j); dsimp only at this; omega)
  exact ⟨u₀, h₀, by rwa [← one_mul (u * _), ← b, mul_assoc, ← mul_assoc _ u, z, mul_one]⟩
end

theorem hensel_lemma_style {F : Type} [Field F] {f : O →+* F} {φ : O →+* O} {ψ : F →+* F} {c : ℚ →+* F} (hψ : ∀ a, ψ (f a) = f (φ a))
    (γ : graded_hopf_algebra_structure H O) (γ₀ : hypothesis_structure_nonzero_weights H ℚ) (proper_subgroup_existence : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
    {V : ValuationSubring F} (hV : ∀ a, a ∈ V ↔ ∃ b, f b = a) {ϖ : ℚˣ}
    (A_factorial_bound : ∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = Units.map c ϖ ^ r * Units.map f.toMonoidHom u) {g w k : sq_matrix n F} (hg : is_good_transform H.L g)
    (hk : k ∈ G H ⊤ ⊤) (e1 : g = f.mapMatrix M * k) (hs : g ∈ approx_condition_A H F (weight_ker_subgroup ⊤ μ)) (hw : w ∈ image_submonoid H f) (e : ψ.mapMatrix g = w * g) :
    ∃ m ∈ G H (weight_ker_subgroup ⊤ μ) ⊤, g * c.mapMatrix m ∈ image_submonoid H f := by
  have δ := (γ.map f).tohypothesis_structure_nonzero_weights
  have h_witness_43 : graded_hopf_algebra_structure H V.toSubring := γ.map (f.codRestrict V.toSubring fun a => (hV _).2 ⟨a, rfl⟩)
  have germ_extension_valuation : ∀ {Λ g}, g ∈ G H Λ V.toSubring → g ∈ image_submonoid H f := fun h => mem_set_of_surjective γ.tohypothesis_structure_nonzero_weights proper_subgroup_existence (δ.G_is_in_domain h) fun a b => (hV _).1 (G_entries_in_A h_witness_43.two h a b)
  obtain ⟨ρ, height_zero_real, r1, -⟩ := γ.constant_direction_field.refine μ
  obtain ⟨k', hk', ceil_t_pow, -⟩ := δ.G_has_inverses hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := h_witness_43.Iwasawa_decomposition (μ := ρ) (fun i a _ => height_zero_real i a) hk'
  have z : ∀ v ∈ weight_ker_subgroup ⊤ μ, v ∈ (⊤ : lie_algebra_basis_structure l) ∧ v ⬝ᵥ μ = 0 := fun v => differential_order.membership_characterization_root_group_frobenius.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.reverse_factorization_in_submonoid z (mul_mem (δ.weight_bound_under_orthogonality z (fun v a b => differential_order.membership_characterization_root_group_frobenius.2 ⟨a, b⟩) r1 hu) (δ.group_embeds_in_submonoid z (torus_in_group_G ht)))
  obtain ⟨_, ⟨K, -, rfl⟩, matrix_right_inverse, -⟩ := mem_set_has_inverse (germ_extension_valuation hk₀)
  have g_inverse_lipschitz : g * m * N = f.mapMatrix (M * K) := by
    rw [map_mul, mul_assoc, ← e2, e1, mul_assoc, ← mul_one (u * t), ← matrix_right_inverse, ← mul_assoc (u * t), ← mul_assoc k, ceil_t_pow, one_mul]
  have gl_int_to_matrix_R := weight_support_mul hs (differential_order.G_subset hm) mackey_prime_characteristic
  have i_two_ge_one : g * m ∈ image_submonoid H f := mem_set_of_surjective γ.tohypothesis_structure_nonzero_weights proper_subgroup_existence (unit_product hg (δ.G_is_in_domain hm)) fun a b => by
    by_cases h : H.wt a - H.wt b ∈ weight_ker_subgroup ⊤ μ
    · have := weight_support_mul (S'' := {v | 0 < v ⬝ᵥ μ}) gl_int_to_matrix_R (δ.up_positive_definite_criterion.1 hN).2
        (fun v x w y => by rw [Set.mem_setOf_eq, add_dotProduct, (z v x).2, zero_add]; exact y.2) a b (z _ h).2.not_gt
      rw [mul_sub, mul_one, g_inverse_lipschitz, Matrix.sub_apply, sub_eq_zero] at this
      exact ⟨_, this⟩
    · exact ⟨0, by rw [map_zero, gl_int_to_matrix_R a b h]⟩
  obtain ⟨u, hu, t, ht, k₁, hk₁, rfl⟩ := h_witness_43.Iwasawa_decomposition (μ := ρ) (fun i a _ => height_zero_real i a) hm
  obtain ⟨τ, -, rfl⟩ := differential_order.mem_torus_iff_diagonal.1 ht
  choose r ε hτ using fun k => A_factorial_bound (τ k)
  have etale_and_subring : diagonal_torus_element_root_group_frobenius H τ = H.nat_poly_bound_growth_bound_predicates r (Units.map c ϖ) * diagonal_torus_element_root_group_frobenius H fun k => Units.map f.toMonoidHom (ε k) := by
    rw [differential_order.diagonal_of_coroot, differential_order.diagonal_mul_2]; exact congrArg _ (funext hτ)
  obtain ⟨y, hy, eventually_property_c_at_top⟩ := differential_order.T_conjugates_U (differential_order.mem_T (-r) (Units.map c ϖ)) hu
  have bounded_height_and_index_main_implication : u * H.nat_poly_bound_growth_bound_predicates r (Units.map c ϖ) = H.nat_poly_bound_growth_bound_predicates r (Units.map c ϖ) * y := by
    rw [← one_mul u, ← differential_order.mul_inverse_eq_one (H := H) r (Units.map c ϖ), mul_assoc _ _ u, eventually_property_c_at_top, mul_assoc, mul_assoc,
      mul_eq_one_comm.1 (differential_order.mul_inverse_eq_one (H := H) (R := F) r (Units.map (c : ℚ →* F) ϖ)), mul_one]
  rw [etale_and_subring, ← mul_assoc, ← mul_assoc u, bounded_height_and_index_main_implication, ← mul_assoc, ← mul_assoc, ← phi_map_matrix_commutes] at i_two_ge_one
  have inv_gamma_mul_eq_one := mem_set_left_cancellation (mem_set_left_cancellation i_two_ge_one (germ_extension_valuation hk₁)) (germ_extension_valuation (Λ := ⊤) (torus_in_group_G (differential_order.mem_torus_iff_diagonal.2
    ⟨_, fun k => ⟨(hV _).2 ⟨_, rfl⟩, (hV _).2 ⟨(ε k)⁻¹.1, rfl⟩⟩, rfl⟩)))
  obtain ⟨y', hy', one_le_y_x, -⟩ := δ.U_has_inverses hy
  obtain ⟨a, ha, -, a1⟩ := mem_set_has_inverse (mem_set_map_matrix hψ inv_gamma_mul_eq_one)
  obtain ⟨u₀, h₀, iterate_three_eq_compose⟩ := peel hψ γ γ₀ proper_subgroup_existence as hy' (mul_mem (mul_mem ha hw) inv_gamma_mul_eq_one) (by
    rw [← one_mul (ψ.mapMatrix y'), ← a1, mul_assoc, ← map_mul, mul_assoc _ y, one_le_y_x, mul_one, map_mul, map_matrix_c_idempotent, e]
    simp only [mul_assoc, one_le_y_x, mul_one])
  have := mul_mem inv_gamma_mul_eq_one iterate_three_eq_compose
  rw [← mul_assoc, mul_assoc _ y, one_le_y_x, mul_one, mul_assoc, ← map_mul] at this
  exact ⟨_, mul_mem (torus_in_group_G (differential_order.mem_T r ϖ)) (mem_G_of_mem_G_prime h₀), this⟩

end almost_complex_lattice_automorphic.torus_integral_analyticity
