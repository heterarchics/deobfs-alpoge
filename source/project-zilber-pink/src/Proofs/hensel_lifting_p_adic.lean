import Proofs.galois_approximation_equivalence
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.hensel_lift_consistency
import Proofs.tower_positive_condition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound renaming_disjoint_prop structure_main_conditions local_data_structure_local_embedding_approximation_2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L N d k : ℕ} {α β : sq_matrix D.n ℚ} {y y' : vec_2 D.n ℝ} {E E' : symplectic_change_of_basis e}
  {κ κ' : sq_matrix D.n (contraction_like_map p)}
section
variable {a a' : partition_data e L} {ξ index_map_2 Γ}
variable (leaf_2 : loc_global_hypotheses) {φ : a.R →+* a.R} (l : matrix_degree_bounded.Lift a φ) {x : a.R →+* e.W}
include leaf_2 l
end
variable {a a' : partition_data e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : multiplier_structure D D p e.δ ∧ renaming_disjoint_prop e.w D e.δ) (m : a ∈ e.𝒜 3) (l : matrix_degree_bounded.Lift a φ)
  (f : matrix_degree_bounded.strict_weight_vanishing (e.Φ a φ))
include h3 hδ m l f
variable (implies_E : almost_complex_lattice_automorphic.E.is_constructible_curve D) (m' : a' ∈ e.𝒜 3)
include implies_E m'
omit h3 hδ m l f implies_E m' in
theorem hensel_lifting_p_adic_conjugation_step (leaf_2 : loc_global_hypotheses) (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (approximation_main_estimate : auxiliary_field_reduction) (scaling_factor_existence : step7_existence_of_E0) (adic_lifting_extension_main_conclusion : step9_adic_completeness_transfer) (trace_divisibility_bound : step10_commutation_factorization) : step11_p_adic_conjugation_property := fun D 𝒞 g s => by
  obtain ⟨c1, _, scaling_factor_existence⟩ := scaling_factor_existence D 𝒞 g s
  obtain ⟨c2, -, adic_lifting_extension_main_conclusion⟩ := adic_lifting_extension_main_conclusion D 𝒞 g s
  obtain ⟨abs_le_one_cases, -, trace_divisibility_bound⟩ := trace_divisibility_bound D 𝒞 g s
  obtain ⟨main_result_step_three, -, K⟩ := strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 (modulus_exponent_shifted.tale_main_theorem ty nat gl_int_to_matrix_R)) D 𝒞 g s
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three, by omega, fun p _ e u l N α h_mu_property => ?_⟩
  have c := Nat.coprime_one_left p
  have one : matroid_structure_entropy_decomposition_determinant_4 D p 1 := ⟨1, c, positive_d⟩
  replace K : modulus_exponent_shifted.hensel_lift_structure p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, etale_and_subring, -⟩, scaling_factor_existence⟩ := scaling_factor_existence p e u (by omega)
  replace adic_lifting_extension_main_conclusion := adic_lifting_extension_main_conclusion p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, h_height_bound_17, -⟩ := id h_mu_property
  replace trace_divisibility_bound := trace_divisibility_bound p e u (by omega) N α D.y₀ 1 1 α h_mu_property one one (by simp) hα 1 c
  have implies_E := (approximation_main_estimate D _ s e.tower_one_lower_bound).1
  obtain ⟨-, P, -, w_param_2, -⟩ := leaf_2.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.full_system_cond.cover 1 (transpose_2 1 D.y₀) c (by rw [hom_identity_action]; exact convergence_from o₁)
  obtain ⟨φ₀, l₀⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.full_system_cond.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.full_system_cond.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c positive_d u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.full_system_cond.cover 1 (transpose_2 α (transpose_2 1 D.y₀)) c (by rw [hom_identity_action]; exact convergence_from h_height_bound_17)
  obtain ⟨φ₁, l₁⟩ := modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := trace_divisibility_bound a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, index_map_2, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.full_system_cond.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← pfaffian_as_determinant_of_submatrix, RingHom.comp_apply, ← map_commutes_with_special_element]
    exact ((adic_lifting_extension_main_conclusion a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, span_inclusion, rfl, rfl, t⟩ := trace_divisibility_bound a m a' m' ξ index_map_2 E E' o o'
  obtain ⟨embed_to_r_vector, h_lifted_char_poly, cm, -, off, -⟩ := adic_lifting_extension_main_conclusion a m a' m' N _ U x x' Γ fa
  have z_mul_J_mem_adjoin : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp span_inclusion
  obtain ⟨_, _, v, t'⟩ := off _ z_mul_J_mem_adjoin
  obtain ⟨w, ε, k, h_radius_3, h_eps_prop_2, -, ex_witness⟩ := scaling_factor_existence 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => inclusion_map_injective_pade_approximation_main e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := galois_descent leaf_2 l K m f fun G b => relation_transfer_via_unit h_radius_3.1 h_eps_prop_2 (diagonal_satisfies_relation _) (ex_witness G b)
  obtain ⟨h', b'⟩ := galois_descent leaf_2 l' K m' f' (x := z.comp x') fun G b' => cancel_2 (quotient_ker_map_first h_lifted_char_poly z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (is_unit_mod_p_adic q t1 t).ne_zero (((int_to_complex_vec e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P w_param_2 b b') ▸ relation_mul_limit_integral_valuation (quotient_ker_map_first (quotient_ker_map_first h_lifted_char_poly z) _) (quotient_ker_map_first (shifted_value.1 f) _))
  exact ⟨submatrix_is_type_A implies_E t t' v, pair_with_shift K.hp.2 etale_and_subring.del m l f implies_E m' (equiv_of_eqv hasDerivAt_product_scaled ev) t fun r k => by
    have := valuation_commutes_with_ring_hom (e.ι.comp z) U.j x x' Γ r
    rw [z_mul_J_mem_adjoin] at this
    rw [← this, krull_intersection_zero U.pad fun i => embed_to_r_vector i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    eta2_over_eta3_cubed K.hp.2 etale_and_subring.del m l f implies_E m' leaf_2 l' f' t h h' (cm _ _ z _ _ P w_param_2 b b')⟩
end almost_complex_lattice_automorphic.pade_approximation_main.general_block_matrix
