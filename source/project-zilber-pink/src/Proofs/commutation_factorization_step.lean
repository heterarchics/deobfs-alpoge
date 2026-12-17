import Proofs.reindex_polynomial_lifting
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition
import Proofs.tale_lifting_adic
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.N
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A
open data_bundle_almost_complex_lattice_automorphic hiding mk
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over)
open MvPolynomial (eval₂Hom)
open Ideal.Quotient (mk)
section
variable {p m n l : ℕ} {W A : Type} [CommRing W] [CommRing A] {U : presentation_data_pade_approximation_main p W m} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {g g' G G' : sq_matrix n A}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L L' L'' d j N : ℕ} {a a' : partition_data e L} {b b' : partition_data e L'} {c : partition_data e L''}
  {α α' β β' : sq_matrix D.n ℚ} {U : p_ring e} {A : Type} [CommRing A] {y y' y'' : vec_2 D.n ℝ} {k k' : sq_matrix D.n (contraction_like_map p)} {E E' : symplectic_change_of_basis e}
  {ξ : a.R →+* e.w.V} {index_map_2 : a'.R →+* e.w.V} {Γ : sq_matrix e.s.N e.w.V} {η : b.R →+* a.R} {η' : b'.R →+* a'.R}
  {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
variable (κ : X.hensel_lift_structure e) (m_divisible_by_three : 3 ∣ L)
include κ m_divisible_by_three
omit m_divisible_by_three
variable (ha : a ∈ e.𝒜 L)
include ha
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g β)
include hb o
omit o
variable (ha' : a' ∈ e.𝒜 L) (hb' : b' ∈ e.𝒜 L') (g_inverse_lipschitz : p_henselian_dual_basis) {x : a.R →+* U.S} {x' : a'.R →+* U.S} {G : sq_matrix e.s.N U.S}
include ha' hb' g_inverse_lipschitz m_divisible_by_three
omit κ ha hb ha' hb' g_inverse_lipschitz m_divisible_by_three
theorem main_result_wrapper_3 (leaf_2 : loc_global_hypotheses) (quarter_min : theta_functoriality) (e1 : p_henselian_ring_conditions) (e2 : p_henselian_separation_property) (g_inverse_lipschitz : p_henselian_dual_basis) (approximation_main_estimate : auxiliary_field_reduction) (adic_lifting_extension_main_conclusion : step9_adic_completeness_transfer) : step10_commutation_factorization := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  (((tale_main_theorem leaf_2).tower_le_prod (Q := fun {D _ _ _} _ => almost_complex_lattice_automorphic.E.is_constructible_curve D) (base_case_30_times_one fun D _ _ _ e s _ => (approximation_main_estimate D _ s e.tower_one_lower_bound).1)).tower_le_prod adic_lifting_extension_main_conclusion).mono
    fun {D _ p _} e ⟨⟨κ, implies_E⟩, adic_lifting_extension_main_conclusion⟩ N α y β β' α' ⟨_, M₀, c₀, b, hb, b', hb', U, x, x', Γ, fa, z, s, t⟩ ⟨d, cd, h⟩ ⟨d', h_cont_diff_4, h'⟩ r r'
      M countable_mv_polynomial a ha a' ha' ξ index_map_2 E E' u u' => by
  obtain ⟨d, cd, h, h'⟩ : ∃ d, Nat.Coprime d p ∧ multiplier_structure D D d β ∧ multiplier_structure D D d β' :=
    ⟨_, cd.mul_left h_cont_diff_4, X.relation_multiplicative_in_degree h h'.1, mul_comm d' d ▸ X.relation_multiplicative_in_degree h' h.1⟩
  obtain ⟨L, supported_by_K_only, l, l'⟩ : ∃ L, Nat.Coprime L p ∧ 3 * M₀ ∣ 3 * L ∧ M * d ^ 2 ∣ L :=
    ⟨_, c₀.mul_left (countable_mv_polynomial.mul_left (cd.pow_left 2)), mul_dvd_mul_left 3 (dvd_mul_right _ _), dvd_mul_left _ _⟩
  rw [← hom_composition_action, r, hom_composition_action] at u'
  obtain rfl : β' * α * β⁻¹ = α' := by rw [← r, mul_assoc, right_inv_2 h, mul_one]
  obtain ⟨r, -, _, _, v, v', -⟩ := id t
  obtain ⟨c, m, η, g, θ, f, ζ, _, o, q, s₁, rfl, v⟩ := block_to_move_alt κ (ξ := z.comp x) hb ha countable_mv_polynomial cd h supported_by_K_only l l' v u
  obtain ⟨c', m', η', g', θ', f', ζ', _, o', q', s₂, rfl, v'⟩ := block_to_move_alt κ (ξ := z.comp x') hb' ha' countable_mv_polynomial cd h' supported_by_K_only l l' v' u'
  obtain ⟨T, π, x₁, x₂, w, hm, good_dim, k₁, k₂, rfl, rfl, rfl⟩ : ∃ (T : p_ring e) (π : _) (x₁ : c.R →+* T.S) (x₂ : c'.R →+* T.S) (w : T.S →+* e.W),
      parabolic_automorphism_structure U T π ∧ T.data_structure_height_bounds_and_theta_series_approximation ∧ π.comp x = x₁.comp η ∧ π.comp x' = x₂.comp η' ∧ w.comp π = z ∧ w.comp x₁ = ζ ∧ w.comp x₂ = ζ' := by
    obtain ⟨T₁, π₁, x₁, w₁, h1, -, matrix_right_inverse, rfl, rfl⟩ := ext κ m hb o quarter_min e1 x z ζ s₁
    obtain ⟨T, π, x₂, w, h2, good_dim, matrix_left_inverse, rfl, rfl⟩ := ext κ m' hb' o' quarter_min e1 (π₁.comp x') w₁ ζ' s₂
    exact ⟨T, _, π.comp x₁, x₂, w, h1.comp h2, good_dim, congrArg π.comp matrix_right_inverse.symm, matrix_left_inverse.symm, rfl, rfl, rfl⟩
  have s : w ∈ T.poly_degree_bound_structure := (hm.pair_element w).symm.trans s
  have fa := (adic_lifting_extension_main_conclusion M₀ c₀ b hb b' hb' N _ U x x' Γ fa).2.2.2.2.2.1 T π hm
  change principal_element_conditions e N b b' _ α y ((e.ι.comp w).comp (π.comp x)) ((e.ι.comp w).comp (π.comp x')) ((Γ.map π).map (e.ι.comp w)) at t
  rw [k₁, k₂] at fa t
  have m_divisible_by_three := dvd_mul_right 3 L
  have l' : 3 * M * d ^ 2 ∣ 3 * L := by rw [mul_assoc]; exact mul_dvd_mul_left 3 l'
  have := NeZero.of_pos (Nat.mul_pos three_pos (X.coprime_implies_positive_sieve_and_relation_foundation supported_by_K_only))
  obtain ⟨_, etale_and_subring, k, fa⟩ := main_lifting_existence_adic_topology_tale_lifting κ m_divisible_by_three m hb m' hb' g_inverse_lipschitz (dvd_mul_right _ _) o o' good_dim fa fun z j =>
    ⟨factor_through_extension κ m e1 e2 g_inverse_lipschitz good_dim s v z j, factor_through_extension κ m' e1 e2 g_inverse_lipschitz good_dim s v' z j⟩
  have t := compose_over_data κ m_divisible_by_three o o' (dvd_mul_right _ _) v v' t congruent_mod_N_refl (factorial_power_bound_inductive_growth_and_conjugacy_bounds (x := x₁) (x' := x₂) (e.ι.comp w) _ _)
  obtain ⟨_, _, -, t'⟩ := (adic_lifting_extension_main_conclusion L supported_by_K_only c m c' m' N _ _ _ _ _ fa).2.2.2.2.1 _ (main_result s)
  obtain ⟨_, e', t', -⟩ := exists_beta_compatibility t' v v'
  obtain rfl := alpha_injectivity κ m_divisible_by_three implies_E t t' e'
  obtain ⟨_, _, fa⟩ := existence_of_lifted_over_data_with_compatibility κ m_divisible_by_three m ha m' ha' g_inverse_lipschitz cd l' h h' q q' r r' fa t'.2.1
  exact ⟨_, _, _, _, fa, w, s, rfl, rfl, transfer_over_coprime κ m_divisible_by_three cd l' h h' q q' r r' t congruent_mod_N_refl (factorial_power_bound_inductive_growth_and_conjugacy_bounds (x := x₁) (x' := x₂) (e.ι.comp w) _ _)⟩)
end almost_complex_lattice_automorphic.pade_approximation_main.N
