import Proofs.valuation_ring_hom
import Proofs.bounded_field_degree_2
import Proofs.uniform_property_levels
import Proofs.sieve_level_induction
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition MvPolynomial
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L L' N d : ℕ} {a a' : refined_local_solution_data e.w 𝒞 e.s L}
  {b b' : refined_local_solution_data e.w 𝒞 e.s L'} {κ κ' : sq_matrix D.n (contraction_like_map p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : sq_matrix e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : sq_matrix D.n ℚ}
variable (h3 : 3 < p) (m : κ ∈ unit_approximation_set D p 3) (m' : κ' ∈ unit_approximation_set D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (m_divisible_by_three : 3 ∣ L') (h : multiplier_structure D D d α)
  (h' : multiplier_structure D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * semiconj_map p α = semiconj_map p α' * κ)
include h3 m m' c l m_divisible_by_three h h' o o' t
omit h3 m m' c l m_divisible_by_three h h' o o' t
theorem level_2_base_change_property_holds : level_2_base_change_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( sieve_primes_gt_three.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨valuation_condition_preserved_under_ring_hom β, valuation_condition_reflected_by_injective_ring_hom β, fun s r h i f t =>
  dvd_lift_of_regular s r i _ (valuation_commutes_with_ring_hom β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => strong_valuation_condition_preserved_under_ring_hom β h, fun P => ⟨strong_implies_weak_valuation_condition P h, extract_gamma_property (strong_implies_weak_valuation_condition P h)⟩,
    fun _ c => replace_kappa c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l m_divisible_by_three m k k' o o' t => property_transfer_via_U_j h3 m m' c l m_divisible_by_three k k' o o' t h⟩⟩)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
