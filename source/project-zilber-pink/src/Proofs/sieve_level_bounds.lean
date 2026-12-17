import Proofs.sieve_main_structure
import Proofs.bounded_field_degree_2
import Proofs.standard_height_graded_ring
import Proofs.uniform_property_levels
import Proofs.hensel_lift_consistency
import Proofs.sieve_level_induction
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing MvPowerSeries
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
theorem sieve_bound_30k {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {Q : ∀ {n l : ℕ}, frobenius_lift_framework.graded_structure n l → ℕ → algebraic_group_decomposition.lie_algebra_basis_structure l → Prop} (h : algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) Q) : sieve_level_predicate (term_lkhxgh := (Nat.mul 30 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2))) (Sₜ := s_t_type) fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem sieve_bound {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {Q : ∀ (_ : ℕ) {n l : ℕ}, frobenius_lift_framework.graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop} (h : prime_bounded_dot_product_condition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) Q) :
    sieve_level_predicate (term_lkhxgh := (Nat.mul 810000 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) n_dim_2))) (Sₜ := s_t_type) fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.sieve_level_predicate.up ( (sieve_bound_30k h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ hasDerivAt_product_scaled l (wt_mu_dot_product_bound e.toapprox_condition_A)⟩)
theorem sieve_bound_loc_30k {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : local_condition_lift (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) Q) : sieve_level_predicate (term_lkhxgh := (Nat.mul 30 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2))) (Sₜ := s_t_type) fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h g.toapprox_condition_A; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem sieve_bound_disc_30k {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop} (h : tower_positive_condition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) Q) : sieve_level_predicate (term_lkhxgh := (Nat.mul 30 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2))) (Sₜ := s_t_type) fun e => ∃ c, Q e c :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
theorem tale_main_theorem (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) (fb : teichmuller_lift_step2) (w : loc_global_hypotheses) : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X.sieve_level_predicate.up ( ((sieve_bound (modulus_exponent_shifted.tale_main_theorem ty nat gl_int_to_matrix_R)).tower_le_prod ((sieve_bound fb).tower_le_prod
  (sieve_bound_30k algebraic_group_decomposition.graded_ring_existence))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (factorial_invertible_in_subring_bounded w l j h)).2.1⟩)
variable {L L' d : ℕ} {a : refined_local_solution_data e.w 𝒞 e.s L} {b : refined_local_solution_data e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : sq_matrix e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : sq_matrix D.n ℚ}
namespace hensel_lift_structure
variable (κ : hensel_lift_structure e)
include κ
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : subspace_data_structure p I π) (m : cell_lifting_data (Ideal.span {π}) x x')
include P m
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end
section
variable (P : p_adic_complete_regular p A) (l : Lift p φ)
include P l
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : multiplier_structure D D d α) (o : Over a b η g α)
include hb c h o
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end hensel_lift_structure
theorem top_level_sieve_implies_level_5_lift (k : sieve_level_predicate (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) hensel_lift_structure) : level_5_lift_equivalence_property := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.equiv_composition_iff ha P l hb c h o, fun _ _ _ _ P m => κ.equiv_transform_under_composition ha P m hb o⟩)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
