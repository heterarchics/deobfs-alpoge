import Proofs.local_global_transfer
import Proofs.bounded_field_degree_2
import Proofs.hensel_teichmuller_lift_steps
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open Lie (is_good_transform)
open frobenius_lift_framework (graded_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over renaming_disjoint_prop)
open Ideal (mem_span_singleton)
section
variable {P : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop}
  {Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → Prop}
theorem base_case_30_times_one (h : ∀ D C p [Fact p.Prime] (e : p_adic_data_structure D C p), Top.is_zero_or_monomial D → 3 < p → Q e) : tower_positive_condition (term_lkhxgh := (Nat.mul 30 (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1))) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem inductive_step_combine_two {n_dim_2 term_jgvlvl : ℕ} {s_t_type s_t : fast_growing_bounds_algebraic.Y.bound_predicate} (h : tower_positive_condition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) P) (k : tower_positive_condition (term_lkhxgh := term_jgvlvl) (Sₜ := s_t) fun e _ => ∀ c, P e c → Q e) : tower_positive_condition (term_lkhxgh := (Nat.mul 30 (Nat.add (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2) term_jgvlvl))) (Sₜ := (s_t_type).tower_le_prod (s_t)) fun e _ => Q e := fun D C g s =>
  let (.intro (b := _) c ⟨_, h⟩) := h D C g s
  let (.intro (b := _) c' ⟨_, k⟩) := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem strengthen_to_pade_approximation_main_2 {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : local_condition_lift (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) P) : tower_positive_condition (term_lkhxgh := (Nat.mul 30 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2))) (Sₜ := s_t_type) fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toapprox_condition_A).compose_bounded_search_witness fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg local_data_structure_weight_decomposition_proximity.toapprox_condition_A u) l⟩
theorem strengthen_to_pade_approximation_main_3 {n_dim_2 : ℕ} {s_t_type : fast_growing_bounds_algebraic.Y.bound_predicate} {P : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop} (h : prime_bounded_dot_product_condition (term_lkhxgh := n_dim_2) (Sₜ := s_t_type) P) :
    local_condition_lift (term_lkhxgh := (Nat.mul 30 (Nat.add (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) n_dim_2))) (Sₜ := s_t_type) fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).compose_bounded_search_witness fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (dot_product_bounded_by_one e.toapprox_condition_A)⟩
variable {p : ℕ}
section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : presentation_data_pade_approximation_main p W m}
variable (w : growth_condition_siegel_parabolic_covering p W)
include w
end
section
variable {n l m m' : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {g g' G G' G'' : sq_matrix n A} {φ : A →+* A}
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {α β : sq_matrix D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : partition_data e L} {b : partition_data e L'} {κ : sq_matrix D.n (contraction_like_map p)} {y : vec_2 D.n ℝ}
end almost_complex_lattice_automorphic.pade_approximation_main
