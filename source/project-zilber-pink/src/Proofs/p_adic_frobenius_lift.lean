import Proofs.p_adic_valuation_galois_2
import Proofs.bounded_field_degree_2
import Proofs.hensel_teichmuller_lift_steps
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix MvPowerSeries
open frobenius_lift_framework (graded_structure)
section
variable (p : ℕ) {n l m : ℕ} (H : graded_structure n l) (μ : Fin l → ℤ) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) {A R : Type} [CommRing A] [CommRing R]
end
def uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.Y.bound_predicate) (Q : ∀ {p : ℕ} (e : Loc p), PerfectoidData e → ℕ → Prop) : Prop := local_condition_lift (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem uniform_property_def_p_adic_valuation_galois_2.up {pad_dim term_lkhxgh shift_le_out_inst : ℕ} {Sₜ s_t_2 : fast_growing_bounds_algebraic.Y.bound_predicate} {Q} (shift_le_inst : uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := pad_dim) (Sₜ := s_t_2) Q) [h_eq_10 : fast_growing_bounds_algebraic.Y.shift_le_out Sₜ s_t_2 shift_le_out_inst]
    [fast_growing_bounds_algebraic.Y.Le (Nat.add pad_dim shift_le_out_inst) term_lkhxgh] : uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) Q := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.local_condition_lift.up shift_le_inst
def base_nonempty_property : Prop := local_condition_lift (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => Nonempty (PerfectoidData e)
def level_one_frobenius_property : Prop := uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ subspace_data_structure p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.set_indicator_representation d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.set_indicator_representation d t ev → ev y = 0) → y = 0
def level_one_integral_property : Prop := uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def level_one_matrix_factorization_p_adic_valuation_galois_2 : Prop := uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} _ r _ => ∀ n (c : sq_matrix n r.O) (B B' : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : sq_matrix n (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 _), c = c₀.map r.ι
def level_one_power_series_property : Prop := uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e r _ => ∃ (φ₂ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* _) (embed_single_coord : Fin 2 → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (pr : Fin 2 → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W)
  (β : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 2 e.W →+* PowerSeries r.O), frobenius_lift_condition_p_adic_valuation_galois_2 p e.sigma_on_W φ₂ ∧ truncation_cone_approximation p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (embed_single_coord 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (embed_single_coord i) = (embed_single_coord i).comp φ₂ ∧ constantCoeff.comp (embed_single_coord i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (embed_single_coord i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff
def level_three_pair_property : Prop := prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : sq_matrix n A), p_adic_complete_regular p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (exponent_q_P φ G γ N) ∧
    (∀ k, weight_condition_and_lattice_diff H Λ k → strict_weight_vanishing H μ γ → (strict_weight_vanishing H μ (k * γ) ↔ strict_weight_vanishing H μ k)) ∧
    ∀ m (ψ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds m A) G₁ galois_group_eq Γ, frobenius_lift_condition_p_adic_valuation_galois_2 p φ ψ → is_good_embedding_p_adic_galois_framework p H μ Λ ψ G G' γ G₁ galois_group_eq Γ → Pair p H μ Λ ψ N G₁ galois_group_eq Γ ∧
      G₁.map constantCoeff = G ∧ galois_group_eq.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def level_two_local_ring_property_p_adic_valuation_galois_2 : Prop := algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], algebraic_group_decomposition.base_change_data c (⊤ : Subring A) → ∀ g : sq_matrix _ A,
  weight_condition_and_lattice_diff H Λ g → algebraic_group_decomposition.comparison_condition (IsLocalRing.maximalIdeal A) g 1 → g ∈ algebraic_group_decomposition.G H Λ ⊤
def level_3_lifting_property : Prop := prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : sq_matrix n B), p_adic_complete_regular p B → Lift p φ →
  prime_power_divisibility_property p B → Pair p H μ Λ φ N G G' Γ → IsUnit (restricted_submatrix_determinant H μ G) → IsUnit (restricted_submatrix_determinant H μ G') →
  ∃ Z, main_arithmetic_geometry_results H μ Λ Z ∧ strict_weight_vanishing H μ (ex H ((p : B) • Z) * exponent_q_P φ G Γ N)
variable {p : ℕ} (e : Loc p)
def level_2_lifting_property : Prop := uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e r c => ∀ Λ b, (∀ h, e.full_theorem_hypotheses_bundle Λ e.μ b h → ∃ k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring, ∃ G, e.unit_congruence_pair Λ b (h * k) G) ∧
  (∀ h G, e.unit_congruence_pair Λ b h G → b ∈ algebraic_group_decomposition.G e.H Λ ⊤ → e.full_theorem_hypotheses_bundle Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.full_theorem_hypotheses_bundle Λ e.μ b h → e.unit_congruence_pair Λ b h G₀ → e.unit_congruence_pair Λ b h' G₀' → e.spectral_gap_data N (h⁻¹ * h') →
    ∃ G G' Γ, iterated_pair_data e r Λ N b h h' G G' Γ ∧ filtered_ring_structure_witt_verschiebung_filtration (c * p) G ∧ filtered_ring_structure_witt_verschiebung_filtration c Γ
def level_4_lifting_property_with_degree_bound : Prop := ∀ c₀ : ℕ, uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds c₀) fun {p} e r c => ∀ Λ N b h h' G G' Γ, iterated_pair_data e r Λ N b h h' G G' Γ →
  ∃ j, r.cross_term_type Λ j (exponent_q_P r.φ₁ G Γ N) ∧ (filtered_ring_structure_witt_verschiebung_filtration (c₀ * p) G → filtered_ring_structure_witt_verschiebung_filtration c₀ Γ → j ≤ c * p ^ N)
def lifting_property_level_4_top : Prop := uniform_property_def_p_adic_valuation_galois_2 (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : matrix_inverse_data _ m R) x G₂ (G : sq_matrix _ (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) g, a.base_change_data p e.H e.μ ⊤ →
  a.theta_function_properties_trace_identities_and_valuation_bounds p → fixes_low_vectors r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.is_good_transform e.H.L g →
  index_type_third_coproduct p e.H e.μ ⊤ G → is_eisenstein_conjugate p e.H a r.φ x G₂ → commutes_with_all_tovs r.φ (G.map r.ι) G₂ g → ∃ f k, compatible_family_truncated_gauge_approximation p e.H e.μ ⊤ a r.φ₁ G f k ∧
    weight_decomposition_data e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
