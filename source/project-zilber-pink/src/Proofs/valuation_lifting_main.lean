import Proofs.approximate_eigen_valuation
import Proofs.galois_wronskian_integrality
import Proofs.valuation_lifting_scheme

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_lifting
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.matrix_degree_bounded almost_complex_lattice_automorphic.valuation_frobenius_approximation

def linear_constraints {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (ε : m.κ ≃ Fin (C.r 3)) : Prop :=
  good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) T.k ∧ ∃ a : ℂ, ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = a * C.θ 3 y (ε i)
def weight_lattice_compatibility (s : CoefficientData) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ) : Prop := s.L = H.L ∧ algebraic_group_decomposition.Std H ∧ ∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)
structure valuation_compatibility_structure {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (𝔱 : nat_le_mul_class D.n) {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) {p : ℕ} (v : transcendental_witness p) (K : filtration_structure_filtration_weight_decomposition) (r m₀ : ℕ)
    (δ : T.G) : Prop where
  one : frobenius_condition_valuation_lifting v K
  int_to_rat_coe : norm_bounded_by_p_adic_valuation_galois_2 v
  distance_bound_for_approximants_probabilistic_independence_bounds : r.Coprime p ∧ m₀.Coprime p
  M_of : span_condition_with_coprimality_and_red v C r (3 * m₀) (o.pr x) 𝔱 (o.mat δ)
  existence_bounded_morphism : filtration_factorization_data o m v.V p δ x
  relation_B_unique : complex_matrix_G.stability_structure v C o m δ
def main_statement (S : zeta_measure_structure) : Prop := induction_on_is_predicate S fun D 𝔱 _ o m x => ∀ ε, linear_constraints (S.C D) o m ε → ∀ (N : ℕ) (K₁ : filtration_structure_filtration_weight_decomposition), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : filtration_structure_filtration_weight_decomposition) (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), weight_lattice_compatibility s H μ ∧ 0 < N₀ ∧
    N ∣ N₀ ∧ K₁ ≤ K ∧ good_cover_properties (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : transcendental_witness p) r m₀ δ, valuation_compatibility_structure (S.C D) 𝔱 o m x v K r m₀ δ →
      ∃ 𝒜, compatible_family_truncated_gauge_approximation v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm
def pairwise_relation_polynomial (S : zeta_measure_structure) : Prop := induction_on_is_predicate S fun D 𝔱 _ o m x => ∀ ε, linear_constraints (S.C D) o m ε → ∀ (s : CoefficientData) l (H : frobenius_lift_framework.graded_structure s.N l) μ N₀ K
  (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), weight_lattice_compatibility s H μ → 0 < N₀ → good_cover_properties (S.C D) s 𝒢 → ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ →
    ∀ (v : transcendental_witness p) r m₀ δ, valuation_compatibility_structure (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, compatible_family_truncated_gauge_approximation v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, lift_compatibility_conditions v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

theorem main_theorem_valuation_lifting (S : zeta_measure_structure) (all : is_valid_section S) (exists_with_subfield_closure : galois_analytic_division_framework.existence_claim_2) (rat : rational_point_property S) (sp : strong_frobenius_property S) (relation_B_unique : complex_matrix_G.asymptotic_quotient) (height_bind_le : main_statement S) (phi : pairwise_relation_polynomial S) :
    global_system_existence S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, m, hm, wt, ε, a, ha⟩ := exists_with_subfield_closure D (S.C D) 3 three_pos dvd_rfl
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨K₂, h_k2, N₂, shift_two, h3⟩ := relation_B_unique S all D _ 𝔱 3 T o m b three_pos dvd_rfl hm rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, h2⟩ := height_bind_le D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ (3 * m₀ * r) (K₁ ⊔ K₂)
    (by have := r1.pos; positivity) inferInstance
  obtain ⟨N₁, n1, h4⟩ := phi D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh a_le_t_minus_invR_times_J_with_Q a7
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh.1, sh.2.1, sh.2.2, r1, r2, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, a7, N * N₂ * (N₀ * N₁), by positivity, fun p hp n v => ?_⟩
  simp only [hp.out.dvd_mul, not_or] at n
  have h1 := h1 p hp.out n.1.1 v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, iterated_power_tower_bounded_height_finiteness⟩ := h1.2 fun a ha => k a (iterate_ack_four_le_ack_six (le_sup_left (a := K₁) ha))
  refine ⟨_, s2, fun int_to_rat_coe => ?_⟩
  obtain ⟨j, A, e⟩ := s2.opaque_composition_claim.2.2.1
  have g : valuation_compatibility_structure (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, int_to_rat_coe, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans ackermann_bound_by_A)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans ackermann_bound_by_A)).symm⟩, s2, iterated_power_tower_bounded_height_finiteness,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (iterate_ack_four_le_ack_six (le_sup_right (a := K₁) ha))) δ ⟨s2.opaque_composition_claim.1, s2.opaque_composition_claim.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.opaque_composition_claim.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, combine_structures_yields_result F G⟩

end almost_complex_lattice_automorphic.valuation_lifting
