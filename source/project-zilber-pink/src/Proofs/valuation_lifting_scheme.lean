import Proofs.adic_valuation_splitting_2
import Proofs.frobenius_valuation_filtration

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_lifting
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat)

def frobenius_condition_valuation_lifting {p : ℕ} (v : transcendental_witness p) (K : IntermediateField ℚ ℂ) : Prop := ∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1
structure filtration_factorization_data {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (p : ℕ) (δ : T.G) (x : T.X) : Prop where
  h_mu_property : hypothesis_structure_nonzero_weights m V p
  etale_and_subring : ∀ (M : ℕ) A, M.Coprime p → A ≤ m.Γ → (∀ g, ∀ γ ∈ D.tag_of M, o.mat g = map_int_to_rat γ.1 → g ∈ A) → m.frame_structure_pade_approximation_main V A
  iso : ∀ (d : ℕ) g, d.Coprime p → multiplier_structure D D d (o.mat g) → m.matroid_isomorphism V m g
  extract_witness_from_existential_bounded_field_degree_framework : ∀ (g : T.G) y, m.triplet_structure V y → ∃ s : ℂˣ, m.triplet_structure V (s • g • y)
  commutator_x : ∃ s Φ I τ, special_point_condition m V p s δ Φ x I τ
  bounded_of_succ : ∃ Δ : Subgroup T.G, (∀ g ∈ Δ, ∃ d : ℕ, d.Coprime p ∧ multiplier_structure D D d (o.mat g) ∧ Eqv d 3 (o.mat g) 1) ∧ is_clearable_by_scaling m V Δ x
def induction_on_is_predicate (S : zeta_measure_structure) (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : nat_le_mul_class D.n) (T : structure_equiv_lift), arithmetic_data_structure_arithmetic_galois_representation_data T D → T.main_structure_graded_algebra_evaluation_complex → T.X → Prop) : Prop :=
  ∀ D 𝔱 T o m x, growth_param_conditions D (arithmetic_data_structure_arithmetic_galois_representation_data.pr o x) 𝔱 → Is o 1 (S.C D) 3 m → m.rational_point_def algebraic_closure_Q_in_C x → P D 𝔱 T o m x
def strong_frobenius_property (S : zeta_measure_structure) : Prop := induction_on_is_predicate S fun D 𝔱 _ o m x => ∀ m₀ : ℕ, 0 < m₀ → ∃ (r N : ℕ) (K : IntermediateField ℚ ℂ), r.Prime ∧
  ¬ r ∣ 3 * m₀ ∧ 0 < N ∧ FiniteDimensional ℚ K ∧ ∀ p, p.Prime → ¬ p ∣ N → ∀ v : transcendental_witness p, (∀ M ∈ matrix_degree_bounded.admissible_moduli D.n p, matrix_degree_bounded.ramification_controlled_set v (S.C D) M 0) ∧
    (frobenius_condition_valuation_lifting v K → ∃ δ, matrix_degree_bounded.span_condition_with_coprimality_and_red v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ filtration_factorization_data o m v.V p δ x)
def crossing_property_valuation_lifting (S : zeta_measure_structure) : Prop := induction_on_is_predicate S fun D 𝔱 _ o m x => ∀ (N : ℕ) (K₁ : IntermediateField ℚ ℂ), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : matrix_degree_bounded.CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : IntermediateField ℚ ℂ)
    (𝒢 : Set (matrix_degree_bounded.tale_data_structure (S.C D) s K N₀)), s.L = H.L ∧ algebraic_group_decomposition.Std H ∧ (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ 0 < N₀ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    matrix_degree_bounded.good_cover_properties (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : transcendental_witness p, frobenius_condition_valuation_lifting v K → ∀ r m₀ δ,
      matrix_degree_bounded.span_condition_with_coprimality_and_red v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) → filtration_factorization_data o m v.V p δ x → IsAdicComplete (Ideal.span {(p : v.V)}) v.V →
        ∃ 𝒜 Φ, matrix_degree_bounded.main_structure_adic_valuation_splitting v (S.C D) s H 𝒜 Φ 𝒢 (o.pr x) (o.mat δ)
def rational_point_property (S : zeta_measure_structure) : Prop := ∀ D c 𝔱 T (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) m, growth_param_conditions D c 𝔱 → Is o 1 (S.C D) 3 m → ∃ x, o.pr x = c ∧ m.rational_point_def algebraic_closure_Q_in_C x

theorem positive_d (D : data_bundle_almost_complex_lattice_automorphic) : multiplier_structure D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by
    simp only [one_apply]; split_ifs <;> simp⟩

theorem main_conclusion_valuation_lifting (S : zeta_measure_structure) (exists_with_subfield_closure : germ_bijection_existence) (rat : rational_point_property S) (sp : strong_frobenius_property S) (cr : crossing_property_valuation_lifting S) : matrix_degree_bounded.main_existence_statement_adic_valuation_splitting S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, h⟩ := exists_with_subfield_closure D 1 (fun _ => D) (fun _ => S.C D) (fun _ => 1) (fun _ => 3) one_pos
    fun _ => ⟨⟨1, positive_d D⟩, three_pos, dvd_rfl⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, h2⟩ := cr D 𝔱 T o m x b hm hx (3 * m₀ * r * N) K₁
    (by have := r1.pos; positivity) fd
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, a1, a2, a3, r1, r2, a_le_t_minus_invR_times_J_with_Q, (dvd_mul_right _ N).trans ackermann_bound_by_A, a7, fun p hp n v => ?_⟩
  have h1 := h1 p hp.out (fun e => n ((e.mul_left _).trans ackermann_bound_by_A)) v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, iterated_power_tower_bounded_height_finiteness⟩ := h1.2 fun a ha => k a (iterate_ack_four_le_ack_six ha)
  exact ⟨_, s2, h2 p n v k r m₀ δ s2 iterated_power_tower_bounded_height_finiteness⟩

end almost_complex_lattice_automorphic.valuation_lifting
