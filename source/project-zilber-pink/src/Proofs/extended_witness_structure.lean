import Proofs.adic_valuation_system
import Proofs.valuation_ring_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data

variable {p : ℕ} [Fact p.Prime] {v : transcendental_witness p} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {M : ℕ} (a : refined_local_solution_data v C s M) (b : refined_local_solution_data v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (is_pull_family : (B →+* v.V) → vec_2 D.n ℝ → sq_matrix D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def is_algebraic_over_subring_closure_adic_valuation_splitting (f : Fin (C.r 3) → a.R) (r : a.R) : Prop := ∀ (F : Type) [Field F] [CharZero F] (z : a.R →+* F),
  IsAlgebraic (Subring.closure (z '' (Set.range f ∪ {c | ∀ i, a.d i c = 0}))) (z r)
def witness_condition_for_pair (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → sq_matrix s.N b.R),
  ((∀ k r r', is_algebraic_over_subring_closure_adic_valuation_splitting b f (w k r r')) ∧ ∀ j, is_algebraic_over_subring_closure_adic_valuation_splitting b f (b.t j)) ∧
  (∀ x' ψ y β E E', is_pull_family x' y β → a.is_pull_family (x'.comp ι) y E → b.is_pull_family ψ (transpose_2 β y) E' →
    ((p : ℂ) ^ e) • (E' * le_pow_base_bound β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → strict_weight_vanishing c ∧ commutation_scaling_condition s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
def commutation_condition_for_triple {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (e : Fin (C.r 3) → m.κ) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x' y β I τ (ϑ : B →+* derivations_valuations_frobenius.analytic_path_structure T ℂ), is_pull_family x' (o.pr y) (o.mat β) → derivations_valuations_frobenius.bounded_spectrum_degree m v.V y I τ →
    (∀ r, MvPowerSeries.constantCoeff (ϑ r) = x' r) → (∀ j l, ϑ (ι (f j)) * τ (m.z (e l)) = ϑ (ι (f l)) * τ (m.z (e j))) →
    ∀ j l, ϑ (g j) * τ (T.ρ β⁻¹ (m.z (e l))) = ϑ (g l) * τ (T.ρ β⁻¹ (m.z (e j)))
variable (v C s) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l) (𝒜 : ∀ M, Set (refined_local_solution_data v C s M))
structure compatible_family_truncated_gauge_approximation {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (tale_data_structure C s K N)) (r m₀ : ℕ) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D)
    (m : T.main_structure_graded_algebra_evaluation_complex) (e₀ : Fin (C.r 3) → m.κ) : Prop extends good_family_conditions_adic_valuation_splitting v C s H 𝒜 𝒢 r m₀ c 𝔱 where
  h_stab_exists : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ is_pull_family e g, weight_pair_condition a ι is_pull_family g k e i 𝓗 ∧ commutation_condition_for_triple a ι is_pull_family g o m e₀ f ∧ ∀ b ∈ 𝒜 3, ∀ i' f', total_variable_type b i' f' → witness_condition_for_pair a b ι is_pull_family g i' f'
  g_S_bound : ∀ a ∈ 𝒜 3, ∀ i f, total_variable_type a i f → ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k →
    (∃ y, submodule_extension_structure v C (h.map (Int.castRingHom _)) y) → ¬ (p : a.R) ∣ MvPolynomial.aeval f h
  exp : ∀ a ∈ 𝒜 3, ∀ i f, total_variable_type a i f → ∀ x y E I τ, a.is_pull_family x (o.pr y) E → derivations_valuations_frobenius.bounded_spectrum_degree m v.V y I τ → ∃ Θ : a.R →+* derivations_valuations_frobenius.analytic_path_structure T ℂ,
    (∀ r, derivations_valuations_frobenius.lifting_data_pade_approximation_main v.V (Θ r) ∧ MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (e₀ l)) = Θ (f l) * τ (m.z (e₀ j))
variable {v C s H 𝒜} {Φ : ∀ {M} (a : refined_local_solution_data v C s M), (a.R →+* a.R) → sq_matrix s.N a.R}
theorem combine_structures_yields_result {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (tale_data_structure C s K N)} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {r m₀ e₀ c 𝔱 δ}
    (F : compatible_family_truncated_gauge_approximation v C s H 𝒜 𝒢 r m₀ c 𝔱 o m e₀) (G : lift_compatibility_conditions v C s H 𝒜 Φ c δ) : full_system_conditions v C s H 𝒜 Φ 𝒢 r m₀ c 𝔱 δ :=
  { F.togood_family_conditions_adic_valuation_splitting, G with
    phi := fun M a h => ⟨(F.dom M a h).1, (F.dom M a h).2, G.epsilon_lift_property M a h⟩
    sig := fun σ σ' M y y' u h1 h2 h3 a ha => by
      obtain ⟨b, hb, ι, ⟨c, hc, j, s1, s2⟩, h⟩ := F.conjugation_by_automorphism_trivial_weight σ σ' M y y' u h1 h2 h3 a ha
      exact ⟨b, hb, ι, fun i => ⟨(congrArg ι (s1.1 i).1).symm.trans (s2.1 i).1,
        fun r => (congrArg ι ((s1.1 i).2 r)).symm.trans ((s2.1 i).2 r)⟩, G.iso M a ha b hb c hc ι j s1 s2, h⟩
    uniform_stability_bound := F.h_stab_exists.imp fun _ h M j 𝓗 h1 a ha i f h2 => by
      obtain ⟨B, r, ι, is_pull_family, e, g, h, -, h'⟩ := h M j 𝓗 h1 a ha i f h2
      refine ⟨B, r, ι, is_pull_family, e, g, h, fun b hb i' f' h3 => ?_⟩
      obtain ⟨e, n, u, w, -, k⟩ := h' b hb i' f' h3
      exact ⟨e, n, u, w, k⟩ }

end almost_complex_lattice_automorphic.matrix_degree_bounded
