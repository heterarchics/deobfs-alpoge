import Proofs.valuation_lifting_main
import Proofs.adic_completion_induction
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded

def simplified_uniform_bound (Q : ∀ (_ : ℕ) {m : ℕ} {R : Type} [CommRing R], (Fin m → Derivation ℤ R R) → Prop) : Prop :=
  ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R) (d : Fin m → Derivation ℤ R R), p.Prime → weight_decomposition_data.PerfectoidData p t →
    (∀ i j, d i (t j) = if i = j then 1 else 0) → Q p d
def jacobian_det_unit_implies_separation : Prop := simplified_uniform_bound fun p m R _ d => ∀ t : Fin m → R, IsUnit (of fun i j => d i (t j)).det → weight_decomposition_data.frame_structure_pade_approximation_main p t ∧
  ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : R →+* V), IsHausdorff (Ideal.span {(p : V)}) V →
    (∀ f, ¬ IsUnit (x' f - x f)) → (∀ j, x' (t j) = x (t j)) → x' = x
def jacobian_nonvanishing_mod_p : Prop := simplified_uniform_bound fun p m R _ d => ∀ (r : ℕ) (f : Fin r → R) (h : (R ⧸ Ideal.span {(p : R)})ˣ),
  h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) →
  (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale →
    ∃ J : Fin m → Fin r, ¬ (p : R) ∣ (of fun i j => d i (f (J j))).det
def jacobson_radical_condition : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun H c _ => ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k')
  (g : sq_matrix _ R), IsUnit (c.factorial : R) → Lie.is_good_transform H.L g → g.map x ∈ algebraic_group_decomposition.G H ⊤ ⊤ → g.map x' ∈ algebraic_group_decomposition.G H ⊤ ⊤

def type_one_condition (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) : Prop := ∀ a, (∀ y ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D y a) → α *ᵥ a = a
def uniqueness_of_fixed_element : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : D.galois_descent_data_approximation_admissibility), (∀ γ ∈ D.tag_of 3, type_one_condition D (map_int_to_rat γ.1)) ∧ ∀ s y E d d' α β, Frame s y E → multiplier_structure D D d α → multiplier_structure D D d' β →
  type_one_condition D α → type_one_condition D β → E * le_pow_base_bound α = E * le_pow_base_bound β → α = β
def derivation_closure_property_teichmuller_lifting_and_ramification : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) p (v : transcendental_witness p) α, ∀ y ∈ D.X, ∀ γ ∈ D.tag_of 3, matrix_degree_bounded.period_domain_seminorm_axiom_bundle v C α (multiplicative_action_instance γ y) → matrix_degree_bounded.period_domain_seminorm_axiom_bundle v C (α * map_int_to_rat γ.1) y
def spectral_data_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) p (v : transcendental_witness p) r m c 𝔱 δ σ u, p.Prime → 3 < p → matrix_split_data v C r m c 𝔱 δ → multiplier_structure D D p δ → v.near_frobenius_condition σ →
  transpose_2 δ c = c → C.is_Galois_equivariant_pair σ c c u → type_one_condition D δ ∧ ∀ d α, Nat.Coprime d p → multiplier_structure D D d α → ∃ α' β u', multiplier_structure D D d α' ∧ C.is_Galois_equivariant_pair σ (transpose_2 α c) (transpose_2 α' c) u' ∧
    canonical_submodule_pair u u' α α' ∧ β * α = α' * δ ∧ β ∈ complex_matrix_G.theta_submodule D p 3 δ ∧ type_one_condition D β
def diagonal_matrix_factorization : Prop := ∀ D c 𝔱, growth_param_conditions D c 𝔱 → ∃ (d : ℕ) (δ₀ : sq_matrix D.n ℚ), multiplier_structure D D d δ₀ ∧ transpose_2 δ₀ c = c ∧ ∀ p (v : transcendental_witness p) m δ, p.Prime → ¬ p ∣ d →
  toroidal_decomposition_data v 𝔱 m (Complex.I • unit_conjugate c) δ → transpose_2 δ c = c ∧ ∀ (s : CoefficientData) E (k : sq_matrix s.N v.V), Frame s c E → E * le_pow_base_bound δ₀ = k.map (↑) * E →
    ∃ g : sq_matrix s.N v.V, (p : ℂ) • (E * le_pow_base_bound δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def homogeneous_reduction_mod_p : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) p (v : transcendental_witness p) r m c σ, unit_ball_characterization v → v.near_frobenius_condition σ → σ (C.ζ 3) = C.ζ 3 → nonvanishing_existence v C r m c ⊤ →
  ∀ k h, h.IsHomogeneous k → (∃ y, submodule_extension_structure v C h y) → ∃ (k' : ℕ) (h' : MvPolynomial _ ℤ), h'.IsHomogeneous k' ∧
    (∃ y, submodule_extension_structure v C (h'.map (Int.castRingHom _)) y) ∧ ∀ y, submodule_extension_structure v C (h'.map (Int.castRingHom _)) y → submodule_extension_structure v C h y
def interpolation_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (s : CoefficientData) l (H : frobenius_lift_framework.graded_structure s.N l) (p j : ℕ) β y E, s.L = H.L → algebraic_group_decomposition.Std H → p.Prime → 3 < p →
  multiplier_structure D D (p ^ j) β → Eqv p 3 β 1 → Frame s y E → ∃ g ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), E * le_pow_base_bound β = g * E
def inductive_hypothesis_master_bundle : Prop := weight_decomposition_data.inductive_hypothesis_master_statement → weight_decomposition_data.algebra_extension_step → weight_decomposition_data.uniqueness_part_inductive_claim → weight_decomposition_data.valuation_agreement_on_range → weight_decomposition_data.def_covering_existence → derivations_valuations_frobenius.good_point_characterization_derivations_valuations_frobenius → valuation_frobenius_approximation.m_def_5 → jacobian_det_unit_implies_separation → jacobian_nonvanishing_mod_p → jacobson_radical_condition → uniqueness_of_fixed_element → derivation_closure_property_teichmuller_lifting_and_ramification → spectral_data_statement →
  diagonal_matrix_factorization → homogeneous_reduction_mod_p → interpolation_property → ∀ S, valuation_lifting.pairwise_relation_polynomial S

end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
