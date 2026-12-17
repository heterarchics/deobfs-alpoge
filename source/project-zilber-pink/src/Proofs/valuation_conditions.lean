import Proofs.height_ratio_transfer
import Proofs.p_adic_transfer_properties
import Proofs.derivation_teichmuller
import Proofs.dense_approximation_conditions
import Proofs.valuation_linear_decomposition
import Proofs.integral_extn_automorphism

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation Matrix MvPowerSeries
open matrix_degree_bounded (transcendental_witness multiplier_structure bounded_prime_predicate toroidal_decomposition_data good_submodule_condition map_int_to_rat le_pow_base_bound transpose_2 admissible_moduli has_good_index matrix_inverse_data shift_le_out submodule_extension_structure ramification_controlled_set chain_and_tails_property mellin_transform_zeta nonvanishing_existence valuation_uniqueness_implies_alpha_existence span_condition_with_coprimality_and_red CoefficientData tale_data_structure good_cover_properties Frame)
open complex_matrix_G (theta_submodule integral_inverse_pair descent_data_centralizer_adjoin_approximation)
open valuation_lifting (linear_constraints weight_lattice_compatibility valuation_compatibility_structure filtration_factorization_data)
section
variable (b b' : ℕ) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) {T : structure_equiv_lift} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex)
def main_hypothesis_conjunction_valuation_frobenius_approximation : Prop := (positive_dot_set b fun p v => ∀ M ∈ admissible_moduli D.n p, right_divisibility v C c 1 1 M 0) ∧
  cartan_matrix_condition b fun p v => ∀ M j : ℕ, M.Coprime p → right_divisibility v C c 1 1 M j ∧ ∀ δ, weight_decomposition_data v c 𝔱 δ → right_divisibility v C c p δ M j
def strong_valuation_condition : Prop := main_hypothesis_conjunction_valuation_frobenius_approximation b C c 𝔱 ∧ cartan_matrix_condition b fun _ v => monic_weighted_homogeneous_structure v C c
def valuation_divisibility_property_bounded_integer_matrix_constructions (M r : ℕ) : Prop := cartan_matrix_condition b fun _ v => ∀ Δ x, valuation_frobenius_approximation.fast_growing_structure o (power_equivalence_condition D r M) Δ → o.pr x = c → m.triplet_structure v.V x → is_clearable_by_scaling m v.V Δ x
def torus_descent_property : Prop := cartan_matrix_condition b fun p v => ∀ δ x I τ, weight_decomposition_data v c 𝔱 (o.mat δ) → o.pr x = c → m.rational_point_def algebraic_closure_Q_in_C x → bounded_spectrum_degree m v.V x I τ → ∃ s Φ,
  special_point_condition m v.V p s δ Φ x I τ ∧ ∀ w, p_adic_condition m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → is_pull_family m v.V w (m.Γ ⊓ matrix_conjugate δ m.Γ) y → m.triplet_structure v.V (s • δ • y) ∧ PerfectoidData m v.V Φ (m.Γ ⊓ matrix_conjugate δ m.Γ) y
def finite_span_valuation_bound_valuation_frobenius_approximation (M r : ℕ) (U : nat_le_mul_class D.n) : Prop := ∀ x, o.pr x = c → is_bounded_element_bounded_integer_matrix_constructions m b x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ i, vanishing_ideal_cone_geometry b' (ξ i)) ∧ boolean_formula c o m I U ⊆ Submodule.span ℂ W ∧ cartan_matrix_condition b' fun _ v => (∀ y ∈ D.shifted_set U c, has_good_index v C y) ∧
    ∀ Δ j j', valuation_frobenius_approximation.fast_growing_structure o (invariant_submodule_eigenvalue_condition r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.cyclic_vector_property_cartan_subalgebra_spectral j' f' →
      (∀ y I τ, bounded_spectrum_degree m v.V y I τ → lifting_data_pade_approximation_main v.V (τ f) ∧ lifting_data_pade_approximation_main v.V (τ f')) → divisibility_at_point v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.triplet_structure v.V y → o.pr y ∈ D.shifted_set U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, bounded_spectrum_degree m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
end
variable (F : ℕ → ℕ) (S : zeta_measure_structure)
structure Z (R : ℕ) {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (C : D.galois_descent_data_approximation_admissibility) (M : ℕ) (m : T.main_structure_graded_algebra_evaluation_complex) : Prop extends monotone_predicate_le R o 1 C M m where
  eq : C = S.C D
def forall_D_C_R (P : ∀ D : data_bundle_almost_complex_lattice_automorphic, D.galois_descent_data_approximation_admissibility → ℕ → Prop) : Prop := ∀ D C R, C = S.C D → bounded_integral_element_bounded_integrality D R → P D C R
def forall_D_c_t_R (P : ∀ D : data_bundle_almost_complex_lattice_automorphic, vec_2 D.n ℝ → nat_le_mul_class D.n → ℕ → Prop) : Prop := ∀ D c 𝔱 R, dc_condition D c 𝔱 R → P D c 𝔱 R
def forall_D_C_c_t_R (P : ∀ D : data_bundle_almost_complex_lattice_automorphic, D.galois_descent_data_approximation_admissibility → vec_2 D.n ℝ → nat_le_mul_class D.n → ℕ → Prop) : Prop := ∀ D C c 𝔱 R, C = S.C D → dc_condition D c 𝔱 R → P D C c 𝔱 R
def matrix_polynomial_growth_bounded_type_annihilators (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : D.galois_descent_data_approximation_admissibility) (_ : ℕ) (T : structure_equiv_lift), arithmetic_data_structure_arithmetic_galois_representation_data T D → T.main_structure_graded_algebra_evaluation_complex → ℕ → Prop) : Prop := ∀ D C M T o m R, Z S R o C M m → P D C M T o m R
def forall_D_t_rho_C_M_T_o_m_R (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (_ : derivations_valuations_frobenius.triangular_group_structure D 𝔱) (_ : ℕ) (T : structure_equiv_lift), arithmetic_data_structure_arithmetic_galois_representation_data T D → T.main_structure_graded_algebra_evaluation_complex → ℕ → Prop) : Prop :=
  ∀ D 𝔱 ρ C M T o m R, eigendecomposition_data ρ R → Z S R o C M m → P D 𝔱 ρ M T o m R
def convergent_subring (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : D.galois_descent_data_approximation_admissibility) (_ : vec_2 D.n ℝ) (_ : nat_le_mul_class D.n) (_ : ℕ) (T : structure_equiv_lift), arithmetic_data_structure_arithmetic_galois_representation_data T D → T.main_structure_graded_algebra_evaluation_complex → ℕ → Prop) : Prop :=
  ∀ D c 𝔱 M T o m R, dc_condition D c 𝔱 R → Z S R o (S.C D) M m → P D (S.C D) c 𝔱 M T o m R
def forall_D_t_T_o_m_x_R (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : nat_le_mul_class D.n) (T : structure_equiv_lift), arithmetic_data_structure_arithmetic_galois_representation_data T D → T.main_structure_graded_algebra_evaluation_complex → T.X → ℕ → Prop) : Prop :=
  ∀ D 𝔱 T o m x R, dc_condition D (arithmetic_data_structure_arithmetic_galois_representation_data.pr o x) 𝔱 R → Z S R o (S.C D) 3 m → is_bounded_element_bounded_integer_matrix_constructions m R x → P D 𝔱 T o m x R

def existence_claim_2 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M R, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex), Z S (F R) o (S.C D) M m ∧
  good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M ((S.C D).θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin ((S.C D).r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * (S.C D).θ M y (ε i)
def extension_claim : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D _ _ T o m R => ∀ D₁ C₁ M₁ T₁ (o₁ : arithmetic_data_structure_arithmetic_galois_representation_data T₁ D₁) m₁ α (z : vec_2 D.n ℝ), Z S R o₁ C₁ M₁ m₁ → neighborhood_structure R α → coordinate_integrality ℝ R z →
  Top.morphism_data_spectral_diophantine_framework D₁ D α z → ∃ (T' : structure_equiv_lift) (m' : T'.main_structure_graded_algebra_evaluation_complex) (e : Ext m₁ m') (L : lifting_condition_integrality_embedding_bounded T T'), T'.galois_invariance_graded_algebra_evaluation_complex ∧ bounded_integral_matrix m' R ∧ AuxiliaryDataStructure m' (F R) m L ∧ L.b ≤ F R ∧
    (∀ y, o.pr (L.l y) = map_to_real_x α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.cyclic_vector_property_cartan_subalgebra_spectral j f → D₁.smooth_decay_condition fun y => T'.ev (e.x.symm (o₁.sec y)) f
def basis_diagonalization : Prop := forall_D_c_t_R fun D _ 𝔱 R => ∃ e : Module.Basis (Fin D.n) ℂ (vec_2 D.n ℂ), (∀ i j, vanishing_ideal_cone_geometry (F R) (e i j)) ∧ ∀ i,
  (∀ h ∈ cons_bit 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : sq_matrix D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ cons_bit 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def one_implies_rho : Prop := ∀ D 𝔱 R, One D 𝔱 → dc_condition D D.y₀ 𝔱 R → ∃ ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱, eigendecomposition_data ρ (F R)
def universal_U_decomposition : Prop := forall_D_c_t_R fun _ c 𝔱 R => ∀ U, good_submodule_condition c 𝔱 U → ∃ D₁ h_analytic_decomp φ z, torus_chart_compatibility c 𝔱 U D₁ h_analytic_decomp φ z ∧ dc_condition D₁ D₁.y₀ h_analytic_decomp (F R) ∧
  neighborhood_structure (F R) (φ.map Int.cast) ∧ coordinate_integrality ℝ (F R) z
def consequences : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → (∃ c, D.matrix_entrywise_bounded_analytic c ∧ coordinate_integrality ℝ (F R) c) ∧ (Top.is_zero_or_monomial D → ∃ 𝔱, dc_condition D D.y₀ 𝔱 (F R))
def schwarz_vanishing_approximation : Prop := ∀ D R e, bounded_integral_element_bounded_integrality D R → galois_descent_framework.idempotent_projection D e → (∀ i j, vanishing_ideal_cone_geometry (F R) (e i j : ℂ)) ∧ ∃ (k : ℕ) (a : Fin k → ℂ) (Y : Fin k → sq_matrix D.n ℤ),
  (∀ i, vanishing_ideal_cone_geometry (F R) (a i)) ∧ (∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) ∧ e.map Complex.ofReal = ∑ i, a i • le_pow_base_bound (map_int_to_rat (Y i))
def adjoin_closure_property : Prop := forall_D_c_t_R fun _ c 𝔱 R => ∃ d ≤ F R, 0 < d ∧ dense_approximation_module_transfer.field_data c 𝔱 d
def m_def_8 : Prop := universal_under_hypothesis fun _ m R => Ab (F R) fun _ V => integral_extension_automorphism.zeta_theta_valuation_subring.p_adic_field_data m V
def m_def_14 : Prop := forall_D_C_R S fun D C R => ∀ k : ℕ, (∀ i, D.symplectic_change_of_basis 3 k fun y => C.θ 3 y i) → ∀ (σ : ℂ ≃+* ℂ) x x' x'' u u'' α β, (∀ a ∈ adjoin_set_from_b (F R), σ a = a) →
  D.matroid_isomorphism D α → D.matroid_isomorphism D β → C.is_Galois_equivariant_pair σ x x' u → C.is_Galois_equivariant_pair σ (transpose_2 α x) x'' u'' → canonical_submodule_pair u u'' α β → ∀ i j,
    σ (C.θ 3 (transpose_2 α x) i / (D.twisted_determinant (le_pow_base_bound α) x ^ k * C.θ 3 x j)) = C.θ 3 (transpose_2 β x') i / (D.twisted_determinant (le_pow_base_bound β) x' ^ k * C.θ 3 x' j)
def m_def : Prop := forall_D_C_R S fun _ C R => ∀ M, OpSubgroupStructure M R → seminorm_structure C M (F R)

def prime_valuation_condition_subgroup_valuation_equivalence : Prop := universal_under_enhanced_hypothesis fun _ m R => Ab (F R) fun p V => hypothesis_structure_nonzero_weights m V p
def m_def_12 : Prop := forall_D_C_R S fun D C R => Ab (F R) fun p V => ∀ h y, measurable_bounded_measurable_bounded_integrability.polynomial_data_structure C y → has_good_index (p := p) ⟨V, h⟩ C y → ∃ s, ∀ Q ∈ admissible_moduli D.n p, measurable_bounded_measurable_bounded_integrability.submodule_extension_structure V C Q s y
def m_def_10 : Prop := forall_D_C_R S fun D C R => ∃ q ≤ F R, 0 < q ∧ Ab (F R) fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, measurable_bounded_measurable_bounded_integrability.valuation_structure_valuation_growth_bounds_2 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, multiplier_structure D D q α ∧ measurable_bounded_measurable_bounded_integrability.valuation_structure_valuation_growth_bounds_2 ⟨V, h⟩ C (transpose_2 α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (has_good_index ⟨V, h⟩ C (transpose_2 α y) → has_good_index ⟨V, h⟩ C y)
def m_def_6 : Prop := forall_D_C_R S fun _ C R => ∃ Q ≤ F R, 0 < Q ∧ Ab (F R) fun p V => ∀ h s y, measurable_bounded_measurable_bounded_integrability.submodule_extension_structure V C Q s y → has_good_index (p := p) ⟨V, h⟩ C y
def m_def_4 : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D C M T o m R => M = 3 → ∀ (σ : ℂ ≃+* ℂ) y y' u N A, (∀ a ∈ adjoin_set_from_b R, σ a = a) → C.is_Galois_equivariant_pair σ y y' u → 0 < N →
  measurable_bounded_measurable_bounded_integrability.filtration_pair (D' := D) o 1 N A → m.OpSubgroupStructure A → congruent_mod_n (3 * N) (u (3 * N)) 1 → ∃ Φ, T.approximation_property_teichmuller_lift_congruence σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    (∀ f ∈ T.span_implies A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧ ∀ x x' v, C.is_Galois_equivariant_pair σ (measurable_bounded_measurable_bounded_integrability.scaled_y0 o 1 x) (measurable_bounded_measurable_bounded_integrability.scaled_y0 o 1 x') v → congruent_mod_n (3 * N) (v (3 * N)) 1 →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.projector_pair_structure σ Φ A x x'
def m_def_5 : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D C M T o m R => (∀ y, D.matrix_entrywise_bounded_analytic y → coordinate_integrality ℝ R y → ∃ x, o.pr x = y ∧ is_bounded_element_bounded_integer_matrix_constructions m (F R) x) ∧ positive_dot_set (F R) fun p v => hypothesis_structure_nonzero_weights m v.V p ∧
  (∀ x, has_good_index v C (o.pr x) ↔ ∃ t : ℂˣ, m.triplet_structure v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → opaque_structure_prop v o m m.Γ {y | submodule_extension_structure v C h y}) ∧
  (M = 3 → (∀ y y', matrix_degree_bounded.multiplicative_submultiplicative v C 3 0 y y' ↔ ∃ i, matrix_inverse_data v C i y ∧ matrix_inverse_data v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.triplet_structure v.V x → (submodule_extension_structure v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → subgroup_from_gamma_mat v o (M * N) j A → m.frame_structure_pade_approximation_main v.V A → chain_and_tails_property v C (M * N) j ∧
    (∀ x x', matrix_degree_bounded.multiplicative_submultiplicative v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.congruent_mod_n v.V A (t • x) (t' • x')) ∧
    ∀ i f, shift_le_out v C (3 * N) i f → opaque_structure_prop v o m A {y | matrix_inverse_data v C i y ∧ v.V.valuation (f y) = 1}

def m_def_7 : Prop := ∀ D 𝔱 (ρ : derivations_valuations_frobenius.triangular_group_structure D 𝔱) M R, bounded_integral_element_bounded_integrality D R → eigendecomposition_data ρ R → OpSubgroupStructure M R → Ab (F R) fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* sq_matrix D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.tag_of M, μ g = map_int_to_rat γ.1) → (∀ γ ∈ D.tag_of M, map_int_to_rat γ.1 ∈ Set.range μ) →
      sc_reaches_class Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → multiplier_structure D D d η → η * η' = 1 → Commute η (map_int_to_rat ρ.ω) →
    toroidal_decomposition_data ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def m_def_2 : Prop := forall_D_t_rho_C_M_T_o_m_R S fun _ _ _ _ _ _ m R => Ab (F R) fun _ V => m.integrality_expansion V
def m_def_11 : Prop := forall_D_t_rho_C_M_T_o_m_R S fun D 𝔱 ρ M T o m R => ∃ (d : ℕ) (x : T.X), d ≤ F R ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ is_bounded_element_bounded_integer_matrix_constructions m (F R) x ∧ Ab (F R) fun p V => hypothesis_structure_nonzero_weights m V p ∧ m.integrality_expansion V ∧ m.triplet_structure V x ∧ (∀ σ, sc_reaches_class m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    (weight_data_structure_analytic_structural_axioms (adjoin_set_from_b (F R)) V p → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), derivations_valuations_frobenius.divisibility_structure r →
      (∀ j, toroidal_decomposition_data ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, derivations_valuations_frobenius.compatible_family_truncated_gauge_approximation p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) = (r (one_point_measure_def m V j) / r (one_point_measure_def m V l)) ^ p)
def gl_n_over_l : Prop := forall_D_t_rho_C_M_T_o_m_R S fun _ 𝔱 ρ M T o m R => cartan_matrix_condition (F R) fun r _ => positive_dot_set (F r) fun p v => ∀ (δ : Fin T.n → T.G) Δ, valuation_frobenius_approximation.fast_growing_structure o (power_equivalence_condition _ r M) Δ →
  (∀ j, toroidal_decomposition_data v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, transfer_structure_and_integral_closure.height_growth_structure m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, valuation_frobenius_approximation.OpSubgroupStructure m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ
def m_def_13 : Prop := forall_D_t_rho_C_M_T_o_m_R S fun D _ _ M _ o m R => cartan_matrix_condition (F R) fun r _ => valuation_divisibility_property_bounded_integer_matrix_constructions (F r) D.y₀ o m M r

def m_def_3 : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D _ M T o m R => (∀ r N U, ∃ Δ Δ', valuation_frobenius_approximation.fast_growing_structure o (power_equivalence_condition D r N) Δ ∧ valuation_frobenius_approximation.fast_growing_structure o (invariant_submodule_eigenvalue_condition r N U) Δ') ∧ (positive_dot_set (F R) fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, subgroup_from_gamma_mat v o (M * N) j A ∧ valuation_frobenius_approximation.OpSubgroupStructure m A ∧ (j = 0 → N ∈ admissible_moduli D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → multiplier_structure D D d (o.mat η) → subgroup_from_gamma_mat v o (M * N * d ^ 2) j A' → A' ≤ matrix_conjugate η A) ∧
  ∀ c 𝔱, dc_condition D c 𝔱 R → positive_dot_set (F R) fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → subgroup_from_gamma_mat v o (M * N) j A → weight_decomposition_data v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.span_implies A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def m_def_9 : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun _ C M T o m R => positive_dot_set (F R) fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) 1 → group_action_on_matroid C o m M σ u Ψ →
  N.Coprime p → subgroup_from_gamma_mat v o (M * N) j A → (∀ f, Ψ f ∈ T.span_implies A ↔ f ∈ T.span_implies A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.span_implies A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → is_vanishing_on_set v N j (map_int_to_rat (u (N * p ^ j)) * o.mat d) (o.mat d' * map_int_to_rat (u (N * p ^ j)))
def p_adic_approximation_property_valuation_frobenius_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M R, bounded_integral_element_bounded_integrality D R → OpSubgroupStructure M R → D.stewart_theorem_identity ⊤ D.y₀ → ∃ N₀ ≤ F R, 0 < N₀ ∧ ∀ p (v : transcendental_witness p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → multiplier_structure D D (p ^ i) δ → matrix_degree_bounded.Eqv p 3 δ 1 → p ≠ 3 → transfer_structure_congruence.unit_congruence_pair D u u' → (∀ z : sq_matrix D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → congruent_mod_n N (u N * z) (z * u N)) → (∀ N, 0 < N → compatible_data v M 1 (N * N₁) 0 δ u → matrix_degree_bounded.Eqv p N δ (map_int_to_rat (u N))) ∧
    ((∀ j, compatible_data v M 1 1 j δ u) → ∀ j, bounded_prime_predicate v D j δ (map_int_to_rat (u (p ^ j))))
def coprime_denominator_approximation : Prop := ∀ D 𝔱 R, One D 𝔱 → dc_condition D D.y₀ 𝔱 R → cartan_matrix_condition (F R) fun p _ => ∀ u u' j, transfer_structure_congruence.unit_congruence_pair D u u' → (∀ a ∈ 𝔱, transfer_structure_congruence.germ_data_structure u a a) →
  ∃ (d : ℕ) (θ : sq_matrix D.n ℚ) (B : sq_matrix D.n ℤ), d.Coprime p ∧ multiplier_structure D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - map_int_to_rat (u (p ^ j))) = (p ^ j : ℚ) • map_int_to_rat B
def coprime_valuation_property : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D C M _ o m R => positive_dot_set (F R) fun p v => (∀ d α y, multiplier_structure D D d α → has_good_index v C y → has_good_index v C (transpose_2 α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ admissible_moduli D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → subgroup_from_gamma_mat v o (M * N) 0 A → m.frame_structure_pade_approximation_main v.V A) → ∀ η, multiplier_structure D D d (o.mat η) → peirce_condition m v.V (.zpowers η)
def one_implies_main_property : Prop := ∀ D (C : D.galois_descent_data_approximation_admissibility) 𝔱 R, One D 𝔱 → C = S.C D → dc_condition D D.y₀ 𝔱 R → main_hypothesis_conjunction_valuation_frobenius_approximation (F R) C D.y₀ 𝔱
def one_implies_property : Prop := ∀ D (C : D.galois_descent_data_approximation_admissibility) 𝔱 R, One D 𝔱 → C = S.C D → dc_condition D D.y₀ 𝔱 R → cartan_matrix_condition (F R) fun _ v => monic_weighted_homogeneous_structure v C D.y₀
def auxiliary_predicate_property : Prop := forall_D_C_c_t_R S fun _ C c 𝔱 R => strong_valuation_condition (F R) C c 𝔱
def prime_lifting_property : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D C M _ o m R => ∀ c 𝔱 r, dc_condition D c 𝔱 R → strong_valuation_condition R C c 𝔱 → r.Prime → r ≤ R → valuation_divisibility_property_bounded_integer_matrix_constructions R c o m M r → torus_descent_property (F R) c 𝔱 o m
def uniform_finite_span_property : Prop := convergent_subring S fun _ C c 𝔱 M _ o m R => cartan_matrix_condition (F R) fun r _ => ∀ U, good_submodule_condition c 𝔱 U → finite_span_valuation_bound_valuation_frobenius_approximation r (F r) C c o m M r U
def parametrized_property : Prop := convergent_subring S fun _ _ c _ M _ o m R => cartan_matrix_condition (F R) fun r _ => valuation_divisibility_property_bounded_integer_matrix_constructions (F r) c o m M r
def hensel_lifting_etale : Prop := convergent_subring S fun _ _ _ _ M _ o m R => cartan_matrix_condition (F R) fun p v => ∀ (N : ℕ) j A, N.Coprime p → subgroup_from_gamma_mat v o (M * N) j A → m.frame_structure_pade_approximation_main v.V A
def density_of_submonoid_orbit : Prop := forall_D_c_t_R fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → cartan_matrix_condition (F R) fun r _ => cartan_matrix_condition (F r) fun p v => (nonvanishing_existence v (S.C D) r (3 * m) c ⊤ ∧
  ∀ U, good_submodule_condition c 𝔱 U → nonvanishing_existence v (S.C D) r (3 * m) c U ∧ ∀ y ∈ D.shifted_set U c, has_good_index v (S.C D) y) ∧
    ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ good_submodule_condition c 𝔱 U → valuation_uniqueness_implies_alpha_existence v (S.C D) r (3 * m) (3 * M) c U
def divisibility_and_coprime_property : Prop := forall_D_c_t_R fun D _ _ R => (positive_dot_set (F R) fun p v => ∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧ cartan_matrix_condition (F R) fun p v => ∀ M j : ℕ,
  M.Coprime p → chain_and_tails_property v (S.C D) (3 * M) j ∧ ramification_controlled_set v (S.C D) M j ∧ ∀ d : ℕ, d.Coprime p → mellin_transform_zeta v (S.C D) (S.C D) (3 * M) j d
def gamma_existence_property : Prop := convergent_subring S fun _ C c 𝔱 M T o m R => M = 3 → cartan_matrix_condition (F R) fun p v => ∀ s δ Φ x I τ w y, weight_decomposition_data v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → special_point_condition m v.V p s δ Φ x I τ → p_adic_condition m v.V τ w → m.triplet_structure v.V y → (∀ γ ∈ m.Γ, is_pull_family m v.V w (m.Γ ⊓ matrix_conjugate δ m.Γ) (γ • y) →
    m.triplet_structure v.V (s • δ • γ • y) ∧ PerfectoidData m v.V Φ (m.Γ ⊓ matrix_conjugate δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, is_pull_family m v.V w (m.Γ ⊓ matrix_conjugate δ m.Γ) (γ • y) ∧
      matrix_degree_bounded.period_domain_seminorm_axiom_bundle v C (o.mat (δ * γ)) (o.pr y)
def delta_existence_property_bounded_integer_matrix_constructions : Prop := forall_D_c_t_R fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → (positive_dot_set (F R) fun p v => ∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
  cartan_matrix_condition (F R) fun r _ => cartan_matrix_condition (F r) fun _ v => ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ

def finite_covering_property_approximate_eigen_valuation : Prop := ∀ D c 𝔱 M R, dc_condition D c 𝔱 R → OpSubgroupStructure M R → cartan_matrix_condition (F R) fun p v => ∀ δ, weight_decomposition_data v c 𝔱 δ → δ ∈ theta_submodule D p M δ ∧
  ∃ S : Finset (sq_matrix D.n ℚ), S.card < 2 * p ^ good_dim D.L D.y₀ ∧ ∀ β ∈ theta_submodule D p M δ, ∃ t ∈ S, t ∈ theta_submodule D p M δ ∧ ∃ γ ∈ D.tag_of M, β = t * map_int_to_rat γ.1
def bounded_preimage_property : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D _ M T o m R => ∀ c 𝔱, dc_condition D c 𝔱 R → cartan_matrix_condition (F R) fun p v => ∀ δ, weight_decomposition_data v c 𝔱 (o.mat δ) →
  o.mat δ ∈ theta_submodule D p M (o.mat δ) ∧ integral_inverse_pair m.Γ (o.mat ⁻¹' theta_submodule D p M (o.mat δ)) (2 * p ^ T.n)
def spectral_data_statement : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D C M _ o m R => ∀ c 𝔱, dc_condition D c 𝔱 R → strong_valuation_condition R C c 𝔱 → cartan_matrix_condition (F R) fun p v => ∀ δ η x (d : ℕ), weight_decomposition_data v c 𝔱 (o.mat δ) →
  o.pr x = c → m.rational_point_def algebraic_closure_Q_in_C x → d.Coprime p → multiplier_structure D D d (o.mat η) → m.triplet_structure v.V (η • x) → ∃ η', multiplier_structure D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ theta_submodule D p M (o.mat δ) ∧ descent_data_centralizer_adjoin_approximation m v.V p (η • x) (η' • x)
def galois_orbit_coverage : Prop := forall_D_C_c_t_R S fun D C c 𝔱 R => cartan_matrix_condition (F R) fun _ v => ∀ δ, weight_decomposition_data v c 𝔱 δ →
  matrix_degree_bounded.Stab v C 1 {β | ∃ γ ∈ D.tag_of 3, ∃ γ' ∈ D.tag_of 3, β = map_int_to_rat γ'.1 * (δ * map_int_to_rat γ.1)}
def pair_stability_property : Prop := convergent_subring S fun _ C c 𝔱 M T o m R => M = 3 → cartan_matrix_condition (F R) fun p v => ∀ δ x y i, weight_decomposition_data v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.triplet_structure v.V y → valuation_integral_closure_convergence.filtration_structure_bounded_field_degree_framework m v.V p δ x y → matrix_degree_bounded.period_domain_seminorm_axiom_bundle v C (o.mat δ) (o.pr y)
def asymptotic_quotient : Prop := convergent_subring S fun _ C c 𝔱 M _ o m R => M = 3 → cartan_matrix_condition (F R) fun _ v => ∀ δ, weight_decomposition_data v c 𝔱 (o.mat δ) → complex_matrix_G.stability_structure v C o m δ
def diagonal_matrix_factorization : Prop := forall_D_c_t_R fun D c 𝔱 R => ∃ (d : ℕ) (δ₀ : sq_matrix D.n ℚ), d ≤ F R ∧ multiplier_structure D D d δ₀ ∧ transpose_2 δ₀ c = c ∧ ∀ p (v : transcendental_witness p) m δ, p.Prime → ¬ p ∣ d →
  toroidal_decomposition_data v 𝔱 m (Complex.I • unit_conjugate c) δ → transpose_2 δ c = c ∧ ∀ (s : CoefficientData) E (k : sq_matrix s.N v.V), Frame s c E → E * le_pow_base_bound δ₀ = k.map (↑) * E →
    ∃ g : sq_matrix s.N v.V, (p : ℂ) • (E * le_pow_base_bound δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def pairwise_relation_polynomial : Prop := forall_D_t_T_o_m_x_R S fun D 𝔱 _ o m x R => ∀ ε, linear_constraints (S.C D) o m ε → ∀ (s : CoefficientData) l (H : almost_complex_lattice_automorphic.frobenius_lift_framework.graded_structure s.N l) μ N₀ K
  (𝒢 : Set (tale_data_structure (S.C D) s K N₀)), weight_lattice_compatibility s H μ → choice_admissibility s.L R → ∀ (p : ℕ) [Fact p.Prime], F R < p →
    ∀ (v : transcendental_witness p) r m₀ δ, valuation_compatibility_structure (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, matrix_degree_bounded.compatible_family_truncated_gauge_approximation v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, matrix_degree_bounded.lift_compatibility_conditions v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

def strong_frobenius_property : Prop := forall_D_t_T_o_m_x_R S fun D 𝔱 _ o m x R => ∀ m₀ : ℕ, 0 < m₀ → m₀ ≤ R → ∃ r ≤ F R, r.Prime ∧ ¬ r ∣ 3 * m₀ ∧ positive_dot_set (F R) fun p v =>
  (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
    (weight_data_structure_analytic_structural_axioms (adjoin_set_from_b (F R)) v.V p → ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ filtration_factorization_data o m v.V p δ x)
def differential_order : Prop := matrix_polynomial_growth_bounded_type_annihilators S fun D C M _ o m R => M = 3 → ∀ s K ε (W : integral_extension_automorphism.arithmetic_data_bundle_integral_extension_automorphism D C s K) ψ l (H : almost_complex_lattice_automorphic.frobenius_lift_framework.graded_structure s.N l) N, integral_extension_automorphism.auxiliary_data_weight_decomposition_proximity o m ε W ψ → adjoin_set_from_b (F R) ≤ K →
  integral_extension_automorphism.weight_decomposition_data (integral_extension_automorphism.arithmetic_data_bundle_integral_extension_automorphism.main_axioms_valuation_subring_equivalence.act (W := W) (H := H) (N := N)) ∧ integral_extension_automorphism.weight_decomposition_data (integral_extension_automorphism.arithmetic_data_bundle_integral_extension_automorphism.main_axioms_valuation_subring_equivalence.cocycle_ray_open (W := W) (H := H) (N := N))
def existence_of_c_n : Prop := ∀ D R, bounded_integral_element_bounded_integrality D R → Top.is_zero_or_monomial D → ∃ c ≤ F R, ∀ y k η, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).is_Galois_equivariant_pair σ y y u → congruent_mod_n N (u N) 1

end fast_growing_bounds_algebraic.M
