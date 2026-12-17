import Proofs.holomorphic_domain_equivalence
import Proofs.fixed_point_submodule
import Proofs.frobenius_height_conjecture_2
import Proofs.kronecker_product_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level uniformly_expressible_family inner_product_of_Z_up proj_second_component)
open MeasureTheory Filter Topology RealInnerProductSpace

structure structure_lt_m (G : Type) [Group G] where
  H : Type
  [nm : NormedAddCommGroup H]
  [fin_sum_inclusion : InnerProductSpace ℝ H]
  [cp : CompleteSpace H]
  π : G →* (H ≃ₗᵢ[ℝ] H)
attribute [instance] structure_lt_m.nm structure_lt_m.fin_sum_inclusion structure_lt_m.cp
def structure_lt_m.stabilizer_of_coloring {G : Type} [Group G] (R : structure_lt_m G) (A : Set G) (v : R.H) : Prop := ∀ g ∈ A, R.π g v = v
def minimal_model_quantifier (P : ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [MeasurableSpace 𝒢], Measure 𝒢 → Subgroup 𝒢 → Prop) : Prop :=
  ∀ (𝒢 : Type) [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [T2Space 𝒢] [LocallyCompactSpace 𝒢]
    [SecondCountableTopology 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢] (ν : Measure 𝒢) [ν.IsHaarMeasure] (Γ : Subgroup 𝒢)
    [DiscreteTopology Γ], P 𝒢 ν Γ
def fundamental_domain_covering_bound : Prop := minimal_model_quantifier fun 𝒢 _ _ _ ν Γ => ∃ F, IsFundamentalDomain Γ F ν ∧ ∀ (B B' : ℕ → Set 𝒢) (m : ℕ → ℕ),
  (∀ i, MeasurableSet (B' i)) → (∀ g, ∃ γ ∈ Γ, ∃ i, 0 < m i ∧ γ * g ∈ B i) → (∀ i, ∀ g ∈ B i, m i ≤ {γ ∈ Γ | γ * g ∈ B' i}.encard) →
    ν F ≤ ∑' i, ν (B' i) / m i
def existence_axiom : Prop := minimal_model_quantifier fun 𝒢 _ _ _ ν Γ => ∀ (Δ : Subgroup 𝒢) (Λ : ℕ → Subgroup 𝒢) F (κ : 𝒢 → ℝ), Γ ≤ Δ → Λ 0 = Γ → Antitone Λ →
  (∀ j, (Λ j).relIndex Γ ≠ 0 ∧ ∀ α ∈ Δ, ∃ i, ∀ γ ∈ Λ i, α⁻¹ * γ * α ∈ Λ j) → IsFundamentalDomain Γ F ν → ν F < ⊤ → Continuous κ →
  HasCompactSupport κ → (∀ g, 0 ≤ κ g ∧ κ g ≤ 1) → ∃ (R : structure_lt_m Δ) (k : 𝒢 → R.H) (e : R.H),
    Dense {v | ∃ j, R.stabilizer_of_coloring {α | α.1 ∈ Λ j} v} ∧ R.stabilizer_of_coloring Set.univ e ∧ ‖e‖ = 1 ∧ ∀ g, R.stabilizer_of_coloring {α | α.1 ∈ Γ} (k g) ∧
      ⟪k g, e⟫ * ν.real F = ∫ x, κ x ∂ν ∧ ((∀ γ ∈ Γ, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1) → ‖k g‖ ^ 2 ≤ ⟪k g, e⟫) ∧
      ∀ g', (∀ α, ⟪R.π α (k g), k g'⟫ ≠ 0 → ∃ γ ∈ Γ, ∃ γ' ∈ Γ, ∃ x, κ x ≠ 0 ∧ κ (g'⁻¹ * (γ' * α * γ) * g * x) ≠ 0) ∧
        ∀ v j, R.stabilizer_of_coloring {α | α.1 ∈ Λ j} v → Dense (Subtype.val '' {α | R.π α v = v}) → ⟪v, k g⟫ = ⟪v, k g'⟫
def auxiliary_condition_c : Prop := ∀ (Δ G : Type) [Group Δ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (p : Δ →* G) (R : structure_lt_m Δ),
  DenseRange p → Dense {v | ∃ O ∈ 𝓝 (1 : G), R.stabilizer_of_coloring (p ⁻¹' O) v} → ∃ π : G →* (R.H ≃ₗᵢ[ℝ] R.H), (∀ α, π (p α) = R.π α) ∧
    ∀ v, Continuous (π · v) ∧ ∀ O, IsOpen O → R.stabilizer_of_coloring (p ⁻¹' O) v → ∀ g ∈ O, π g v = v
def transcendence_existence_prop : Prop := ∀ (G : Type) [Group G] (R : structure_lt_m G) (x z : Fin 3 → G) (r j : ℕ) (u v u₀ : R.H), r.Prime → 16 ≤ r →
  (∀ i, x i * x (i + 1) = x (i + 1) * x i * z i ∧ Commute (z i) (x i) ∧ Commute (z i) (x (i + 1)) ∧
    Dense {w | ∃ m, R.π (z i ^ r ^ m) w = w}) → R.stabilizer_of_coloring (Set.range x) u₀ → (∀ w, R.stabilizer_of_coloring (Set.range x) w → ⟪u - u₀, w⟫ = 0) →
  ‖u‖ * ‖v‖ < 2 ^ j * |⟪u₀, v⟫| → ∃ s : List (G × G), s.length = j + 1 ∧
    (∀ p ∈ s, p.1 ∈ Subgroup.zpowers (x 2) ∧ p.2 ∈ Subgroup.closure {x 0, x 1}) ∧ ⟪R.π (s.map fun p => p.1 * p.2).prod u, v⟫ ≠ 0
def adjoin_closure_property : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (r : ℕ) [Fact r.Prime],
  (∀ (x : Fin 3 → Fin 3 → ℚ_[r] → G) (S : Subgroup G), IsClosed (S : Set G) → (∀ i j, i ≠ j → Continuous (x i j) ∧ ∀ a b,
    x i j (a + b) = x i j a * x i j b ∧ ∀ k, k ≠ i → k ≠ j → x i j a * x j k b * (x i j a)⁻¹ * (x j k b)⁻¹ = x i k (a * b)) → x 0 1 1 ∈ S → x 1 2 1 ∈ S →
    x 2 0 (r : ℚ_[r])⁻¹ ∈ S → ∀ i j a, i ≠ j → x i j a ∈ S) ∧ ∀ (R : structure_lt_m G) v a g, Continuous (R.π · v) → R.π a v = v →
      Tendsto (fun m : ℕ => a ^ m * g * (a ^ m)⁻¹) atTop (𝓝 1) → R.π g v = v
def nilpotent_bch_identities : Prop := ∀ (K : Type) [Field K] [CharZero K] n (E F H : sq_matrix n K), IsNilpotent E → IsNilpotent F → E * F - F * E = H →
  let x := fun A : sq_matrix n K => IsNilpotent.exp A
  (Commute H E → Commute H F → IsNilpotent H ∧ x E * x F = x F * x E * x H) ∧ (H * E - E * H = (2 : K) • E →
    H * F - F * H = -((2 : K) • F) → ⨆ m : ℤ, Module.End.eigenspace H.mulVecLin m = ⊤ ∧ ∀ (t : K) (m : ℤ) v, t ≠ 0 →
      H *ᵥ v = (m : K) • v → (x (t • E) * x (-t⁻¹ • F) * x (t • E) * (x (-E) * x F * x (-E))) *ᵥ v = t ^ m • v)
section
variable (D : data_bundle_almost_complex_lattice_automorphic) {r : ℕ} [Fact r.Prime]
def root_group_element (Z : vec_2 D.n ℚ_[r]) : sq_matrix D.n ℚ_[r] := IsNilpotent.exp (ad D.L ℚ_[r] Z)
structure sl2_triple_structure_matrix_determinant_diophantine_approximation (Z : Fin 3 → Fin 3 → vec_2 D.n ℚ_[r]) (a : vec_2 D.n ℚ_[r]) : Prop where
  rel : ∀ i j, i ≠ j → ad D.L _ (Z i j) ^ 3 = 0 ∧ ad D.L _ (Z i j) ^ 2 *ᵥ Z j i = -((2 : ℚ_[r]) • Z i j) ∧ ∀ k, k ≠ i → k ≠ j →
    ad D.L _ (Z i j) *ᵥ Z j k = Z i k ∧ ad D.L _ (Z i j) *ᵥ Z i k = 0 ∧ ad D.L _ (Z i j) *ᵥ Z k j = 0
  all : ∀ W : Submodule ℚ_[r] (vec_2 D.n ℚ_[r]), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤
  eval_shift_hom : (minpoly ℚ_[r] (ad D.L _ a)).Separable ∧ ad D.L _ a *ᵥ ad D.L _ (Z 0 1) *ᵥ Z 1 0 = 0 ∧
    ∀ b b', ad D.L _ a *ᵥ b = 0 → ad D.L _ a *ᵥ b' = 0 → ad D.L _ b *ᵥ b' = 0
end
def bounded_adjoin_generation : Prop := ∀ D₀, irreducibility_and_nonzero D₀ → exists_good_structure_data D₀ → ∃ (r : ℕ) (_ : Fact r.Prime), 16 ≤ r ∧ ∀ n, ∃ c : ℕ, ∀ D ι X, irreducibility_and_nonzero D → D.n ≤ n →
  theta_functoriality D₀ D ι X X → ∃ Z a, sl2_triple_structure_matrix_determinant_diophantine_approximation D (r := r) Z a ∧ ∀ g ∈ Algebra.adjoin ℤ_[r] (Set.range fun p : Fin 3 × Fin 3 => ad D.L ℚ_[r] (Z p.1 p.2)),
    ∀ i j, ‖g i j‖ ≤ (X + 2) ^ c
def embedding_continuity : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (r : ℕ) [Fact r.Prime] (S : Submonoid (sq_matrix D.n ℚ_[r])) (N : Set (vec_2 D.n ℚ_[r])),
  (∀ Z ∈ N, IsNilpotent (ad D.L _ Z) ∧ ∀ t : ℚ_[r], root_group_element D (t • Z) ∈ S) → (∀ W, Lie.Sub D.L W → (∀ Z ∈ N, Z ∈ W) → W = ⊤) →
    ∃ ε > 0, ∀ g, Lie.is_good_transform D.L g → E.approx_pair_polynomial_approximation_bounds_2 ε g 1 → g ∈ closure (S : Set (sq_matrix D.n ℚ_[r]))
def density_of_submonoid_orbit : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (τ : sq_matrix D.n ℚ), irreducibility_and_nonzero D → 0 < M → D.matroid_isomorphism D τ → (∃ x ∈ D.X, integrality_conditions_main τ x = x) → ¬ IsOfFinOrder τ →
  height_growth_structure D ⊆ closure (over_morphism_component_properties '' Submonoid.closure (insert τ (map_int_to_rat '' D.tag_of M)))
def implies_density_from_prior : Prop := gl_n_over_l → algebraic_group_decomposition.weight_module_invariance → density_of_submonoid_orbit
def closed_subgroup_density_via_sl2 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (r : ℕ) [Fact r.Prime] Z a (S : Subgroup (GL (Fin D.n) ℚ_[r])), irreducibility_and_nonzero D → 3 < r → sl2_triple_structure_matrix_determinant_diophantine_approximation D Z a →
  IsClosed (S : Set (GL (Fin D.n) ℚ_[r])) → (∀ i j (t : ℚ_[r]) g, i ≠ j → g.1 = root_group_element D (t • Z i j) → g ∈ S) →
  (∀ s ∈ S, ∀ Y g, IsNilpotent (ad D.L _ Y) → g.1 = root_group_element D Y → Tendsto (fun m : ℕ => s ^ m * g * (s ^ m)⁻¹) atTop (𝓝 1) → g ∈ S) →
    (∃ j, ∀ γ ∈ D.tag_of (3 * r ^ j), ∃ g ∈ S, g.1 = E.theta_linear_map (map_int_to_rat γ)) ∧
      height_growth_structure D ⊆ closure (over_morphism_component_properties '' {α ∈ E.submodule_extension_structure D r 3 | ∃ g ∈ S, g.1 = E.theta_linear_map α})
def implies_sl2_density : Prop := nilpotent_bch_identities → embedding_continuity → E.separable_minpoly_factorization → density_of_submonoid_orbit → closed_subgroup_density_via_sl2
def covering_bound_for_group_action : Prop := uniform_property_wrapper fun c D X => ∃ (p : ℕ → vec_2 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ i, 0 < m i ∧ compatible_subring_structure D 1 (multiplicative_action_instance γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, compatible_subring_structure D 1 y (p i) → m i ≤ {γ ∈ D.tag_of 3 | compatible_subring_structure D c (multiplicative_action_instance γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
def main_hypothesis_conjunction_prop : Prop := domain_regular_axiom → gl_n_over_l → ackermann_growth_bounds_3 → packing_bound → spectral_and_orbit_bound → joint_property_prop → fundamental_domain_covering_bound → existence_axiom → auxiliary_condition_c → transcendence_existence_prop → adjoin_closure_property → nilpotent_bch_identities → bounded_adjoin_generation → E.nilpotent_exp_approximation → closed_subgroup_density_via_sl2 → covering_bound_for_group_action → bounded_element_norm_inequality

structure TransferData (D : data_bundle_almost_complex_lattice_automorphic) (J : vec_2 D.n ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (e f : ι → vec_2 D.n ℂ) : Prop where
  det : A.det ≠ 0 ∧ J ∈ D.X
  rel : ∀ i j, ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ ad D.L ℂ (ad D.L ℂ (e j) *ᵥ f j) *ᵥ f i = -(A i j • f i) ∧
    (i ≠ j → ad D.L ℂ (e i) *ᵥ f j = 0)
  annihilator_is_zero : ∀ i, e i ≠ 0 ∧ ∃ c : ℂ, (N.coefficient_true_branch D J).map ofReal *ᵥ star (e i) = c • f i
  gen : ∀ W, Lie.Sub D.L W → (∀ i, e i ∈ W ∧ f i ∈ W) → W = ⊤
def eigenvalue_property_matrix_determinant_diophantine_approximation : Prop := ∀ D J m (A : sq_matrix m ℤ) e f, TransferData D J A e f → ∃ e' f', TransferData D J A e' f' ∧
  ∀ i, ad D.L ℂ (unit_conjugate J) *ᵥ e' i = 0 ∨ ad D.L ℂ (unit_conjugate J) *ᵥ e' i = I • e' i
def module_stability (D : data_bundle_almost_complex_lattice_automorphic) (g : sq_matrix D.n ℝ) : Prop := ∀ (m : ℕ) (W : Submodule ℂ ((Fin m → Fin D.n) → ℂ)),
  (∀ h ∈ height_growth_structure D, ∀ w ∈ W, matrix_entrywise_analytic_complex_structure_analytic_matrices.G.t_pow_r_eq (Fin m) (h.map ofReal) *ᵥ w ∈ W) → ∀ w ∈ W, matrix_entrywise_analytic_complex_structure_analytic_matrices.G.t_pow_r_eq (Fin m) (g.map ofReal) *ᵥ w ∈ W
def stability_from_coprime_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) (q : ℕ), D.matroid_isomorphism D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → module_stability D (over_morphism_component_properties α)
def stability_implies_membership : Prop := ∀ D J m (A : sq_matrix m ℤ) e f, TransferData D J A e f → ∀ g, uniformly_expressible_family D g → module_stability D g → g ∈ height_growth_structure D
def main_implication_a_matrix_determinant_diophantine_approximation_3 : Prop := gl_n_over_l → stability_from_coprime_condition
def to_p_adic_l_function_existence_2 : Prop := gl_n_over_l → eigenvalue_property_matrix_determinant_diophantine_approximation → stability_implies_membership

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
