import Proofs.directional_derivative_analytic
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)

def vitali_convergence_for_analytic_functions : Prop := ∀ (N : ℕ) (ι : Type) (𝓕 : Filter ι) (S : Set (Fin N → ℂ)) (F : ι → (Fin N → ℂ) → ℂ) f (C : ℝ), IsOpen S →
  IsPreconnected S → AnalyticOnNhd ℂ f S → (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (F i) S ∧ ∀ v ∈ S, ‖F i v‖ ≤ C) →
  ∀ p ∈ S, ∀ O ∈ 𝓝 p, TendstoUniformlyOn F f 𝓕 O → TendstoLocallyUniformlyOn F f 𝓕 S
def transfer_structure_embedding_tower_proportionality {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (𝓕 : Filter ι) (O : Set E)
    (Φ' : ι → E → F) (Φ : E → F) : Prop := AnalyticOnNhd ℂ Φ O ∧ (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (Φ' i) O) ∧ TendstoUniformlyOn Φ' Φ 𝓕 O
def inverse_and_polynomial_rigidity_for_analytic_families : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (n : ℕ) (𝓕 : Filter ι) (a : E),
  ∀ O ∈ 𝓝 a, ∀ (Φ : E → Fin n → ℂ) Φ', Module.finrank ℂ E = n → Function.Injective (fderiv ℂ Φ a) → transfer_structure_embedding_tower_proportionality 𝓕 O Φ' Φ →
  (∃ O' ∈ 𝓝 a, ∀ᶠ i in 𝓕, Set.InjOn (Φ' i) O') ∧ ∀ weight_data_hypothesis, transfer_structure_embedding_tower_proportionality 𝓕 O weight_data_hypothesis Φ → ∃ x : ι → E, Tendsto x 𝓕 (𝓝 a) ∧
    (∀ᶠ i in 𝓕, Φ' i (x i) = weight_data_hypothesis i a) ∧ ∀ (r : E → ℂ) r' r'' (P : MvPolynomial (Option (Fin n)) ℂ) (P' : ι → MvPolynomial (Option (Fin n)) ℂ),
      transfer_structure_embedding_tower_proportionality 𝓕 O r' r → transfer_structure_embedding_tower_proportionality 𝓕 O r'' r → (∀ i, (P' i).support ⊆ P.support) → (∀ m, Tendsto (fun i => (P' i).coeff m) 𝓕 (𝓝 (P.coeff m))) →
      (∀ᶠ i in 𝓕, ∀ p ∈ O, MvPolynomial.eval (fun b => b.elim (r' i p) (Φ' i p)) (P' i) = 0 ∧
        MvPolynomial.eval (fun b => b.elim (r'' i p) (weight_data_hypothesis i p)) (P' i) = 0) →
      (∃ᶠ p in 𝓝 a, MvPolynomial.eval (fun b => b.elim (r p) (Φ p)) (MvPolynomial.pderiv none P) ≠ 0) → ∀ᶠ i in 𝓕, r' i (x i) = r'' i a
def root_set_polynomial_approximation : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ (d : ℕ) (P : ℕ → Polynomial ℚ), 0 < d ∧ ∀ a ∈ f.rootSet ℂ,
  Tendsto (fun n : ℕ => (n : ℂ) * (Polynomial.aeval a (P n) - 1)) atTop (𝓝 (d * a)) ∧ ∀ᶠ n in atTop, ∀ b ∈ f.rootSet ℂ,
    a + b ∈ f.rootSet ℂ → Polynomial.aeval (a + b) (P n) = Polynomial.aeval a (P n) * Polynomial.aeval b (P n)
def group_action_closure_axioms : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ y, D.matrix_entrywise_bounded_analytic y → (∀ i, IsAlgebraic ℚ (y i)) ∧ (∀ x ∈ D.minimal_sub_object y, ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ), ∃ α, bounded_by_iterated D α y x ∧ map_to_real_x α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (map_to_real_x '' {α | ∃ x ∈ D.minimal_sub_object y, grid_pair D α y x})) ∧
  (∀ g, degree_bound_transfer D g → degree_bound_transfer D g⁻¹ ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (map_to_real_x g) ∧ (∀ g', degree_bound_transfer D g' → degree_bound_transfer D (g * g')) ∧
    ∀ α y x, bounded_by_iterated D α y x → bounded_by_iterated D (g * α * g⁻¹) (map_to_real_x g *ᵥ y) (g *ᵥ x)) ∧ (∀ γ ∈ D.tag_of 3, degree_bound_transfer D (int_vec_to_rat γ)) ∧
  (∀ c ∈ D.X, ∀ Z ∈ D.pp c, NormedSpace.exp (ad D.L ℝ Z) ∈ closure (map_to_real_x '' {g | degree_bound_transfer D g})) ∧ ∀ U, D.stewart_theorem_identity U D.y₀ → D.shifted_set U D.y₀ = D.X →
    ∀ c ∈ D.X, D.minimal_sub_object c ≤ U ∧ ∀ S ∈ 𝓝[D.X] c, ∀ V, D.Sub V → (∀ y ∈ S, D.matrix_entrywise_bounded_analytic y → D.minimal_sub_object y ≤ V) → U ≤ V
def algebra_isomorphism_extension : Prop := ∀ (F K ι Λ : Type) [Field F] [CommRing K] [Algebra F K] (n : ℕ) (a : ι → sq_matrix n F) (a' : ι → sq_matrix n K)
  (l : Λ → sq_matrix n F) (l' : Λ → sq_matrix n K), let B := Submodule.span F (Set.range a)
  let matrix_from_element_and_half := Submodule.span K (Set.range fun i => (a i).map (algebraMap F K))
  (∀ i j, a i * a j ∈ B) → (∀ b ∈ B, (∀ m, (l m * b).trace = 0) → b = 0) → (∀ i, a' i ∈ matrix_from_element_and_half) →
  (∀ m i j, (l' m * a' i).trace = algebraMap F K (l m * a i).trace ∧
    (l' m * (a' i * a' j)).trace = algebraMap F K (l m * (a i * a j)).trace) → ∃ ψ : sq_matrix n K ≃ₗ[K] sq_matrix n K,
    (∀ i, ψ ((a i).map (algebraMap F K)) = a' i) ∧ ∀ b ∈ matrix_from_element_and_half, ∀ b' ∈ matrix_from_element_and_half, ψ (b * b') = ψ b * ψ b'
def idempotent_commutation_property_galois_descent_framework : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U (F K : Type) [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] (π : sq_matrix D.n F),
  D.stewart_theorem_identity U D.y₀ → D.shifted_set U D.y₀ = D.X → π * π = π → (∀ x, π * ad D.L F x = ad D.L F (π *ᵥ x) ∧ ad D.L F x * π = ad D.L F (π *ᵥ x) ∧
    π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (vec_2 D.n ℚ)))) →
  ∀ c ∈ D.X, ∀ S ∈ 𝓝[D.X] c, ∀ O ∈ 𝓝 (1 : sq_matrix D.n ℝ), let p := π.map (algebraMap F K)
  let 𝒜 := {α | (∃ y ∈ S, ∃ x, bounded_by_iterated D α y x) ∧ map_to_real_x α ∈ O}
  let B := Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x))
  (∀ z, N.is_good_transform D z → (∀ α ∈ 𝒜, z * (p * α.map (algebraMap ℚ K)) = p * α.map (algebraMap ℚ K) * z) → z * p = p * z → z * p = p) ∧
  ∀ (ℰ : Set (sq_matrix D.n F)) (δ : sq_matrix D.n ℚ) (δ' : sq_matrix D.n K) (ρ : sq_matrix D.n ℚ → sq_matrix D.n K), IsUnit δ →
    δ ∈ Algebra.adjoin ℚ (ad D.L ℚ '' U) → (∀ b ∈ B, (∀ ε ∈ ℰ, ∀ b' ∈ B, (ε * π * b' * b).trace = 0) → π * b = 0) →
    (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, bounded_by_iterated D α y x → ∃ x', ∀ P : Polynomial ℚ, (α = Polynomial.aeval (ad D.L ℚ x) P →
      ρ α = p * Polynomial.aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = Polynomial.aeval α P → p * ad D.L K x' = p * Polynomial.aeval (ρ α) P)) →
    (∀ ε ∈ ℰ, ∀ w : List (sq_matrix D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 → (ε.map (algebraMap F K) * δ' * p * (w.map ρ).prod).trace =
      algebraMap F K (ε * π * (δ * w.prod).map (algebraMap ℚ F)).trace) →
    ∃ u, N.is_good_transform D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ α ∈ 𝒜, ρ α * u = u * p * α.map (algebraMap ℚ K)
def cocycle_correction_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) e (ι : Type) (𝓕 : Filter ι) (h : vec_2 D.n ℝ → ι → sq_matrix D.n ℂ) c, idempotent_projection D e → D.matrix_entrywise_bounded_analytic c → ∀ U ∈ 𝓝[D.X] c, U ⊆ D.X →
  (∀ q ∈ U, Tendsto (h q) 𝓕 (𝓝 1) ∧ ∀ᶠ i in 𝓕, N.is_good_transform D (h q i) ∧ h q i * e.map ofReal = e.map ofReal * h q i) →
  (∀ g, degree_bound_transfer D g → ∀ q ∈ U, map_to_real_x g *ᵥ q ∈ U → map_to_real_x g *ᵥ c ∈ U → ∀ᶠ i in 𝓕,
    h (map_to_real_x g *ᵥ q) i * le_pow_base_bound D g * (h q i)⁻¹ * e.map ofReal = h (map_to_real_x g *ᵥ c) i * le_pow_base_bound D g * (h c i)⁻¹ * e.map ofReal) →
  ∃ u : ι → sq_matrix D.n ℂ, Tendsto u 𝓕 (𝓝 1) ∧ (∀ᶠ i in 𝓕, N.is_good_transform D (u i) ∧ u i * e.map ofReal = e.map ofReal * u i) ∧ ∀ g, degree_bound_transfer D g →
    U ∈ 𝓝[D.X] (map_to_real_x g *ᵥ c) → ∀ᶠ i in 𝓕, h (map_to_real_x g *ᵥ c) i * le_pow_base_bound D g * (h c i)⁻¹ * u i * e.map ofReal = u i * le_pow_base_bound D g * e.map ofReal
section
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (k : ℕ) {r : ℕ} (θ : vec_2 D.n ℝ → Fin r → ℂ)
structure auxiliary_element_data (p : vec_2 D.n ℝ) (U : Set (vec_2 D.n ℝ)) (S : (ℂ ≃+* ℂ) → ℕ → function_fin_to_complex D → function_fin_to_complex D) (d : vec_2 D.n ℝ → (ℂ ≃+* ℂ) → compatible_data D) : Prop where
  product_sum_eval : ∀ q ∈ U, (∀ᶠ σ in fiber_norm_scaling, (d q σ).σ = σ ∧ (d q σ).y = q ∧ K.lam (d q σ) ^ k = K.lam (d p σ) ^ k) ∧
    Tendsto (fun σ => (d q σ).y') fiber_norm_scaling (𝓝 q) ∧ Tendsto (fun σ => (d q σ).h) fiber_norm_scaling (𝓝 1) ∧
    (∀ w f, k ∣ w → finite_generation_bound D w f → ∀ᶠ σ in fiber_norm_scaling, K.J (d q σ) w f (S σ w f)) ∧
    ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in fiber_norm_scaling, ∀ x ∈ O, ∀ x' ∈ O, valid_params_probabilistic_independence_bounds (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x'
  all : ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → function_fin_to_complex D), (∀ i, finite_generation_bound D (k * j i) (f i)) → ∀ᶠ σ in fiber_norm_scaling, ∀ x ∈ U,
    ∃ c, shift_le_x K k θ (fun y i => S σ k (θ · i) y) σ x c ∧ ∀ i, K.J c (k * j i) (f i) (S σ (k * j i) (f i))
def Eqv (d : compatible_data D) (θ' : vec_2 D.n ℝ → Fin r → ℂ) {ι : Type} (j : ι → ℕ) (f f' : ι → function_fin_to_complex D) (g : sq_matrix D.n ℚ) : Prop :=
  K.flat_up_to_order d k (rational_hat_eval D g k θ) (rational_hat_eval D g k θ') ∧ ∀ i, K.J d (k * j i) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j i) (f i)) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j i) (f' i))
end
def local_contractibility : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ p, D.matrix_entrywise_bounded_analytic p → ∃ ρ S d, (D.n : ℝ) < ρ ∧ auxiliary_element_data K k θ p (reindex_family_via_equiv_structure_transfer_via_reindexing D p ρ) S d
def ball_system_axioms : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ c ∈ D.X, ∀ ρ, growth_bound_structure D (reindex_family_via_equiv_structure_transfer_via_reindexing D c ρ) ∧ ((D.n : ℝ) < ρ → c ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c ρ ∧ ContractibleSpace (reindex_family_via_equiv_structure_transfer_via_reindexing D c ρ)) ∧ (∀ g, matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D g → g.mulVec '' reindex_family_via_equiv_structure_transfer_via_reindexing D c ρ = reindex_family_via_equiv_structure_transfer_via_reindexing D (g *ᵥ c) ρ) ∧
  (∀ ρ' > ρ, ∃ T, IsCompact T ∧ reindex_family_via_equiv_structure_transfer_via_reindexing D c ρ ⊆ T ∧ T ⊆ reindex_family_via_equiv_structure_transfer_via_reindexing D c ρ') ∧ (∀ y ∈ D.X, y ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c ρ ↔ c ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D y ρ) ∧
  ∃ C : ℝ, ∀ y ∈ D.X, y ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c (C * (1 + ‖y‖) ^ 2) ∧ ∀ t, y ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c t → ‖y‖ ≤ C * t
def local_jacobian_extension : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ p, D.matrix_entrywise_bounded_analytic p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → function_fin_to_complex D)
  (𝒢 : Set (sq_matrix D.n ℚ)), (∀ i, finite_generation_bound D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, degree_bound_transfer D g ∧ map_to_real_x g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite →
  (∀ q ∈ Q, D.matrix_entrywise_bounded_analytic q) → ∀ᶠ σ in fiber_norm_scaling, ∃ θ' f', ∀ x ∈ U, ∃ d, shift_le_x K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ (x = p → ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g)
def global_jacobian_gluing : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ (c : compatible_data D) θ' (r₀ l : ℝ) (𝒜 : Set (sq_matrix D.n ℚ)), D.n < r₀ → 1 < l → 𝒜.Finite → 1 ∈ 𝒜 →
  K.flat_up_to_order c k θ θ' → (∀ a ∈ 𝒜, degree_bound_transfer D a ∧ map_to_real_x a *ᵥ c.y' ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r₀ ∧ K.flat_up_to_order c k (rational_hat_eval D a k θ) (rational_hat_eval D a k θ')) →
  (∀ r ≥ r₀, reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' (l * r) ⊆ ⋃ a ∈ 𝒜, (map_to_real_x a).mulVec '' reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r) → (∀ x ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r₀, ∃ d, shift_le_x K k θ θ' c.σ x d) →
  ∃ b_2, Set.EqOn b_2 θ' (reindex_family_via_equiv_structure_transfer_via_reindexing D c.y' r₀) ∧ (∀ i, (b_2 · i) ∈ D.tempered_analytic_functions) ∧ ∀ x ∈ D.X, ∃ d, shift_le_x K k θ b_2 c.σ x d
def global_jacobian_with_equivalence : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → function_fin_to_complex D) (𝒢 : Set (sq_matrix D.n ℚ))
  (Q : Set (vec_2 D.n ℝ)), (∀ i, finite_generation_bound D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, degree_bound_transfer D g) → Q.Finite → (∀ q ∈ Q, D.matrix_entrywise_bounded_analytic q) →
  ∀ᶠ σ in fiber_norm_scaling, ∃ θ' f', (∀ i, (θ' · i) ∈ D.tempered_analytic_functions) ∧ (∀ i, f' i ∈ D.tempered_analytic_functions) ∧ ∀ x ∈ D.X, (∃ d, shift_le_x K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    ∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∃ d, shift_le_x K k θ θ' σ x d ∧ (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g

def rigidity_of_linear_maps {D : data_bundle_almost_complex_lattice_automorphic} {r : ℕ} (η : vec_2 D.n ℝ → Fin r → ℂ) : Prop := ∃ Q : Set (vec_2 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.matrix_entrywise_bounded_analytic q) ∧
  ∀ (σ : ℂ ≃+* ℂ) (A : Matrix (Fin r) (Fin r) ℂ), (∀ x ∈ D.X, ∃ y ∈ D.X, valid_params_probabilistic_independence_bounds (A *ᵥ η x) (σ ∘ η y) ∧ (x ∈ Q → y = x)) →
    (∀ j (P : MvPolynomial (Fin r) ℂ), P.IsHomogeneous j → ((∀ x ∈ D.X, MvPolynomial.eval (η x) P = 0) ↔
      ∀ x ∈ D.X, MvPolynomial.eval (A *ᵥ η x) (P.map (σ : ℂ →+* ℂ)) = 0)) → ∃ t : ℂ, t ≠ 0 ∧ A = t • 1
structure automorphic_data_structure_automorphic_equivariance_bounds (D : data_bundle_almost_complex_lattice_automorphic) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, vec_2 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ cartan_matrix_condition M (w M) (η M) ∧ rigidity_of_linear_maps (η M)
def m_def_14 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, Nonempty (automorphic_data_structure_automorphic_equivariance_bounds D)
def hypothesis_structure_nonzero_weights {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) (Y : automorphic_data_structure_automorphic_equivariance_bounds D) (N : ℕ) (c : compatible_data D) : Prop := K.flat_up_to_order c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.tag_of 3, ∀ i, K.J c (Y.w M) (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (Y.η M · i)) (t • matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (Y.w M) (Y.η M · i))
def positive_definite_implies_membership : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D) Y N, 0 < N → ∀ᶠ σ in fiber_norm_scaling, ∀ x ∈ D.X, ∃ c : compatible_data D, c.σ = σ ∧ c.y' = x ∧ hypothesis_structure_nonzero_weights K Y N c
def ring_structure_axiom : Prop := ∀ (H : Subgroup (RingAut ℂ)) (b : Finset ℂ), (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → σ ∈ H) → (∀ᶠ σ in fiber_norm_scaling, σ ∈ H) →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ ∈ H
def full_point {D : data_bundle_almost_complex_lattice_automorphic} (σ : ℂ ≃+* ℂ) (P : compatible_data D → Prop) : Prop :=
  ∀ y ∈ D.X, (∃ c : compatible_data D, c.σ = σ ∧ c.y = y ∧ P c) ∧ ∃ c : compatible_data D, c.σ = σ ∧ c.y' = y ∧ P c
def algebraic_fixed_point_for_transformations : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (K : matrix_inverse_data D) Y N, 0 < N → ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → full_point σ (hypothesis_structure_nonzero_weights K Y N)

def neighborhood_property : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ e (c : compatible_data D), idempotent_projection D e → (∀ i j, c.σ (e i j) = e i j) → K.flat_up_to_order c k θ θ →
  full_point c.σ (K.flat_up_to_order · k θ θ) → (∀ j f, finite_generation_bound D (k * j) f → (∃ f', finite_generation_bound D (k * j) f' ∧ K.J c (k * j) f f') ∧ ∃ f', finite_generation_bound D (k * j) f' ∧ K.J c (k * j) f' f) ∧
  ∀ g (d : compatible_data D), degree_bound_transfer D g → d.σ = c.σ → d.y = map_to_real_x g *ᵥ c.y → K.flat_up_to_order d k θ θ → ∃ a, degree_bound_transfer D a ∧ map_to_real_x a *ᵥ c.y' = d.y' ∧
    le_pow_base_bound D a * c.h * e.map ofReal = d.h * le_pow_base_bound D g * e.map ofReal ∧
    ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j) f) (fiber_set_bounded_dependence_structure D (map_to_real_x a) (k * j) f')
def equivalence_under_conjugation_subgroup_valuation_equivalence : Prop := universal_property_at_level_3 fun {D} K k {_} θ => ∀ e (c : compatible_data D), idempotent_projection D e → (∀ i j, c.σ (e i j) = e i j) → K.flat_up_to_order c k θ θ →
  full_point c.σ (K.flat_up_to_order · k θ θ) → ∃ ν, structure_equiv_lift D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → degree_bound_transfer D g → finite_generation_bound D (k * j) f → D.symplectic_change_of_basis N (k * j) f' →
    K.J c (k * j) f f' → K.J c (k * j) (fiber_set_bounded_dependence_structure D (map_to_real_x g) (k * j) f) (fiber_set_bounded_dependence_structure D (map_to_real_x (ν N g)) (k * j) f')
def nonempty_for_all_domains : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, Nonempty D.galois_descent_data_approximation_admissibility

end almost_complex_lattice_automorphic.galois_descent_framework
