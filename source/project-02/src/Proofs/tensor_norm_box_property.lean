import Proofs.tensor_valuation_kernel

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

def sub_equiv_mapped_inductive : Prop := universally_quantified_prop fun k V V' _ _ _ _ _ => ∀ (U : Submodule k V) (U' : Submodule k V'), ∀ s ∈ box U U',
  ∃ (r : ℕ) (u : Fin r → V) (q : Fin r → V'), LinearIndependent k u ∧ LinearIndependent k q ∧ (∀ l, u l ∈ U) ∧
    (∀ l, q l ∈ U') ∧ s = ∑ l, u l ⊗ₜ[k] q l

def Inter : Prop := universally_quantified_prop fun k V V' _ _ _ _ _ => ∀ U' : Submodule k V',
  (∀ (I : Type) (U : I → Submodule k V), ∀ s ∈ box ⊤ U', (∀ p, s ∈ box (U p) U') → s ∈ box (⨅ p, U p) U') ∧
  ∀ U : Submodule k V, finrank k (box U U') = finrank k U * finrank k U' ∧
    (Module.Finite k U → Module.Finite k U' → Module.Finite k (box U U'))

def injective_selection_from_span_interpolation : Prop := ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [Finite I] (r : ℕ) (v : Fin r → V)
  (J : I → V →ₗ[k] k), (∀ t : I → k, ∃ y ∈ Submodule.span k (Set.range v), ∀ p, J p y = t p) →
    ∃ φ : I → Fin r, Function.Injective φ ∧ ∀ p, J p (v (φ p)) ≠ 0

def tensor_norm_product_basis_property_lattice_reduction_valuation_main_results_3 : Prop := universally_quantified_prop fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (r r' : ℕ) (e : Fin r → V) (e' : Fin r' → V'), orthogonal_basis b ν e → orthogonal_basis b ν' e' →
    orthogonal_basis b (tensor_product_valuation b ν ν' (.span k (Set.range e)) (.span k (Set.range e')))
      (fun p : Fin (r * r') => e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) ∧
    Submodule.span k (Set.range fun p : Fin (r * r') =>
      e (finProdFinEquiv.symm p).1 ⊗ₜ[k] e' (finProdFinEquiv.symm p).2) =
        box (.span k (Set.range e)) (.span k (Set.range e'))

def tensor_norm_submodule_box_property : Prop := universally_quantified_prop fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W' → has_orthogonal_basis b (tensor_product_valuation b ν ν' W W') (box W W') ∧
    (∀ s ∈ box W W', tensor_product_valuation b ν ν' W W' s ≤ 1 → s ∈ tensor_add_subgroup_closure k (bounded_degree_set ν W) (bounded_degree_set ν' W')) ∧
    ∀ v ∈ W, ∀ v' ∈ W', tensor_product_valuation b ν ν' W W' (v ⊗ₜ[k] v') ≤ ν v * ν' v'

def algebraic_tensor_norm_box_property : Prop := universally_quantified_prop fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  transcendental_extension_setup L t → ∀ (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    admissible_norm ν W → admissible_norm ν' W' → admissible_norm (fun b => tensor_product_valuation b.1 (ν b) (ν' b) W W') (box W W')

def exponential_twist_preservation : Prop := universally_quantified_prop fun k V V' _ _ _ _ _ => ∀ (b : Valuation k ℝ≥0) (ν μ : V → ℝ≥0) (ν' μ' : V' → ℝ≥0)
  (W : Submodule k V) (W' : Submodule k V'), has_orthogonal_basis b ν W → has_orthogonal_basis b μ W → has_orthogonal_basis b ν' W' → has_orthogonal_basis b μ' W' →
  (∀ v ∈ W, μ v ≤ ν v) → (∀ v ∈ W', μ' v ≤ ν' v) → ∀ s ∈ tensor_add_subgroup_closure k (bounded_degree_set ν W) (bounded_degree_set ν' W'), s ≠ 0 →
    ∃ (r r' : ℕ) (f : Fin r → V) (f' : Fin r' → V') (γ : Fin r → Fin r' → k) (c : k), (∀ l, f l ∈ W) ∧
      (∀ l, f' l ∈ W') ∧ orthogonal_basis b μ f ∧ orthogonal_basis b μ' f' ∧ c ≠ 0 ∧ s = c • ∑ l, ∑ l', (γ l l' • f l) ⊗ₜ[k] f' l' ∧
      (∀ l l', b (γ l l') ≤ 1) ∧ (∃ l l', b (γ l l') = 1) ∧
      ∀ l l', b (γ l l') = 1 → b c * ν (f l) ≤ 1 ∧ b c * ν' (f' l') ≤ 1

def derivation_kernel_norm_inequality : Prop := universally_quantified_prop fun Ω V V' _ _ _ _ _ => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω),
  transcendental_extension_setup L t → ∀ (τ : ring_hom_data L t → V → ℝ≥0) (ν : ℕ → ring_hom_data L t → V' → ℝ≥0) (S : ℕ → Submodule Ω V)
  (f : ℕ → V →ₗ[Ω] V') (p : ring_hom_data L t → ℝ) (w : ℕ → ℝ) (α : ℝ) (n : ℕ), admissible_norm τ (S 0) →
  (∀ i, S (i + 1) = S i ⊓ LinearMap.ker (f i)) → lipschitz_volume_bound τ (S 0) α → finite_dg_structure p →
  (∀ i < n, admissible_norm (ν i) ((S i).map (f i)) ∧
    ∀ b, p b * w i ≤ drop (ν i b) (derivation_quotient_rule_derivation_quotient_extension (τ b) (f i) (S i)) ((S i).map (f i))) →
    step_mean p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, volume_of_submodule (ν i) ((S i).map (f i)) + |α| * finrank Ω (S 0)

def finite_places_bijection : Prop := ∀ (P scaled_la_minus_delta la G : ℝ) (j c : ℕ), 0 ≤ scaled_la_minus_delta → 10 ^ 6 ≤ j →
  (∀ ε > (0 : ℝ), ∃ c' : ℝ, ∀ n : ℕ,
    P * ∑ i ∈ Finset.range (n * j), ((i * (i - (12 * n + c)) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range (n * j), (la + (24 * n + c + 24 + i : ℝ) * (24 * n + c + 24 + i - 1) / 2 * scaled_la_minus_delta) +
        (ε * (24 * n + c + 24) + c') * (G * (12 * n + c) * (12 * n + 24))) → P ≤ (1 + 1 / 1000) * scaled_la_minus_delta

def monic_of_neg_degree : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (w u u' : F) (i : ℕ),
  ∀ s ∈ kernel_intersection_below_degree D i, u ⊗ₜ[k] u' * s ∈ kernel_intersection_below_degree (w • D) i ∧ iterated_derivation_tensor_map (w • D) i (u ⊗ₜ[k] u' * s) = u * u' * w ^ i * iterated_derivation_tensor_map D i s

def conditional_aeval_evaluation : Prop := ∀ (k : Type) [Field k] (b : Valuation k ℝ≥0) (ρ : ℝ≥0) (N : ℤ) (i : ℕ) (T : Finset ℤ) (γ : ℤ → k),
  ρ ≤ 1 → (∀ l, b (γ l) ≤ ρ ^ ((N - l).natAbs + l.natAbs)) → (∀ j < i, b (∑ l ∈ T, (l : k) ^ j * γ l) ≤ ρ ^ i) →
    b (∑ l ∈ T, (l : k) ^ i * γ l) ≤ ρ ^ i

def valuation_set_closure_property_lattice_reduction_valuation_main_results_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (c : k) (A : Set F), (∀ e, m (algebraMap k F e) = b e) → m ξ = 1 → b c ≤ 1 → (∀ a ∈ A, m a ≤ 1) →
  (∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap k F e + c • ξ * a' + c • ξ⁻¹ * a'') →
    ∀ n, A ⊆ witt_congruence_pair b m ξ (b c) n

def derivation_valuation_filtration_bound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0)
  (ξ : F) (ρ : ℝ≥0) (δ : Derivation k F F) (i : ℕ), ρ ≤ 1 → δ ξ = ξ → (∀ f, m (δ f) ≤ m f) →
  (∀ (T : Finset ℤ) (c : ℤ → k), m (∑ l ∈ T, c l • ξ ^ l) = T.sup fun l => b (c l)) →
    ∀ s ∈ tensor_add_subgroup_closure k (witt_congruence_pair b m ξ ρ i) (witt_congruence_pair b m ξ ρ i), s ∈ kernel_intersection_below_degree δ i → m (iterated_derivation_tensor_map δ i s) ≤ ρ ^ i

def main_prop_structure : Prop := valuation_transcendence_main fun k F _ _ _ _ _ =>
  (∀ (P : valuation_subring_data_reduced_basis_valuation k F) n f, f ∈ center_subring P n ↔ P.upper_tail_sup n f) ∧ ∀ E : divisor_data k F,
  bounded_element_submodule k E = (⨅ P, center_subring P (-E P)) ∧ (∀ E', ∀ f ∈ bounded_element_submodule k E, ∀ f' ∈ bounded_element_submodule k E', f * f' ∈ bounded_element_submodule k (E + E')) ∧
  (∀ f : F, {P : valuation_subring_data_reduced_basis_valuation k F | ¬P.upper_tail_sup (-E P) f}.Finite) ∧ ((genus_2 k F : ℤ) ≤ E.degree_2 → ∃ f ∈ bounded_element_submodule k E, f ≠ 0) ∧
  (2 * (genus_2 k F : ℤ) ≤ E.degree_2 → ∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃ f ∈ bounded_element_submodule k E, f ≠ 0 ∧ P.to_fin_conversion f + E P = 0) ∧
  (∀ f ∈ bounded_element_submodule k E, f ≠ 0 → ∀ T : Finset (valuation_subring_data_reduced_basis_valuation k F), ∑ P ∈ T, (P.to_fin_conversion f + E P) ≤ E.degree_2) ∧
  (2 * (genus_2 k F : ℤ) - 2 < E.degree_2 → ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (h : F),
    ∃ f, P.upper_tail_sup (-E P) (f - h) ∧ ∀ P' ≠ P, P'.upper_tail_sup (-E P') f)

def derivation_valuation_shift_property : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (z : F), P.to_fin_conversion z = 1 →
  (∀ (d : Derivation ℤ k k) a, good_element_condition_growth_sequence_moments d a → (∀ e ≤ (1 : ℤ), P.upper_tail_sup e (a z) → ∀ n f, P.upper_tail_sup n f → P.upper_tail_sup (n + e - 1) (a f)) ∧
    (P.upper_tail_sup 0 (a z) → ∀ f, P.upper_tail_sup 0 f → P.upper_tail_sup 0 (a f)) ∧
    (a z ≠ 0 → P.to_fin_conversion (a z) = 0 → ∀ f, P.to_fin_conversion f ≠ 0 → a f ≠ 0 ∧ P.to_fin_conversion (a f) = P.to_fin_conversion f - 1)) ∧
  ∀ f, P.upper_tail_sup 0 f → (∀ j : ℕ, P.upper_tail_sup 0 (((X.D z)⁻¹ • X.D)^[j] f)) ∧
    ∀ n : ℕ, P.upper_tail_sup n f ↔ ∀ j < n, P.val (((X.D z)⁻¹ • X.D)^[j] f) = 0

def derivation_tensormap_filtration_shift : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (i : ℕ), ∀ s ∈ kernel_intersection_below_degree X.D i,
  (∀ (P : valuation_subring_data_reduced_basis_valuation k F) e e', s ∈ box (center_subring P e) (center_subring P e') → P.upper_tail_sup (e + e' - i * X.K P) (iterated_derivation_tensor_map X.D i s)) ∧
  ∀ E E' : divisor_data k F, s ∈ box (bounded_element_submodule k E) (bounded_element_submodule k E') → iterated_derivation_tensor_map X.D i s ∈ bounded_element_submodule k (E + E' + (i : ℤ) • X.K)

def derivation_kernel_nonzero_intersection : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (j : ℕ) (E : divisor_data k F), j ^ 2 + 6 * j + 9 < 9 * genus_2 k F →
  E.degree_2 = 4 * genus_2 k F - 4 → ∃ s ∈ box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D j, s ≠ 0

def adele_ideal_multiplication_bound : Prop := valuation_transcendence_main fun k F _ _ _ _ _ => ∀ (A B : divisor_data k F) (M : Submodule k F), M ≤ bounded_element_submodule k A →
  (∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃ s ∈ M, s ≠ 0 ∧ P.to_fin_conversion s + A P = 0) → 2 * (genus_2 k F : ℤ) - 2 < (B - A).degree_2 →
    bounded_element_submodule k (A + B) ≤ M * bounded_element_submodule k B

def box_intersection_nonzero_exists : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (E : divisor_data k F) (i : ℕ) (P : valuation_subring_data_reduced_basis_valuation k F),
  (i : ℤ) + 2 * genus_2 k F ≤ E.degree_2 → ∃ s ∈ box (center_subring P (E P + i * X.K P)) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D i, iterated_derivation_tensor_map X.D i s = 1

def step_down_two_index : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (a b : ℤ) (i : ℕ), 2 ≤ genus_2 k F →
  (i : ℤ) + 2 * genus_2 k F ≤ b * (2 * genus_2 k F - 2) → modular_form_existence_property X a b (i + 1) → valuation_filter_convergence_property X (a + 2) b i

def eventual_predicate_stabilization : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (b : ℤ) (i : ℕ), 2 ≤ genus_2 k F →
  ∃ c : ℤ, ∀ a ≥ c, modular_form_existence_property X a b i

def derivation_separation_separable : Prop := valuation_transcendence_main fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] [alg_closed_char_zero_with_transcendental_ext k E]
  (i θ : F →ₐ[k] E), i ≠ θ → ∃ y : valuation_subring_data_reduced_basis_valuation k F, ∀ d a (a' : Derivation ℤ E E), special_point_with_derivation_condition y d a →
    (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def eventually_proj_converges : Prop := valuation_transcendence_main fun k F _ _ _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] (i θ : F →ₐ[k] E),
  (∀ c : E, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0) → i ≠ θ →
    ∃ y : valuation_subring_data_reduced_basis_valuation k F, ∀ d a (a' : Derivation ℤ E E), special_point_with_derivation_condition y d a →
      (∀ f, a' (i f) = i (a f)) → ¬∀ f, a' (θ f) = θ (a f)

def automorphism_orbit_separation : Prop := valuation_transcendence_main fun k F _ _ _ _ _ => genus_2 k F = 1 → ∀ P Q : valuation_subring_data_reduced_basis_valuation k F, P ≠ Q →
  ∃ σ : F ≃ₐ[k] F, (∀ f, P.to_fin_conversion (σ f) = Q.to_fin_conversion f) ∧
    ∃ T : Finset (valuation_subring_data_reduced_basis_valuation k F), 4 ≤ T.card ∧ ∀ R ∈ T, ∀ f, R.to_fin_conversion (σ f) = R.to_fin_conversion f

def ode_fixed_point_lipschitz : Prop := valuation_transcendence_main fun k F _ _ _ _ X => ∀ (σ : F →ₐ[k] F) (R : valuation_subring_data_reduced_basis_valuation k F) (e e' : ℤ) (i : ℕ),
  (∀ f, R.to_fin_conversion (σ f) = R.to_fin_conversion f) → ∀ s ∈ box (center_subring R e) (center_subring R e') ⊓ kernel_intersection_below_degree X.D i,
    R.upper_tail_sup (e + e' + i) (Algebra.TensorProduct.productMap (AlgHom.id k F) σ s)

def box_degree_bound : Prop := valuation_transcendence_main fun k F _ _ _ _ X => genus_2 k F = 1 → ∀ (E E' : divisor_data k F) (i : ℕ),
  ∀ s ∈ box (bounded_element_submodule k E) (bounded_element_submodule k E') ⊓ kernel_intersection_below_degree X.D i, s ≠ 0 → 4 * (i : ℤ) ≤ E.degree_2 + E'.degree_2

def combinatorial_structure_probabilistic_independence_bounds_2 : Prop := valuation_transcendence_main fun k F _ _ _ _ _ => ∀ (E : divisor_data k F) (T : Finset (valuation_subring_data_reduced_basis_valuation k F)) (M : valuation_subring_data_reduced_basis_valuation k F → ℕ)
  (u : valuation_subring_data_reduced_basis_valuation k F → F) (t : valuation_subring_data_reduced_basis_valuation k F → ℕ → k), (∀ P ∈ T, u P ≠ 0 ∧ P.to_fin_conversion (u P) = E P + 1) →
  2 * (genus_2 k F : ℤ) - 2 < E.degree_2 - ∑ P ∈ T, M P →
    ∃ f ∈ bounded_element_submodule k E, ∀ P ∈ T, ∀ N ∈ Finset.Icc 1 (M P), P.basis_enum P.frame_K_of_other_place N (f * u P) = t P N

def nonempty_lattice_reduction_valuation_main_results : Prop := valuation_transcendence_main fun _ _ _ _ _ _ X => Nonempty (extension_frame_data X)

def quasi_basis_conditions : Prop := universal_frame_property fun k F _ _ _ _ X Q =>
  (∀ P' P, Q.weighted_homogeneous_support_condition P' P → Q.Y.K P' = X.K P ∧ ¬Q.list_not_in_image P' ∧
    ∀ f, P.upper_tail_sup 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f)) ∧
  ∀ P', Q.list_not_in_image P' → Q.Y.K P' = 0 ∧ P'.to_fin_conversion (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) = 1 ∧
    (∀ f, P'.to_fin_conversion (Q.j f) = 0) ∧ ∃ θ : F →ₐ[k] Q.Φ, ∀ f, θ f = P'.val (Q.j f)

def injective_embedding_span : Prop := universal_frame_property fun _ _ _ _ _ _ X Q => Function.Injective Q.ι ∧
  (∀ n : ℤ, ∀ s ∈ box ⊤ (X.R n 0), Q.ι s ∈ Q.Y.R n 0) ∧
  ∀ n ≥ (2 : ℤ), Q.Y.R n 0 = .span Q.Φ (Q.j '' X.R n 0)

def unique_delta_existence : Prop := universal_frame_property fun _ _ _ _ _ _ _ Q => ∃! Δ, Q.equivariance_condition_scaled_gamma_and_measure_construction Δ

def delta_box_characterization : Prop := universal_frame_property fun _ F _ _ _ _ X Q => ∀ Δ, Q.equivariance_condition_scaled_gamma_and_measure_construction Δ → ∀ n : ℕ,
  (∀ s, s ∈ kernel_intersection_below_degree X.D n ↔ Δ.upper_tail_sup n (Q.ι s)) ∧ ∀ (r : ℕ) (c : Fin r → Q.Φ) (q : Fin r → F),
    Δ.upper_tail_sup n (∑ l, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l, c l * Q.i (X.D^[m] (q l)) = 0

def delta_module_inclusion : Prop := universal_frame_property fun _ _ _ _ _ _ X Q => ∀ Δ, Q.equivariance_condition_scaled_gamma_and_measure_construction Δ → ∀ (a b : ℤ) (i : ℕ), 2 ≤ b →
  modular_form_existence_property X a b i → Q.Y.R b (-Finsupp.single Δ (i : ℤ)) ≤ .span Q.Φ (Q.ι '' box_kernel_intersection X a b i)

def tensor_span_reflection : Prop := universal_frame_property fun k F _ _ _ _ _ Q => ∀ (A : Set (F ⊗[k] F)) (e : F ⊗[k] F),
  Q.ι e ∈ Submodule.span Q.Φ (Q.ι '' A) → e ∈ Submodule.span F A

def additive_closure_property : Prop := universal_frame_property fun k F _ _ _ _ X Q => ∀ Δ, Q.equivariance_condition_scaled_gamma_and_measure_construction Δ → ∀ (a b a' b' : ℤ) (i i' : ℕ), 2 ≤ b →
  2 * (genus_2 k F : ℤ) - 2 < (b - b') * (2 * genus_2 k F - 2) - i + i' → Q.independent_pair_structure Δ a' b' i' → modular_form_existence_property X a b i →
    modular_form_existence_property X (a + a') (b + b') (i + i')

def box_intersection_existence : Prop := universal_frame_property fun k F _ _ _ _ X Q => ∀ (E : divisor_data k F) (i : ℕ), E.degree_2 ≤ 4 * genus_2 k F - 4 →
  ∀ s ∈ box (bounded_element_submodule k E) (bounded_element_submodule k E) ⊓ kernel_intersection_below_degree X.D i, s ≠ 0 → ∀ P' P, Q.weighted_homogeneous_support_condition P' P →
    ∃ s' ∈ box_kernel_intersection X 12 12 i, s' ≠ 0 ∧ P'.to_fin_conversion (Q.ι s') + 12 * X.K P = 0

def single_element_mapping : Prop := universal_frame_property fun k F _ _ _ _ _ Q => ∀ (o y : valuation_subring_data_reduced_basis_valuation k F) d a a' A, special_point_with_derivation_condition y d a → Q.common_orthogonal a a' A →
  ∀ (m m' : ℤ), ∀ s ∈ box (bounded_element_submodule k (.single o m + .single y m')) (bounded_element_submodule k (.single o m + .single y m')),
    ∃ s' ∈ box (bounded_element_submodule k (.single o (m + 1) + .single y (m' + 2))) (bounded_element_submodule k (.single o (m + 1) + .single y (m' + 2))),
      Q.ι s' = A (Q.ι s)

def valuation_degree_property : Prop := universal_frame_property fun k F _ _ _ _ _ Q => ∀ Δ, Q.equivariance_condition_scaled_gamma_and_measure_construction Δ →
  (∀ a a' A, Q.common_orthogonal a a' A → ∀ n f, Δ.upper_tail_sup n f → Δ.upper_tail_sup n (A f)) ∧
  ∀ P', Q.list_not_in_image P' → P' ≠ Δ → ∃ y : valuation_subring_data_reduced_basis_valuation k F, ∀ d a a' A, special_point_with_derivation_condition y d a → Q.common_orthogonal a a' A →
    ∀ f, P'.to_fin_conversion f ≠ 0 → A f ≠ 0 ∧ P'.to_fin_conversion (A f) = P'.to_fin_conversion f - 1

def bounded_valuation_existence : Prop := universal_frame_property fun k F _ _ _ _ X Q => (∀ y : valuation_subring_data_reduced_basis_valuation k F, ∃ d a, special_point_with_derivation_condition y d a) →
  ∀ Δ, Q.equivariance_condition_scaled_gamma_and_measure_construction Δ → ∀ (o : valuation_subring_data_reduced_basis_valuation k F) (m : ℤ) (i : ℕ), m ≤ 4 * genus_2 k F - 4 →
  ∀ s ∈ box (bounded_element_submodule k (.single o m)) (bounded_element_submodule k (.single o m)) ⊓ kernel_intersection_below_degree X.D i, s ≠ 0 → ∀ P', Q.list_not_in_image P' →
    (0 ≤ P'.to_fin_conversion (Q.ι s) ∧ P'.to_fin_conversion (Q.ι s) ≤ 6 * genus_2 k F - 6) ∧
    (∃ s' ∈ box_kernel_intersection X 12 12 i, s' ≠ 0 ∧ P'.to_fin_conversion (Q.ι s') = P'.to_fin_conversion (Q.ι s)) ∧
    (P' ≠ Δ → ∃ s' ∈ box_kernel_intersection X 12 12 i, s' ≠ 0 ∧ P'.to_fin_conversion (Q.ι s') = 0)

def quadratic_bound_existence : Prop := universal_frame_property fun k F _ _ _ _ _ Q => (∀ y : valuation_subring_data_reduced_basis_valuation k F, ∃ d a, special_point_with_derivation_condition y d a) →
  ∀ Δ, Q.equivariance_condition_scaled_gamma_and_measure_construction Δ → Q.independent_pair_structure Δ 12 12 0 ∧ ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * genus_2 k F →
    ∃ j₀ ≥ j, j₀ + 6 ≤ 6 * genus_2 k F ∧ Q.independent_pair_structure Δ 12 12 j₀

def scaled_index_existence_lattice_reduction_valuation_main_results_3 : Prop := valuation_transcendence_main fun k F _ _ _ _ X => (∀ y : valuation_subring_data_reduced_basis_valuation k F, ∃ d a, special_point_with_derivation_condition y d a) →
  ∀ j : ℕ, j ^ 2 + 6 * j + 9 < 9 * genus_2 k F → ∃ j₀ ≥ j, ∃ c ≥ 24, ∀ n i : ℕ, i < n * j₀ →
    valuation_filter_convergence_property X (12 * n + c : ℕ) (12 * n + 24 : ℕ) i

def tensor_product_bound : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X _ S M => ∀ (a a' : ℤ) (i : ℕ) v,
  (∀ s ∈ tensor_add_subgroup_closure Ω {q | M.minimal_bound_implies_main X a v q ≤ 1} {q | M.minimal_bound_implies_main X a' v q ≤ 1}, s ∈ kernel_intersection_below_degree X.D i →
    M.minimal_bound_implies_main X (a + a' + i) v (iterated_derivation_tensor_map X.D i s) ≤ 1) ∧
  ∀ (I : Type) [Fintype I] (q q' : I → F), (∀ l, M.minimal_bound_implies_main X a v (q l) ≤ 1) → (∀ l, M.minimal_bound_implies_main X a' v (q' l) ≤ 1) →
    ∑ l, q l ⊗ₜ[Ω] q' l ∈ kernel_intersection_below_degree X.D i → ∑ l, M.scaled_reduction X a (q l) v ⊗ₜ[L] M.scaled_reduction X a' (q' l) v ∈ kernel_intersection_below_degree (S.X v).D i

def galois_action_invariant : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b _ M => (∀ c, b c ≤ 1 → ∃ c', b (c - algebraMap L Ω c') < 1) ∧
  ∀ (n : ℤ) v, has_orthogonal_basis b (M.minimal_bound_implies_main X n v) (X.R n 0) ∧ (∀ (c : Ω) q, M.minimal_bound_implies_main X n v (c • q) = b c * M.minimal_bound_implies_main X n v q) ∧
  (∀ q, M.minimal_bound_implies_main X n v q ≤ 1 → (M.scaled_reduction X n q v ≠ 0 ↔ M.minimal_bound_implies_main X n v q = 1)) ∧
  (1 ≤ n → has_orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) (X.R n 0) ∧ ∀ q ∈ X.R n 0, M.minimal_bound_implies_main X n v q ≤ frame_sup_norm_reduced_basis_valuation X n b q) ∧
  ∀ (r : ℕ) (e : Fin r → F), (orthogonal_basis b (M.minimal_bound_implies_main X n v) e → LinearIndependent L fun l => M.scaled_reduction X n (e l) v) ∧
    ∀ (c : Fin r → Ω) (c' : Fin r → L), (∀ l, M.minimal_bound_implies_main X n v (e l) ≤ 1) → (∀ l, b (c l - algebraMap L Ω (c' l)) < 1) →
      M.scaled_reduction X n (∑ l, c l • e l) v = ∑ l, c' l • M.scaled_reduction X n (e l) v

def valuation_lower_bound_lattice_reduction_valuation_main_results : Prop := frame_valuation_uniform_property fun _ Ω _ _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, ∀ (a a' : ℤ) (i N : ℕ),
  2 ≤ a → 2 ≤ a' → ∀ s ∈ valuation_box_kernel_set X b a a' i, ∀ (c : Ω), ∀ y ∈ bounded_degree_set (frame_sup_norm_reduced_basis_valuation X (a + a' + i) b) (X.R (a + a' + i) 0),
  c ≠ 0 → iterated_derivation_tensor_map X.D i s = c • y → M.scaled_reduction X (a + a' + i) y β.1 ≠ 0 →
  β.2.to_fin_conversion (M.scaled_reduction X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) ≤ N → (i - N : ℝ) * M.chain_property β / 2 ≤ neg_log (b c)

def integral_existence_bound : Prop := frame_valuation_uniform_property fun L _ _ _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, genus_2 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (n : ℤ) (μ : ℝ≥0), 1 ≤ n → μ ≠ 0 → ∃ E : divisor_data L (S.K β.1),
    (E.degree_2 - n : ℝ) * M.chain_property β ≤ neg_log μ ∧
      ∀ q ∈ X.R n 0, M.minimal_bound_implies_main X n β.1 q = 1 → μ * frame_sup_norm_reduced_basis_valuation X n b q ≤ 1 → M.scaled_reduction X n q β.1 ∈ bounded_element_submodule L E

def scaled_valuation_bound_lattice_reduction_valuation_main_results : Prop := frame_valuation_uniform_property fun L Ω _ _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, genus_2 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → ∀ s ∈ valuation_box_kernel_set X b a a' i, ∀ (c : Ω) y, c ≠ 0 →
  iterated_derivation_tensor_map X.D i s = c • y → M.minimal_bound_implies_main X (a + a' + i) β.1 y = 1 → (4 * i - a - a' : ℝ) * M.chain_property β / 2 ≤ neg_log (b c)

def coefficient_interpolation : Prop := ∀ (L : Type) [Field L] (S : galois_frame_structure L) (n : ℤ) (m : S.dependent_pair_type → ℕ) (t : S.dependent_pair_type → ℕ → L),
  (∀ v, 0 < S.d v → ∑ β ∈ S.two_element_finset with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ y ∈ S.poly_degree_bound_structure n 0, ∀ β ∈ S.two_element_finset, ∀ N ∈ Finset.Icc 1 (m β), β.2.basis_enum β.2.frame_K_of_other_place N (y β.1 * S.gen β ^ n) = t β N

def injective_mapping_existence : Prop := frame_valuation_uniform_property fun _ Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ (n : ℤ) (m : S.dependent_pair_type → ℕ) (r : ℕ) (e : Fin r → F),
  2 ≤ n → Submodule.span Ω (Set.range e) = X.R n 0 → orthogonal_basis b (frame_sup_norm_reduced_basis_valuation X n b) e →
  (∀ v, 0 < S.d v → ∑ β ∈ S.two_element_finset with β.1 = v, (m β : ℤ) < (n - 1) * S.d v) →
    ∃ φ : {p : S.dependent_pair_type × ℕ // p.1 ∈ S.two_element_finset ∧ p.2 ∈ Finset.Icc 1 (m p.1)} → Fin r, Function.Injective φ ∧
      ∀ p, M.scaled_reduction X n (e (φ p)) p.1.1.1 ≠ 0 ∧ p.1.1.2.to_fin_conversion (M.scaled_reduction X n (e (φ p)) p.1.1.1 * S.gen p.1.1 ^ n) ≤ p.1.2

def step_condition : Prop := frame_valuation_uniform_property fun _ Ω F _ _ _ _ _ _ X b _ _ => ∀ (a a' : ℤ) (i : ℕ), 2 ≤ a → 2 ≤ a' → valuation_filter_convergence_property X a a' i →
  ∃ (r : ℕ) (e : Fin r → F) (c : Fin r → Ω), good_basis_condition_lattice_reduction_valuation_main_results X b a a' i e c ∧ lift_scale_factor X b a a' i = ∑ l, neg_log (b (c l))

def quadratic_norm_inequality : Prop := frame_valuation_uniform_property fun _ Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F)
  (c : Fin r → Ω) (τ : S.dependent_pair_type → ℝ), 3 ≤ a → 3 ≤ a' → good_basis_condition_lattice_reduction_valuation_main_results X b a a' i e c → (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) →
  (∀ v, ∑ β ∈ S.two_element_finset with β.1 = v, τ β ≤ S.d v) →
    (∑ β ∈ S.two_element_finset, (2 * τ β - τ β ^ 2) * M.chain_property β / 2) * (i * (i - 1) / 2) ≤ ∑ l, neg_log (b (c l))

def main_inequality_with_sum_bound : Prop := frame_valuation_uniform_property fun L Ω F _ _ _ _ _ _ X b S M => S.degree_parity_condition → ∀ β ∈ S.two_element_finset, genus_2 L (S.K β.1) = 1 →
  S.d β.1 = 1 → ∀ (a a' : ℤ) (i r : ℕ) (e : Fin r → F) (c : Fin r → Ω), 2 ≤ a → 2 ≤ a' → good_basis_condition_lattice_reduction_valuation_main_results X b a a' i e c →
    i * ((4 * i - a - a') * M.chain_property β / 2) ≤ ∑ l, neg_log (b (c l))

def pointwise_lower_bound : Prop := uniformly_for_all_frames fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus_2 Ω F → ∀ p, valuation_threshold_property L X b p →
  ∀ a a' i : ℕ, 3 ≤ a' → a' ≤ a → valuation_filter_convergence_property X a a' i → p * (((i * (i - a) : ℕ) : ℝ) / 2) ≤ lift_scale_factor X b a a' i

def uniform_derivation_witness : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ p : ring_hom_data L t → ℝ, finite_dg_structure p →
  (∀ b, valuation_threshold_property L C.X b.1 (p b)) → ∀ (a a' n : ℕ) (α α' : ℝ), 3 ≤ a' → a' ≤ a → (∀ i < n, valuation_filter_convergence_property C.X a a' i) →
  lipschitz_volume_bound (C.ν a) (C.X.R a 0) α → lipschitz_volume_bound (C.ν a') (C.X.R a' 0) α' →
    step_mean p * ∑ i ∈ Finset.range n, ((i * (i - a) : ℕ) : ℝ) / 2 ≤
      ∑ i ∈ Finset.range n, volume_of_submodule (C.ν (a + a' + i)) (C.X.R (a + a' + i) 0) +
        |α + α'| * (4 * genus_2 Ω F ^ 2 * a * a')

def uniform_to_system : Prop := sub_equiv_mapped_inductive
def prop_c_implies_d : Prop := Inter
def injective_selection_conclusion_alias : Prop := injective_selection_from_span_interpolation
def tensor_norm_product_basis_hypothesis_alias : Prop := tensor_norm_product_basis_property_lattice_reduction_valuation_main_results_3
def hypothesis_implies_conclusion_lattice_reduction_valuation_main_results : Prop := tensor_norm_product_basis_property_lattice_reduction_valuation_main_results_3 → tensor_norm_submodule_box_property
def triple_implication_lattice_reduction_valuation_main_results : Prop := combined_axioms_bundle → tensor_norm_product_basis_property_lattice_reduction_valuation_main_results_3 → tensor_norm_submodule_box_property → algebraic_tensor_norm_box_property
def single_hypothesis_implies_a_lattice_reduction_valuation_main_results_2 : Prop := combined_axioms_bundle → exponential_twist_preservation
def single_hypothesis_implies_b : Prop := combined_axioms_bundle → derivation_kernel_norm_inequality
def order_section_nonvanishing_alias : Prop := finite_places_bijection
def lead_condition_conclusion_alias : Prop := monic_of_neg_degree
def nullity_monotonicity : Prop := conditional_aeval_evaluation
def valuation_set_closure_conclusion_alias : Prop := valuation_set_closure_property_lattice_reduction_valuation_main_results_3
def hypothesis_implies_conclusion_pair : Prop := conditional_aeval_evaluation → derivation_valuation_filtration_bound
def prop_implies_lattice_reduction_valuation_main_results_3 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure
def prop_implies_lattice_reduction_valuation_main_results_4 : Prop := conjecture_bundle_reduced_basis_valuation → derivation_valuation_shift_property
def prop_chain_to_lattice_reduction_valuation_main_results_2 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → derivation_valuation_shift_property → monic_of_neg_degree → derivation_tensormap_filtration_shift
def prop_chain_to_lattice_reduction_valuation_main_results_3 : Prop := conjecture_bundle_reduced_basis_valuation → Inter → derivation_tensormap_filtration_shift → derivation_kernel_nonzero_intersection
def prop_implies_lattice_reduction_valuation_main_results_5 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → adele_ideal_multiplication_bound
def prop_chain_to_lattice_reduction_valuation_main_results_4 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → derivation_valuation_shift_property → monic_of_neg_degree → box_intersection_nonzero_exists
def prop_chain_to_lattice_reduction_valuation_main_results_5 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → sub_equiv_mapped_inductive → Inter → derivation_tensormap_filtration_shift → box_intersection_nonzero_exists → step_down_two_index
def prop_implies_lattice_reduction_valuation_main_results_6 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → sub_equiv_mapped_inductive → eventual_predicate_stabilization
def prop_implies_lattice_reduction_valuation_main_results_7 : Prop := conjecture_bundle_reduced_basis_valuation → derivation_valuation_shift_property → derivation_separation_separable
def prop_implies_lattice_reduction_valuation_main_results_8 : Prop := conjecture_bundle_reduced_basis_valuation → derivation_separation_separable → eventually_proj_converges
def prop_chain_to_lattice_reduction_valuation_main_results_6 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → derivation_valuation_shift_property → automorphism_orbit_separation
def prop_chain_to_lattice_reduction_valuation_main_results_7 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → derivation_valuation_shift_property → monic_of_neg_degree → ode_fixed_point_lipschitz
def prop_chain_to_lattice_reduction_valuation_main_results_8 : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → sub_equiv_mapped_inductive → automorphism_orbit_separation → ode_fixed_point_lipschitz → box_degree_bound
def lattice_axioms_to_linear_independence_vanishing : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → combinatorial_structure_probabilistic_independence_bounds_2
def prop_implies_lattice_reduction_valuation_main_results_10 : Prop := conjecture_bundle_reduced_basis_valuation → nonempty_lattice_reduction_valuation_main_results
def prop_implies_lattice_reduction_valuation_main_results_11 : Prop := conjecture_bundle_reduced_basis_valuation → derivation_valuation_shift_property → quasi_basis_conditions
def prop_imp_chain_a_lattice_reduction_valuation_main_results : Prop := conjecture_bundle_reduced_basis_valuation → quasi_basis_conditions → injective_embedding_span
def prop_imp_chain_b : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → quasi_basis_conditions → injective_embedding_span → unique_delta_existence
def prop_imp_chain_c : Prop := conjecture_bundle_reduced_basis_valuation → derivation_valuation_shift_property → quasi_basis_conditions → delta_box_characterization
def prop_imp_chain_d : Prop := conjecture_bundle_reduced_basis_valuation → quasi_basis_conditions → injective_embedding_span → delta_box_characterization → delta_module_inclusion
def prop_alias_tensor_span_reflection : Prop := tensor_span_reflection
def prop_imp_chain_e : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → adele_ideal_multiplication_bound → quasi_basis_conditions → injective_embedding_span → delta_box_characterization → delta_module_inclusion → tensor_span_reflection → additive_closure_property
def prop_imp_chain_f : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → sub_equiv_mapped_inductive → monic_of_neg_degree → quasi_basis_conditions → injective_embedding_span → box_intersection_existence
def prop_imp_chain_g : Prop := conjecture_bundle_reduced_basis_valuation → derivation_valuation_shift_property → single_element_mapping
def prop_imp_chain_h_lattice_reduction_valuation_main_results : Prop := conjecture_bundle_reduced_basis_valuation → derivation_valuation_shift_property → eventually_proj_converges → quasi_basis_conditions → unique_delta_existence → valuation_degree_property
def prop_imp_chain_i_lattice_reduction_valuation_main_results : Prop := conjecture_bundle_reduced_basis_valuation → main_prop_structure → quasi_basis_conditions → injective_embedding_span → delta_box_characterization → single_element_mapping → valuation_degree_property → bounded_valuation_existence
def prop_imp_chain_j : Prop := conjecture_bundle_reduced_basis_valuation → derivation_kernel_nonzero_intersection → quasi_basis_conditions → injective_embedding_span → delta_box_characterization → box_intersection_existence → bounded_valuation_existence → quadratic_bound_existence
def prop_imp_chain_k : Prop := nonempty_lattice_reduction_valuation_main_results → unique_delta_existence → quadratic_bound_existence → eventual_predicate_stabilization → additive_closure_property → step_down_two_index → scaled_index_existence_lattice_reduction_valuation_main_results_3
def prop_imp_chain_l : Prop := main_structure_reduced_basis_valuation → differential_operator_structure → monic_of_neg_degree → tensor_product_bound
def implication_prop_f_g_to_h : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → main_structure_reduced_basis_valuation → differential_operator_structure → galois_action_invariant
def prop_imp_chain_n : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → approximation_refinement_reduced_basis_valuation → monic_of_neg_degree → valuation_set_closure_property_lattice_reduction_valuation_main_results_3 → derivation_valuation_filtration_bound → valuation_lower_bound_lattice_reduction_valuation_main_results
def prop_imp_chain_o_lattice_reduction_valuation_main_results_3 : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → galois_action_invariant → integral_existence_bound
def implication_chain_a_lattice_reduction_valuation_main_results : Prop := main_structure_reduced_basis_valuation → exponential_twist_preservation → box_degree_bound → tensor_product_bound → galois_action_invariant → integral_existence_bound → scaled_valuation_bound_lattice_reduction_valuation_main_results
def implication_chain_b_lattice_reduction_valuation_main_results : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → combinatorial_structure_probabilistic_independence_bounds_2 → coefficient_interpolation
def loc_prop_9 : Prop := conjecture_bundle_reduced_basis_valuation → main_structure_reduced_basis_valuation → injective_selection_from_span_interpolation → galois_action_invariant → coefficient_interpolation → injective_mapping_existence
def implication_chain_d_lattice_reduction_valuation_main_results : Prop := combined_axioms_bundle → differential_operator_structure → tensor_norm_submodule_box_property → tensor_product_bound → galois_action_invariant → step_condition
def implication_chain_e_lattice_reduction_valuation_main_results : Prop := main_structure_reduced_basis_valuation → valuation_lower_bound_lattice_reduction_valuation_main_results → injective_mapping_existence → quadratic_norm_inequality
def implication_chain_f_lattice_reduction_valuation_main_results : Prop := galois_action_invariant → scaled_valuation_bound_lattice_reduction_valuation_main_results → injective_mapping_existence → main_inequality_with_sum_bound
def implication_chain_g_lattice_reduction_valuation_main_results : Prop := main_structure_reduced_basis_valuation → step_condition → quadratic_norm_inequality → main_inequality_with_sum_bound → pointwise_lower_bound
def long_chain_implies_uniform_derivation_witness : Prop :=
  conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → Inter → tensor_norm_submodule_box_property → algebraic_tensor_norm_box_property → derivation_kernel_norm_inequality → pointwise_lower_bound → uniform_derivation_witness
def base_implies_global_bound : Prop := derivation_extension_and_trace → delta_function_and_lacunary_formula → nonnegativity_and_upper_bound → scaled_index_existence_lattice_reduction_valuation_main_results_3 → uniform_derivation_witness → finite_places_bijection → power_condition

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
