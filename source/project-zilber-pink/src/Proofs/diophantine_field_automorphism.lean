import Proofs.p_adic_ring_extension
import Proofs.lie_algebra_derivation_lift
import Proofs.extended_witness_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix MvPolynomial NumberField Filter Topology almost_complex_lattice_automorphic.matrix_degree_bounded
open evaluation_subspace (subspace_data_structure lie_subalgebra_carrier_condition matroid_isomorphism differential_matrix_data)
open Subring (inclusion closure)

abbrev filtration_structure_filtration_weight_decomposition := IntermediateField ℚ ℂ
def stabilizer_of_coloring (K : filtration_structure_filtration_weight_decomposition) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ K, σ a = a
def chain_threshold_structure (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M
def structure_special_element_closure_congruence {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (σ : ℂ ≃+* ℂ) (M : ℕ) : Prop := ∃ y y' u, C.is_Galois_equivariant_pair σ y y' u ∧ congruent_mod_n M (u M) 1
structure arithmetic_data_bundle_integral_extension_automorphism (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (s : CoefficientData) (K : filtration_structure_filtration_weight_decomposition) where
  F : Type
  [pair_action_identity : Field F]
  [alg : Algebra algebraic_closure_Q_in_C F]
  L : vec_2 D.n ℝ → Subring F
  ev : ∀ y, L y →+* ℂ
  π : sq_matrix D.n ℚ → F ≃ₐ[algebraic_closure_Q_in_C] F
  k : ℕ
  ζ : sq_matrix D.n ℚ → Fin (C.r 3) → F
  κ : 𝓞 K →+* F
  n : ℕ
  i : Fin n → Fin (C.r 3)
  U : Fin n → MvPolynomial (Fin (C.r 3)) (𝓞 K)
  S : Fin n → Subring F
  P : ∀ j, subspace_data_structure (S j) s.N s.m
  d : Fin n → Fin s.m → Derivation ℤ F F
  𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  E : Fin n → vec_2 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  c : Fin n → Fin n → sq_matrix D.n ℚ → sq_matrix s.N F
attribute [instance] arithmetic_data_bundle_integral_extension_automorphism.pair_action_identity arithmetic_data_bundle_integral_extension_automorphism.alg
namespace arithmetic_data_bundle_integral_extension_automorphism
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} (W : arithmetic_data_bundle_integral_extension_automorphism D C s K)
def set_indicator_representation (y : vec_2 D.n ℝ) (a : W.F) (z : ℂ) : Prop := y ∈ D.X ∧ ∃ h : a ∈ W.L y, W.ev y ⟨a, h⟩ = z
def triplet_structure {S : Subring W.F} (y : vec_2 D.n ℝ) (ε : S →+* ℂ) : Prop := ∀ a : S, W.set_indicator_representation y a (ε a)
def f (i l : Fin (C.r 3)) : W.F := W.ζ 1 l / W.ζ 1 i
def OpSubgroupStructure (M : ℕ) : Subring W.F := ⨅ γ ∈ D.tag_of M, RingHom.eqLocus (W.π (map_int_to_rat γ.1) : W.F →+* W.F) (.id _)
def Z (O : Subring ℂ) (i : Fin (C.r 3)) : Subring W.F := ring_hom_agreement_on_vanishing_elements W.F O ⊔ closure (Set.range (W.f i))
def integral_closure_subring_valuation_subring_equivalence_2 (S : Subring W.F) : Subring W.F := (integralClosure S W.F).toSubring
def B (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) : Subring W.F := W.OpSubgroupStructure M ⊓ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i)
def h (i : Fin (C.r 3)) (j' : Fin W.n) (α : sq_matrix D.n ℚ) : W.F := eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) (W.U j')
def pS (α : sq_matrix D.n ℚ) (S : Subring W.F) : Subring W.F := S.map (W.π α : W.F →+* W.F)
def frame_structure_pade_approximation_main (O : Subring ℂ) (M : ℕ) : Prop := ∀ j, ∃ l : W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F O ≤ W.S j ⊔ W.B O M (W.i j), (inclusion l).Etale ∧ (inclusion l).Finite
def compatible_data (σ : ℂ ≃+* ℂ) (M : ℕ) (u₀ : sq_matrix D.n ℤ) (a a' : W.F) : Prop :=
  ∀ y y' u z, C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) u₀ → W.set_indicator_representation y a z → W.set_indicator_representation y' a' (σ z)
structure group_action_on_matroid (σ : ℂ ≃+* ℂ) (u₀ : ℕ → sq_matrix D.n ℤ) (Ψ : W.F ≃+* W.F) : Prop where
  cs : ∀ c c' : algebraic_closure_Q_in_C, c'.1 = σ c → Ψ (algebraMap _ _ c) = algebraMap _ _ c'
  fx : ∀ i l, Ψ (W.f i l) = W.f i l
  lv : ∀ M, chain_threshold_structure M → ∀ a, (Ψ a ∈ W.OpSubgroupStructure M ↔ a ∈ W.OpSubgroupStructure M) ∧ (a ∈ W.OpSubgroupStructure M → W.compatible_data σ M (u₀ M) a (Ψ a))
  hk : ∀ d α β x x' u, multiplier_structure D D d α → multiplier_structure D D d β → C.is_Galois_equivariant_pair σ x x' u → canonical_submodule_pair u₀ u α β → ∀ i l, Ψ (W.ζ α l / W.ζ 1 i) = W.ζ β l / W.ζ 1 i
variable {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l) (N : ℕ)
structure main_axioms_valuation_subring_equivalence : Prop where
  fin : FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K ∧ 0 < N ∧ ∀ (a : 𝓞 K) (c : algebraic_closure_Q_in_C), c.1 = (a : K) → W.κ a = algebraMap _ _ c
  loc : ∀ y ∈ D.X, (∀ c : algebraic_closure_Q_in_C, W.set_indicator_representation y (algebraMap _ _ c) c) ∧ ∀ a : W.L y, W.ev y a ≠ 0 → a.1⁻¹ ∈ W.L y
  den : ∀ A : Finset W.F, ∃ y ∈ D.X, ∀ a ∈ A, ∃ z, W.set_indicator_representation y a z ∧ (z = 0 → a = 0)
  pull : ∀ d α, multiplier_structure D D d α → ∀ y ∈ D.X, ∀ a z, W.set_indicator_representation y (W.π α a) z ↔ W.set_indicator_representation (transpose_2 α y) a z
  val : ∀ d α, multiplier_structure D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z ⊤ i) ∧ ∀ y ∈ D.X, D.twisted_determinant (le_pow_base_bound α) y ≠ 0 ∧ (C.θ 3 y i ≠ 0 →
    W.set_indicator_representation y (W.ζ α l / W.ζ 1 i) (C.θ 3 (transpose_2 α y) l / (D.twisted_determinant (le_pow_base_bound α) y ^ W.k * C.θ 3 y i)) ∧ W.set_indicator_representation y (W.f i l) (C.θ 3 y l / C.θ 3 y i))
  cocycle_property : ∀ d α d' β, multiplier_structure D D d α → multiplier_structure D D d' β → (∀ i l, W.π α (W.ζ β l / W.ζ 1 i) = W.ζ (β * α) l / W.ζ α i) ∧
    ∀ γ ∈ D.tag_of 3, W.ζ (map_int_to_rat γ.1 * α) = W.ζ α
  compatible_structure_canonical_family : ∀ a, ∃ M, chain_threshold_structure M ∧ a ∈ W.OpSubgroupStructure M
  reg : ∀ y ∈ D.X, ∀ i, C.θ 3 y i ≠ 0 ↔ W.ζ 1 i ≠ 0 ∧ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z ⊤ i) ≤ W.L y
  special_mu_set : ∀ M i (ε : W.B ⊤ M i →+* ℂ), chain_threshold_structure M → (∀ a (c : algebraic_closure_Q_in_C), a.1 = algebraMap _ _ c → ε a = c) → W.ζ 1 i ≠ 0 →
    (∃ T ∈ C.𝒯 3, ∀ l ∈ T, ∀ a, a.1 = W.f i l → ε a ≠ 0) → ∃ y, W.triplet_structure y ε
  sep : ∀ M i (ε : W.B ⊤ M i →+* ℂ) y y', chain_threshold_structure M → W.ζ 1 i ≠ 0 → W.triplet_structure y ε → W.triplet_structure y' ε → ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y
  free : ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, multiplicative_action_instance γ y = y → γ = 1
  p_adic_norm_formula : ∀ i, W.B ⊤ 3 i ≤ W.Z ⊤ i
  act : ∀ σ y y' u, stabilizer_of_coloring K σ → C.is_Galois_equivariant_pair σ y y' u → ∃ Ψ, W.group_action_on_matroid σ u Ψ
  fixed_point_neighborhood_convergence : ∀ M, chain_threshold_structure M → W.frame_structure_pade_approximation_main ⊤ M
  gen : ∀ j, W.S j = closure (Set.range W.κ ∪ Set.range (W.f (W.i j)) ∪ {(N : W.F)⁻¹, (W.h (W.i j) j 1)⁻¹}) ∧ W.h (W.i j) j 1 ≠ 0 ∧
    (∃ e, (W.U j).IsHomogeneous e) ∧ ∃ T ∈ C.𝒯 3, X (W.i j) * ∏ l ∈ T, X l ∣ W.U j
  block_to_move_alt : ∀ T ∈ C.𝒯 3, ∀ i, W.ζ 1 i ≠ 0 → ∃ (a n : ℕ) (b : Fin W.n → _),
    (N : W.F) ^ a * (∏ l ∈ T, W.f i l) ^ n = ∑ j, eval₂ W.κ (W.f i) (b j * W.U j)
  cocycle_ray_open : ∀ M, chain_threshold_structure M → ∀ a ∈ W.OpSubgroupStructure M, ∃ A : Finset algebraic_closure_Q_in_C, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → structure_special_element_closure_congruence C σ M ∧ W.compatible_data σ M 1 a a
  etale_and_subring : ∀ j, good_homomorphism_data (W.P j).t ∧ (W.P j).base_change_data ∧ evaluation_subspace.submodule_extension_structure s (W.S j) ∧ (∀ b a, ((W.P j).d b a).1 = W.d j b a) ∧
    ∀ κ' : 𝓞 K →+* W.S j, (∀ a, (κ' a).1 = W.κ a) → (eval₂Hom κ' (W.P j).t).Etale
  main_matrix_factorization_conclusion : ∀ j (p e : ℕ), p.Prime → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : W.S j →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (R : Type) (_ : CommRing R) (ι : W.S j →+* R) (g : sq_matrix s.N R) (y : R →+* k),
      ι.Etale ∧ matroid_isomorphism (W.P j) W.𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
  fr : ∀ j y (ε : W.S j →+* ℂ), W.triplet_structure y ε → (∃ g, matroid_isomorphism (W.P j) W.𝒬 ε g) ∧ (∀ g, matroid_isomorphism (W.P j) W.𝒬 ε g → Frame s y (g * W.E j y) ∧
    ∃ k ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), g * W.E j y = k * W.E₀) ∧ ∀ γ ∈ D.tag_of 3, W.E j (almost_complex_lattice_automorphic.multiplicative_action_instance γ y) * γ.1.map (Int.cast : ℤ → ℂ) = W.E j y
  perturbed_matrix : ∀ j y (ε₀ : W.S j →+* ℂ) w, W.triplet_structure y ε₀ → D.is_good_embedding_p_adic_galois_framework w → w 0 = y → ∃ ε : ℂ → W.S j →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), W.triplet_structure (w z) (ε z) ∧
    (∀ a, DifferentiableAt ℂ (ε · a) z) ∧ ∀ i k, HasDerivAt (fun z => W.E j (w z) i k)
      (((∑ b, deriv (ε · ((W.P j).t b)) z • ((W.P j).Γ b).map (ε z)) * W.E j (w z)) i k) z
  hk : ∀ j j' d α, multiplier_structure D D d α → (W.P j).equivalence_conditions (W.S j).subtype (W.P j') ((W.π α : W.F →+* W.F).comp (W.S j').subtype) (W.d j) (W.c j j' α) ∧
    ∀ y ∈ D.X, W.S j ≤ W.L y → W.S j' ≤ W.L (transpose_2 α y) → ∃ c₀ : sq_matrix s.N ℂ, (∀ a b, W.set_indicator_representation y (W.c j j' α a b) (c₀ a b)) ∧
      W.E j' (transpose_2 α y) * le_pow_base_bound α = c₀ * W.E j y
def strong_etale_finite (O : Subring ℂ) (d : ℕ) : Prop := W.frame_structure_pade_approximation_main O (3 * d ^ 2) ∧ ∀ α, multiplier_structure D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i)
def global_condition : Prop := ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ v : transcendental_witness p, ∀ d ∈ admissible_moduli D.n p, W.strong_etale_finite v.V.toSubring d
variable {p : ℕ} (v : transcendental_witness p)
structure valuation_subring_properties : Prop where
  pr : p.Prime ∧ ¬ p ∣ 3 * N ∧ main_structure_valuation_subgroup_factorization p v.V ∧ ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V
  etale_and_subring : ∀ M, chain_threshold_structure M → M.Coprime p → W.frame_structure_pade_approximation_main v.V.toSubring M
  iso : ∀ d : ℕ, d.Coprime p → W.strong_etale_finite v.V.toSubring d
  p_adic_norm_formula : ∀ i, W.B v.V.toSubring 3 i ≤ W.Z v.V.toSubring i
  extract_witness_from_existential_bounded_field_degree_framework : ∀ d α y, multiplier_structure D D d α → has_good_index v C y → has_good_index v C (transpose_2 α y)
  modular_product_norm_decay_bound : ∀ M i, chain_threshold_structure M → ∀ b ∈ W.B v.V.toSubring M i, ∃ g, shift_le_out v C M i g ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → W.set_indicator_representation y b (g y)
  extract_witness_from_exists_bounded_complexity_and_field_extension : ∀ M j g, chain_threshold_structure M → M.Coprime p → shift_le_out v C M (W.i j) g → ∃ (n : ℕ) (a : Fin n → v.V) (b : Fin n → ↥(W.S j ⊔ W.B v.V.toSubring M (W.i j))),
    ∀ y ε, W.triplet_structure y ε → g y = ∑ l, a l * ε (b l)
  iterated_f_final_property : ∀ σ M, monotone_predicate_le v.V σ → chain_threshold_structure M → M.Coprime p → ∃ y y' u, C.is_Galois_equivariant_pair σ y y' u ∧ congruent_mod_n M (u M) 1 ∧ ∀ Ψ, W.group_action_on_matroid σ u Ψ → ∀ i,
    ∀ b ∈ W.B v.V.toSubring M i, ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B v.V.toSubring M i
  off : ∀ [Fact p.Prime] σ d α β y y' u u', stabilizer_of_coloring K σ → multiplier_structure D D d α → C.is_Galois_equivariant_pair σ y y' u → C.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 β y') u' → canonical_submodule_pair u u' α β →
    renaming_disjoint_prop v D α → renaming_disjoint_prop v D β
  res : ∀ b ∈ v.V, ∃ c : algebraic_closure_Q_in_C, v.V.valuation (b - c) < 1
def eigenframe_def (S : Subring W.F) (σ : ℂ ≃+* ℂ) : Prop := ∀ c : algebraic_closure_Q_in_C, algebraMap _ _ c ∈ S → σ c = c
def growth_bound_structure (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) (S : Subring W.F) : Prop := chain_threshold_structure M ∧ S ≤ W.OpSubgroupStructure M ∧ ∃ h ∈ W.OpSubgroupStructure M, h ≠ 0 ∧
  h⁻¹ ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (S ⊔ ring_hom_agreement_on_vanishing_elements W.F O) ∧ ∀ a ∈ S, ∃ n, h ^ (n + 1) * a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z O i)
structure valuation_subring_data_valuation_subring_equivalence (V : ValuationSubring ℂ) (M : ℕ) (j : Fin W.n) (S : Subring W.F) : Prop where
  le : W.S j ≤ S
  etale_and_subring : (inclusion le).Etale
  full : W.B V.toSubring M (W.i j) ≤ S ⊔ ring_hom_agreement_on_vanishing_elements W.F V.toSubring
  cocycle_ray_open : W.growth_bound_structure V.toSubring M (W.i j) S
  lift_commute_and_matrix_identity : ∀ σ, (W.eigenframe_def S σ → structure_special_element_closure_congruence C σ M) ∧ (W.eigenframe_def S σ ∨ direct_sum_decomposition V σ → ∀ a ∈ S, W.compatible_data σ M 1 a a)
abbrev orbit_embedding {R : Type} [CommRing R] (x : R →+* v.V) : R →+* ℂ := v.V.subtype.comp x
structure quaternion_structure (M : ℕ) (R : Type) [CommRing R] where
  j : Fin W.n
  S : Subring W.F
  left_right_mul : W.valuation_subring_data_valuation_subring_equivalence v.V M j S
  distance_bound_for_approximants_probabilistic_independence_bounds : M.Coprime p
  lam : S →+* R
  g : sq_matrix s.N R
  to_onnf_abbrev : fast_growing_structure p (lam.comp (inclusion left_right_mul.le) ∘ (W.P j).t)
  iso : matroid_isomorphism (W.P j) W.𝒬 (lam.comp (inclusion left_right_mul.le)) g
  pt : ∃ (x : R →+* v.V) (y : _), W.triplet_structure y ((orbit_embedding v x).comp lam)
variable {W v} {M M' : ℕ} {R R' : Type} [CommRing R] [CommRing R']
abbrev quaternion_structure.φ (δ : W.quaternion_structure v M R) : W.S δ.j →+* R := δ.lam.comp (inclusion δ.left_right_mul.le)
abbrev quaternion_structure.shift_le_x (δ : W.quaternion_structure v M R) (x : R →+* v.V) (y : vec_2 D.n ℝ) : Prop := W.triplet_structure y ((orbit_embedding v x).comp δ.lam)
def quaternion_structure.equivalence_conditions (δ : W.quaternion_structure v M R) (δ' : W.quaternion_structure v M' R') (α : sq_matrix D.n ℚ) (η : R' →+* R) : Prop := (∃ d, multiplier_structure D D d α) ∧
  (∀ a : δ'.S, ∃ h : W.π α a ∈ δ.S, η (δ'.lam a) = δ.lam ⟨_, h⟩) ∧ ∀ a b, (W.c δ.j δ'.j α)⁻¹ a b ∈ δ.S ∧ W.c δ.j δ'.j α a b ∈ δ.S
def quaternion_structure.theta_function_properties_trace_identities_and_valuation_bounds (δ : W.quaternion_structure v M R) (δ' : W.quaternion_structure v M' R') (η : R' →+* R) : Prop := ∃ e : δ'.j = δ.j, δ'.g.map η = δ.g ∧
  ∀ a : W.S δ'.j, η (δ'.φ a) = δ.φ ⟨a.1, e ▸ a.2⟩
variable [Fact p.Prime]
structure compatibility_condition_extension_data_boundedness (a : refined_local_solution_data v C s M) (δ : W.quaternion_structure v M R) (ι : R →+* a.R) : Prop where
  cp : has_relatively_compact_range p ι
  t : ∀ b, a.t b = ι (δ.φ ((W.P δ.j).t b)) ∧ differential_matrix_data (W.P δ.j) (ι.comp δ.φ) (δ.g.map ι) (a.d b) (a.A b)
  on : ∀ x y E, a.is_pull_family x y E ↔ δ.shift_le_x (x.comp ι) y ∧ E = δ.g.map (orbit_embedding v (x.comp ι)) * W.E δ.j y
variable (W v)
def is_compatible_with_data (M : ℕ) : Set (refined_local_solution_data v C s M) := {a | ∃ (R : Type) (_ : CommRing R) (δ : W.quaternion_structure v M R), ∃ ι, compatibility_condition_extension_data_boundedness a δ ι}
structure local_data_compatibility {N : ℕ} (a : tale_data_structure C s K N) (j : Fin W.n) (φ : W.S j →+* a.R) (g : sq_matrix s.N a.R) : Prop where
  etale_and_subring : φ.Etale ∧ matroid_isomorphism (W.P j) W.𝒬 φ g
  t : ∀ b, a.t b = φ ((W.P j).t b) ∧ differential_matrix_data (W.P j) φ g (a.d b) (a.A b)
  on : ∀ x y E, a.is_pull_family x y E ↔ W.triplet_structure y (RingHom.comp x φ) ∧ E = g.map x * W.E j y
def is_complete_family (𝒢 : Set (tale_data_structure C s K N)) : Prop := 𝒢.Finite ∧ (∀ a ∈ 𝒢, ∃ j φ g, W.local_data_compatibility a j φ g) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k]
  (x : W.S j →+* k), ∃ a ∈ 𝒢, ∃ φ g, ∃ y : a.R →+* k, W.local_data_compatibility a j φ g ∧ y.comp φ = x
def fixed_subring_complex : Subring ℂ := ⨅ σ, ⨅ _ : direct_sum_decomposition v.V σ, RingHom.eqLocus (σ : ℂ →+* ℂ) (.id _)
def padic_matrix_convergence (j : Fin W.n) (𝓗 : Set (sq_matrix D.n ℚ)) (q : 𝓗 → W.F) : Prop := ∀ β, q β ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F ⊤) ∧ ∀ σ y y' u u' β' z, direct_sum_decomposition v.V σ →
  C.is_Galois_equivariant_pair σ y y' u → C.is_Galois_equivariant_pair σ (transpose_2 β.1 y) (transpose_2 β'.1 y') u' → canonical_submodule_pair u u' β.1 β'.1 → W.set_indicator_representation y (q β) z → W.set_indicator_representation y' (q β') (σ z)
def germ_data_structure {T : arithmetic_galois_representation_data.structure_equiv_lift} (o : arithmetic_galois_representation_data.arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) (e : Fin (C.r 3) → m.κ) : Prop := ∀ y (τ : T.R →ₐ[arithmetic_galois_representation_data.algebraic_closure_Q_in_C] derivations_valuations_frobenius.analytic_path_structure T ℂ),
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev y f) → ∃ τ' : W.L (o.pr y) →+* derivations_valuations_frobenius.analytic_path_structure T ℂ, (∀ a, MvPowerSeries.constantCoeff (τ' a) =
    W.ev _ a) ∧ ∀ i, C.θ 3 (o.pr y) i ≠ 0 → T.ev y (m.z (e i)) ≠ 0 ∧ ∀ β l a, a.1 = W.ζ (o.mat β) l / W.ζ 1 i →
      τ' a * τ (m.z (e i)) = τ (T.ρ β⁻¹ (m.z (e l)))
end arithmetic_data_bundle_integral_extension_automorphism

end almost_complex_lattice_automorphic.integral_extension_automorphism
