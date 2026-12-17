import Proofs.algebraic_independence_transfer_3
import Proofs.transfer_structure_congruence
import Proofs.bounded_function_subalgebra
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (monic_bounded_coeff_condition eval_ring_hom_transcendence_valuation_bounds_3)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)
open almost_complex_lattice_automorphic.N (spectral_gap_data)
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant spectral_sl2_analytic)

structure derivation_eval_structure (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) where
  d : Fin N → Derivation ℂ A A
  ev : A →ₐ[ℂ] ℂ
namespace derivation_eval_structure
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : derivation_eval_structure A N)
def cons_vector : List (Fin N) → A → ℂ
  | [], f => R.ev f
  | a :: w, f => cons_vector w (R.d a f)
def derivation_orbit_set {ι : Type} (G : ι → A) (M : ℕ) : Set ℂ := {z | ∃ t w, w.length ≤ M ∧ z = R.cons_vector w (G t)}
def Flat (M : ℕ) (f : A) : Prop := ∀ w, w.length ≤ M → R.cons_vector w f = 0
def ideal_map_preservation (f : Fin (N + 1) → A) : Matrix (Fin (N + 1)) (Fin (N + 1)) A := of fun i => Fin.cons (f i) fun p => R.d p (f i)
def Loc : Prop := ∀ a, R.ev a ≠ 0 → IsUnit a
def Sub (ψ : A →ₐ[ℂ] A) (T : sq_matrix N ℂ) : Prop := ∀ x, R.ev (ψ x) = R.ev x ∧ ∀ a, R.d a (ψ x) = ∑ b, T b a • ψ (R.d b x)
end derivation_eval_structure
def uniform_property_across_locals (P : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ), derivation_eval_structure A N → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) (R : derivation_eval_structure A N), P A N R
abbrev vanishing_ideal_cone_geometry (z : ℂ) : Prop := IsAlgebraic ℚ z
def homogeneous_scaling_property {σ S : Type} [CommRing S] (j : ℕ) (p : Polynomial (MvPolynomial σ S)) : Prop :=
  ∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e))

def derivative_evaluation_bound : Prop := uniform_property_across_locals fun A _ _ N R => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → A) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ), (∀ ν, vanishing_ideal_cone_geometry (P.coeff ν) ∧ ∀ t r, vanishing_ideal_cone_geometry ((Q t r).coeff ν)) → vanishing_ideal_cone_geometry l →
  (∀ a, vanishing_ideal_cone_geometry (Λ a) ∧ ∀ r, vanishing_ideal_cone_geometry (R.cons_vector [a] (G (b r)))) → (∀ t, vanishing_ideal_cone_geometry (R.ev (G t))) → R.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * R.d a (G t) = ∑ r, aeval G (Q t r) * R.d a (G (b r))) →
  (∀ w r, R.cons_vector w (G (b' r)) = l * (w.map Λ).prod * R.cons_vector w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : sq_matrix n ℂ) - of fun r s => R.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  ∃ (K : vector_field_and_frame_conditions) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, spectral_gap_data K (R.derivation_orbit_set G M) (2 ^ (M + 2) ^ c)
def flatness_vanishing_criterion : Prop := uniform_property_across_locals fun A _ _ N R => IsDomain A → R.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → A) (I : Fin (N + 1) → κ),
  R.ev (R.ideal_map_preservation (φ ∘ I)).det ≠ 0 → (∀ a, ∃ (e : ℕ) (P : MvPolynomial (Option (Fin (N + 1))) ℂ), P ≠ 0 ∧ P.IsHomogeneous e ∧
    aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  ∃ c : ℕ, ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → R.Flat (c * e) (aeval φ P) → aeval φ P = 0
def integral_lift_result : Prop := ∀ (K : vector_field_and_frame_conditions) (r : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ, uniform_property_across_locals fun A _ _ _ R => ∀ (ι : Type) (t : Fin r → A) (f : ι → A)
  (j d M H : ℕ) (p : Polynomial (MvPolynomial (Fin r) ℂ)), spectral_gap_data K (R.derivation_orbit_set t M ∪ R.derivation_orbit_set f M) (2 ^ H) → p.Monic → p.natDegree ≤ d →
  homogeneous_scaling_property j p → (∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) → ∃ (n : ℕ) (p' : Polynomial (MvPolynomial (Fin r) ℤ)), 0 < n ∧
    monic_bounded_coeff_condition p' ((M + H + j + d + 2) ^ c) ∧ p'.natDegree ≤ c * d ∧ homogeneous_scaling_property j p' ∧
    ∀ a, R.Flat M (p'.eval₂ (eval₂Hom (Int.castRingHom A) t) (n * f a))
def self_referential_le_bound_2 : Prop := ∀ (K : vector_field_and_frame_conditions) (N k : ℕ), ∃ c : ℕ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (R : derivation_eval_structure A N) (κ ι : Type) (φ : κ → A)
  (ψ : ι → A →ₐ[ℂ] A) (T : ι → sq_matrix N ℂ) (z : ℂ) (M H : ℕ), (∀ g, R.Sub (ψ g) (T g)) →
  spectral_gap_data K (R.derivation_orbit_set φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}) (2 ^ H) →
  spectral_gap_data K (R.derivation_orbit_set φ M ∪ R.derivation_orbit_set (fun p : ι × (Fin (N + 1) → κ) × Fin (N + 1) × κ => z •
    ((R.ideal_map_preservation (Function.update (φ ∘ p.2.1) p.2.2.1 ((T p.1).det ^ k • ψ p.1 (φ p.2.2.2)))).det * (R.ideal_map_preservation (φ ∘ p.2.1)).det ^ (k - 1))) M)
      (2 ^ (M + H + 2) ^ c)
def nonsingular_matrix_diagonalization : Prop := ∀ (N : ℕ) (J W : sq_matrix (N + 1) ℂ) (T : sq_matrix N ℂ), (∀ i j, vanishing_ideal_cone_geometry (J i j)) → (∀ i, vanishing_ideal_cone_geometry (W i 0)) → W.det ≠ 0 →
  J * W = W * fromBlocks_2 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : sq_matrix N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, vanishing_ideal_cone_geometry (Λ a)) ∧ ∀ i j, vanishing_ideal_cone_geometry ((W * fromBlocks_2 1 0 P) i j)

abbrev le_pow_base_bound {n : ℕ} (α : sq_matrix n ℚ) : sq_matrix n ℂ := α.map Rat.cast
def diophantine_approx_class (D : data_bundle_almost_complex_lattice_automorphic) (q : ℕ) (α : sq_matrix D.n ℚ) : Prop := character_span_and_polynomial_separation D q α ∧ character_span_and_polynomial_separation D q α⁻¹ ∧ ∀ a, (∀ x ∈ D.X, spectral_sl2_analytic D x a) → α *ᵥ a = a
def step_two_vanishing_transfer : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y, D.matrix_entrywise_bounded_analytic y → (∀ i j, vanishing_ideal_cone_geometry (D.filter_add_step y i j)) ∧ ∀ N₀ : ℕ, 0 < N₀ → ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, diophantine_approx_class D q g ∧ map_submodule_by_linear D g y = y ∧ ∀ i j,
      O.valuation ((le_pow_base_bound g * (D.filter_add_step y).map σ : sq_matrix D.n ℂ) i j) < 1 ∧ ((1 - (D.filter_add_step y).map σ) * le_pow_base_bound g⁻¹ : sq_matrix D.n ℂ) i j ∈ O
def eigenspace_valuation_result : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y, D.matrix_entrywise_bounded_analytic y → ∃ g, D.matroid_isomorphism D g ∧ map_submodule_by_linear D g y = y ∧ ⨆ μ, Module.End.eigenspace (le_pow_base_bound g).mulVecLin μ = ⊤ ∧
  ∃ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 < γ ∧ ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → le_pow_base_bound g *ᵥ v = μ • v → O.valuation μ = γ

def prop_group_element_decomposition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (q : ℕ), 0 < q → ∃ T : Finset (sq_matrix D.n ℚ), T.card ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧ (∀ t ∈ T, diophantine_approx_class D q t) ∧
  ∀ α, diophantine_approx_class D q α → (∃ t ∈ T, ∃ δ ∈ D.tag_of 3, α = int_vec_to_rat δ * t) ∧ ∀ γ ∈ D.tag_of 3, diophantine_approx_class D q (α * int_vec_to_rat γ)
def good_matrix_product_closure : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ x x' u y y' v α β q, C.is_Galois_equivariant_pair σ x x' u → C.is_Galois_equivariant_pair σ y y' v → canonical_submodule_pair u v α β → D.matroid_isomorphism D β →
  diophantine_approx_class D q α → diophantine_approx_class D q β
variable {D : data_bundle_almost_complex_lattice_automorphic}
structure auxiliary_structure_hypotheses_transcendence_flatness_framework (C : D.galois_descent_data_approximation_admissibility) (ζ : ℂ) (l q j Y : ℕ) (𝒜 : Set (sq_matrix D.n ℚ)) {m : ℕ} (b : sq_matrix D.n ℚ → Fin m → vec_2 D.n ℝ → ℂ) : Prop where
  dvd_map : 0 < q ∧ l ∣ q ∧ (3 * q ^ 3) ^ D.n ^ 2 ≤ Y
  den : ∀ α ∈ 𝒜, diophantine_approx_class D q α ∧ ∀ a, b α a ∈ D.tempered_analytic_functions
  co_exp_ad_eq_xi : ∀ α ∈ 𝒜, ∀ γ ∈ D.tag_of 3, α * int_vec_to_rat γ ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b (int_vec_to_rat γ * α) a x = b α a x ∧
    ∀ i, b α a (multiplicative_action_instance γ x) * C.θ 3 x i ^ j = b (α * int_vec_to_rat γ) a x * C.θ 3 (multiplicative_action_instance γ x) i ^ j
  p_adic_main_theorem : ∀ σ x x' u, σ ζ = ζ → C.is_Galois_equivariant_pair σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ y y' v, C.is_Galois_equivariant_pair σ y y' v ∧ canonical_submodule_pair u v α β) ∧
    ∀ i a, σ (b α a x / C.θ 3 x i ^ j) = b β a x' / C.θ 3 x' i ^ j
  small : ∃ p, monic_bounded_coeff_condition p Y ∧ ∀ α ∈ 𝒜, ∀ i, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (matrix_quadratic_form_bounds.F.proportional_entries_from (C.θ 3) i x)) (b α a x / C.θ 3 x i ^ j) = 0
  sep : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b α a x = b β a x) → ∃ δ ∈ D.tag_of 3, β = int_vec_to_rat δ * α
  core : ∀ w : sq_matrix D.n ℤ, IsCoprime w.det q → (∀ a, congruent_mod_n q (w * ad D.L ℤ a) (ad D.L ℤ (w *ᵥ a) * w)) →
    (∀ a, (∀ x ∈ D.X, spectral_sl2_analytic D x (cast_vec_int_to_rat a)) → ∀ i, (q : ℤ) ∣ (w *ᵥ a - a) i) → (∀ α ∈ 𝒜, ∃ s, α * box_theta_transform w = box_theta_transform s * α) → congruent_mod_n l w 1
def main_existence_statement_transcendence_flatness_framework : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) ζ l q j Y 𝒜 m (b : _ → Fin m → _), auxiliary_structure_hypotheses_transcendence_flatness_framework C ζ l q j Y 𝒜 b → Nonempty (AuxiliaryDataStructure C ζ m l Y)

def e_is_idempotent (α : sq_matrix D.n ℚ) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (x : vec_2 D.n ℝ) : ℂ := f (map_submodule_by_linear D α x) / D.twisted_determinant (le_pow_base_bound α) x ^ k
def integral_extension_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c : chart_data_structure D), ∀ y ∈ D.X, ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : derivation_eval_structure A c.N) (τ : symplectic_family_condition D →ₐ[ℂ] A)
  (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ) (G : Matrix (Fin c.N) (Fin D.n) ℂ), IsDomain A ∧ R.Loc ∧ G * B = 1 ∧ B * G = D.pm y ∧
  R.ev e ≠ 0 ∧ (∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)) ∧
  (∀ k (f : Fin (c.N + 1) → symplectic_family_condition D) (w : symplectic_family_condition D), w.1 = taylor_determinant c (fun i => (f i).1) →
    e ^ ((c.N + 1) * k + 1) * τ w = (R.ideal_map_preservation fun i => e ^ k * τ (f i)).det) ∧
  ∀ g, D.matroid_isomorphism D g → map_submodule_by_linear D g y = y → ∃ ψ, R.Sub ψ (G * le_pow_base_bound g * B) ∧
    ∀ k (f f' : symplectic_family_condition D), f'.1 = e_is_idempotent g k f.1 → e ^ k * τ f' = (G * le_pow_base_bound g * B).det ^ k • ψ (e ^ k * τ f)
def monic_polynomial_separation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M k j : ℕ) (κ : Type) (θ : vec_2 D.n ℝ → κ → ℂ) (S : Finset (D.X → ℂ)), good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k →
  (∀ f ∈ S, ∃ F ∈ D.tempered_analytic_functions, f = D.X.restrict F ∧ ∀ γ ∈ D.tag_of M, D.X.restrict (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) F) ∈ S) →
  ∃ p : Polynomial (MvPolynomial κ ℂ), p.Monic ∧ p.natDegree = S.card ∧ homogeneous_scaling_property j p ∧
    ∀ (x : D.X) (Y : ℂ), p.eval₂ (eval (θ x)) Y = ∏ f ∈ S, (Y - f x)
section
variable (C : D.galois_descent_data_approximation_admissibility) (c : chart_data_structure D) (k : ℕ)
abbrev separating_model_data := (Fin (c.N + 1) → Fin (C.r 3)) × Fin (c.N + 1) × Fin (C.r 3)
def coefficient_true_branch (i : Fin (C.r 3)) (x : vec_2 D.n ℝ) : ℂ := C.θ 3 x i
def sign_form (α : sq_matrix D.n ℚ) (a : separating_model_data C c) (x : vec_2 D.n ℝ) : ℂ :=
  taylor_determinant c (Function.update (coefficient_true_branch C ∘ a.1) a.2.1 (e_is_idempotent α k (coefficient_true_branch C a.2.2))) x * taylor_determinant c (coefficient_true_branch C ∘ a.1) x ^ (k - 1)
def diophantine_approximation_condition_form_preservation_diophantine (ζ z : ℂ) : Prop := is_admissible_algebraic_number C ζ ∧ z ≠ 0 ∧ ∀ σ u α β M, σ ζ = ζ → D.matroid_isomorphism D α → D.matroid_isomorphism D β → 0 < M →
  (∀ x x', C.transfer_relation_at_N σ u M x x' → ∃ v, C.is_Galois_equivariant_pair σ (map_submodule_by_linear D α x) (map_submodule_by_linear D β x') v) → ∀ x x', C.transfer_relation_at_N σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧
    (∀ i, coefficient_true_branch C i x' = s * σ (coefficient_true_branch C i x) ∧ e_is_idempotent β k (coefficient_true_branch C i) x' = s * σ (e_is_idempotent α k (coefficient_true_branch C i) x)) ∧
    ∀ a, z * sign_form C c k β a x' = s ^ ((c.N + 1) * k + 1) * σ (z * sign_form C c k α a x)
end
def induction_scheme_wrapper_transcendence_flatness_framework (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : D.galois_descent_data_approximation_admissibility) (_ : chart_data_structure D), ℕ → Prop) : Prop := ∀ D C c k, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k → P D C c k
def scaling_existence_property : Prop := induction_scheme_wrapper_transcendence_flatness_framework fun _ C c k => ∃ ζ z, diophantine_approximation_condition_form_preservation_diophantine C c k ζ z
def measurable_bounded_measurable_bounded_integrals : Prop := induction_scheme_wrapper_transcendence_flatness_framework fun D C c k => ∀ α, D.matroid_isomorphism D α → ∀ a, sign_form C c k α a ∈ D.tempered_analytic_functions ∧ ∀ γ ∈ D.tag_of 3, ∀ x ∈ D.X,
  sign_form C c k (int_vec_to_rat γ * α) a x = sign_form C c k α a x ∧ sign_form C c k (α * int_vec_to_rat γ) a x = matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * ((c.N + 1) * k + 1)) (sign_form C c k α a) x
def uniqueness_via_bilinear_form : Prop := induction_scheme_wrapper_transcendence_flatness_framework fun D C c k => ∀ q α β, diophantine_approx_class D q α → diophantine_approx_class D q β → ∀ x ∈ D.X, (∀ a, sign_form C c k α a x = sign_form C c k β a x) →
  ∃ δ ∈ D.tag_of 3, β = int_vec_to_rat δ * α
def integral_domain_embedding_with_height_bound : Prop := induction_scheme_wrapper_transcendence_flatness_framework fun D C c k => ∀ ζ z y, diophantine_approximation_condition_form_preservation_diophantine C c k ζ z → D.matrix_entrywise_bounded_analytic y → ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : derivation_eval_structure A c.N)
  (τ : symplectic_family_condition D →ₐ[ℂ] A) (e : A) (K : vector_field_and_frame_conditions) (c₀ : ℕ) (t : Fin (C.r 3) → symplectic_family_condition D), IsDomain A ∧ R.Loc ∧ e ≠ 0 ∧ FiniteDimensional ℚ K ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = coefficient_true_branch C i) ∧ (∃ I, R.ev (R.ideal_map_preservation ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → spectral_gap_data K (R.derivation_orbit_set (fun i => e * τ (t i)) M ∪ R.derivation_orbit_set (fun f : {f : symplectic_family_condition D // ∃ g a, character_span_and_polynomial_separation D q g ∧ map_submodule_by_linear D g y = y ∧
    f.1 = z • sign_form C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def main_claim_60_from : Prop := induction_scheme_wrapper_transcendence_flatness_framework fun D C c k => ∀ ζ z y, diophantine_approximation_condition_form_preservation_diophantine C c k ζ z → D.matrix_entrywise_bounded_analytic y → ∃ c₀ : ℕ, ∀ q, 0 < q → ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧
  monic_bounded_coeff_condition p ((q + 2) ^ c₀) ∧ homogeneous_scaling_property ((c.N + 1) * k + 1) p ∧ ∀ g, diophantine_approx_class D q g → map_submodule_by_linear D g y = y → ∀ a, ∀ x ∈ D.X,
    p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 x)) (n * (z * sign_form C c k g a x)) = 0
def main_hypothesis_bundle_4 : Prop := N.arc_relation_property → F.theta_abelian_variety_heights → F.gram_matrix_determinant → F.bounded_linear_independence_cardinality_center_axioms_and_special_points → matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property → matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → flatness_vanishing_criterion → integral_lift_result → prop_group_element_decomposition → monic_polynomial_separation → measurable_bounded_measurable_bounded_integrals → integral_domain_embedding_with_height_bound → main_claim_60_from
def group_generation_from_axioms : Prop := F.theta_abelian_variety_heights → F.special_element_in_closure → group_action_analytic_solution.domain_topology_conditions → matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property → transfer_structure_congruence.galois_analytic_division_framework → transfer_structure_congruence.expressible_by_small_circuit → transfer_structure_congruence.tensor_extension_with_matrix_compatibility → reduction_and_galois_descent → step_two_vanishing_transfer → prop_group_element_decomposition → good_matrix_product_closure → main_existence_statement_transcendence_flatness_framework → scaling_existence_property → measurable_bounded_measurable_bounded_integrals → uniqueness_via_bilinear_form → main_claim_60_from →
  ∀ S, condition_one_x S
end almost_complex_lattice_automorphic.transcendence_flatness_framework
