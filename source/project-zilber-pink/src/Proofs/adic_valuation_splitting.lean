import Proofs.exponential_decay_covering
import Proofs.transfer_structure_congruence
import Proofs.graded_ring_flow_structure
import Proofs.spectral_diophantine_framework

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix MvPolynomial

structure transcendental_witness (p : ℕ) where
  V : ValuationSubring ℂ
  lt : V.valuation p < 1
variable {p : ℕ} (v : transcendental_witness p) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility)
def transcendental_witness.near_frobenius_condition (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x ^ p) < 1
def transcendental_witness.valuation_ring_contraction (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x) < 1
abbrev map_int_to_rat {n : ℕ} (A : sq_matrix n ℤ) : sq_matrix n ℚ := A.map Int.cast
abbrev le_pow_base_bound {n : ℕ} (A : sq_matrix n ℚ) : sq_matrix n ℂ := A.map Rat.cast
def transpose_2 {D' : data_bundle_almost_complex_lattice_automorphic} (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : vec_2 D.n ℝ) : vec_2 D'.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def multiplier_structure (D D' : data_bundle_almost_complex_lattice_automorphic) (d : ℕ) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := 0 < d ∧ D.Hom D' α ∧ ∃ β, D'.Hom D β ∧
  β * α = 1 ∧ α * β = 1 ∧ ∀ i j, (d * α i j).den = 1 ∧ (d * β j i).den = 1
def Eqv {n : ℕ} (l M : ℕ) (α β : sq_matrix n ℚ) : Prop := ∃ (k : ℕ) (A : sq_matrix n ℤ), (l : ℚ) ^ k • (α - β) = (M : ℚ) • map_int_to_rat A
def bounded_prime_predicate (D : data_bundle_almost_complex_lattice_automorphic) (j : ℕ) (α β : sq_matrix D.n ℚ) : Prop := ∀ x : vec_2 D.n ℂ, (∀ i, x i ∈ v.V) → (∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) →
  ∀ i, ∃ w ∈ v.V, (le_pow_base_bound (α - β) *ᵥ x) i = p ^ j * w
def tower_10_pow_100 (D : data_bundle_almost_complex_lattice_automorphic) (M j : ℕ) : Set (gl_int D.n) := {γ | γ ∈ D.tag_of M ∧ bounded_prime_predicate v D j (map_int_to_rat γ.1) 1}
def matrix_inverse_data (i : Fin (C.r 3)) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ C.θ 3 y i ≠ 0 ∧ (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧
  ∃ T ∈ C.𝒯 3, ∀ j ∈ T, v.V.valuation (C.θ 3 y j / C.θ 3 y i) = 1
def has_good_index (y : vec_2 D.n ℝ) : Prop := ∃ i, matrix_inverse_data v C i y
def shift_le_out (M : ℕ) (i : Fin (C.r 3)) (f : vec_2 D.n ℝ → ℂ) : Prop := (∀ y, matrix_inverse_data v C i y → f y ∈ v.V) ∧
  ∀ y₀ ∈ D.X, C.θ 3 y₀ i ≠ 0 → ∃ (k : ℕ) (P Q : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous k ∧ Q.IsHomogeneous k ∧
    eval (C.θ M y₀) Q ≠ 0 ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → f y * eval (C.θ M y) Q = eval (C.θ M y) P
def multiplicative_submultiplicative (M j : ℕ) (y y' : vec_2 D.n ℝ) : Prop := ∃ i, matrix_inverse_data v C i y ∧ matrix_inverse_data v C i y' ∧ ∀ f, shift_le_out v C (M * p ^ j) i f →
  (∀ γ ∈ tower_10_pow_100 v D M j, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → f (multiplicative_action_instance γ x) = f x) → v.V.valuation (f y - f y') < 1
def submodule_extension_structure (h : MvPolynomial (Fin (C.r 3)) v.V) (y : vec_2 D.n ℝ) : Prop :=
  ∃ i, matrix_inverse_data v C i y ∧ v.V.valuation (aeval (fun j => C.θ 3 y j / C.θ 3 y i) h) = 1
def chain_and_tails_property (M j : ℕ) : Prop := ∀ y y', multiplicative_submultiplicative v C 3 0 y y' → (∃ γ ∈ D.tag_of 3, multiplicative_submultiplicative v C M j (multiplicative_action_instance γ y) y') ∧
  ∀ γ ∈ D.tag_of 3, multiplicative_submultiplicative v C M j (multiplicative_action_instance γ y) y → γ ∈ tower_10_pow_100 v D M j
def mellin_transform_zeta {D' : data_bundle_almost_complex_lattice_automorphic} (C' : D'.galois_descent_data_approximation_admissibility) (M j d : ℕ) : Prop :=
  ∀ α y y', multiplier_structure D D' d α → multiplicative_submultiplicative v C (M * d ^ 2) j y y' → multiplicative_submultiplicative v C' M j (transpose_2 α y) (transpose_2 α y')
def ramification_controlled_set (M j : ℕ) : Prop := ∀ (k : IntermediateField ℚ ℂ) σ y u, (∀ i i', C.θ 3 y i / C.θ 3 y i' ∈ k) →
  (∀ x ∈ v.V, IsAlgebraic k x → v.V.valuation (σ x - x) < 1) → has_good_index v C y → C.is_Galois_equivariant_pair σ y y u →
  congruent_mod_n M (u M) 1 ∧ bounded_prime_predicate v D j (map_int_to_rat (u (p ^ j))) 1
def admissible_moduli (n p : ℕ) : Set ℕ := {M | 0 < M ∧ ∀ l, l.Prime → l ∣ M → ¬ p ∣ l * Nat.card (GL (Fin n) (ZMod l))}
def is_valid_section (S : zeta_measure_structure) : Prop := ∀ D D' : data_bundle_almost_complex_lattice_automorphic, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ → ∀ v : transcendental_witness p,
  (∀ M ∈ admissible_moduli D.n p, chain_and_tails_property v (S.C D) (3 * M) 0 ∧ ∀ d ∈ admissible_moduli D.n p, mellin_transform_zeta v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, multiplier_structure D D' d α → has_good_index v (S.C D) y → has_good_index v (S.C D') (transpose_2 α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → has_good_index v (S.C D) y

def good_submodule_condition (c : vec_2 D.n ℝ) (𝔱 U : nat_le_mul_class D.n) : Prop := D.stewart_theorem_identity U c ∧ (∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) ∧
  Module.finrank ℚ U = 3 * Module.finrank ℚ ↥(U ⊓ 𝔱) ∧ ∀ x ∈ U, IsNilpotent (ad D.L ℚ x) → x = 0
def growth_param_conditions (D : data_bundle_almost_complex_lattice_automorphic) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) : Prop := D.good_sequence_properties 𝔱 c ∧ (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧
  D.pp c ≤ ⨆ U, ⨆ _ : good_submodule_condition c 𝔱 U, real_span_lie U
def prime_field_extension : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ 𝔱, growth_param_conditions D D.y₀ 𝔱
def real_ranking_asymptotic : Prop := ∀ (L : Type) [Field L] [NumberField L] (ι : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L),
  (∀ (τ : L →+* ℂ) a, τ (ι a : L) = starRingEnd ℂ (τ a)) → (∃ a, ι a ≠ a) → ∀ m : ℕ, 0 < m →
  ∃ (N₀ : ℕ) (f : Polynomial ℤ), 0 < N₀ ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (f.map (Int.castRingHom (ZMod p))).Splits →
    ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal → (p : NumberField.RingOfIntegers L) ∈ P →
      ∃ a, a * ι a = p ^ 2 ∧ (m : NumberField.RingOfIntegers L) ∣ a - p ∧
        Ideal.span {a} * P.map ι = Ideal.span {(p : NumberField.RingOfIntegers L)} * P
def toroidal_decomposition_data (𝔱 : nat_le_mul_class D.n) (m : ℕ) (h : vec_2 D.n ℂ) (δ : sq_matrix D.n ℚ) : Prop := (∃ j, multiplier_structure D D (p ^ j) δ) ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧
  Eqv p m δ 1 ∧ ∀ (x : vec_2 D.n ℂ) (k : ℤ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = (k : ℂ) • x → le_pow_base_bound δ *ᵥ x = l • x →
    v.V.valuation l = v.V.valuation p ^ k
def nonvanishing_existence (r m : ℕ) (c : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) : Prop := ∀ (k : ℕ) (h h' : MvPolynomial (Fin (C.r 3)) v.V),
  h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y ∈ D.shifted_set U c, submodule_extension_structure v C h y) → (∃ y ∈ D.shifted_set U c, submodule_extension_structure v C h' y) →
  ∃ j α, multiplier_structure D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
    (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ submodule_extension_structure v C (h * h') (transpose_2 α c)
def period_domain_seminorm_axiom_bundle (α : sq_matrix D.n ℚ) (y : vec_2 D.n ℝ) : Prop := ∀ σ y' u, v.near_frobenius_condition σ → C.is_Galois_equivariant_pair σ y y' u → ∀ M j : ℕ, M.Coprime p →
  ∃ γ ∈ D.tag_of 3, multiplicative_submultiplicative v C (3 * M) j (multiplicative_action_instance γ (transpose_2 α y)) y' ∧ Eqv p (3 * M) (map_int_to_rat γ.1 * α) (map_int_to_rat (u (3 * M))) ∧
    bounded_prime_predicate v D j (map_int_to_rat γ.1 * α) (map_int_to_rat (u (p ^ j)))
structure matrix_split_data (r m : ℕ) (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) (δ : sq_matrix D.n ℚ) : Prop where
  opaque_composition_claim : toroidal_decomposition_data v 𝔱 m (Complex.I • unit_conjugate c) δ
  zero_t : ∀ h ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 D.n ℝ))),
    (∀ (x : vec_2 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', toroidal_decomposition_data v 𝔱 m h δ'
  fix : ∀ σ, v.near_frobenius_condition σ ∨ v.valuation_ring_contraction σ → σ (C.ζ 3) = C.ζ 3 ∧ ∃ u, C.is_Galois_equivariant_pair σ c c u
  dense : nonvanishing_existence v C r m c ⊤ ∧ ∀ U, good_submodule_condition c 𝔱 U → nonvanishing_existence v C r m c U ∧ ∀ y ∈ D.shifted_set U c, has_good_index v C y
  sub_fin_succ : ∀ M j : ℕ, M.Coprime p → chain_and_tails_property v C (3 * M) j ∧ ramification_controlled_set v C M j ∧ ∀ d : ℕ, d.Coprime p → mellin_transform_zeta v C C (3 * M) j d
  gamma_component_divisibility : period_domain_seminorm_axiom_bundle v C δ c ∧ ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ submodule_extension_structure v C h c ∧
    ∀ y, submodule_extension_structure v C h y → ∃ γ ∈ D.tag_of 3, period_domain_seminorm_axiom_bundle v C (δ * map_int_to_rat γ.1) y
  span_extension_criterion_span_transcendence_basis_valuation : ∀ σ u (π : ℂ), v.valuation_ring_contraction σ → C.is_Galois_equivariant_pair σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
    ((le_pow_base_bound (map_int_to_rat (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.filter_add_step c)) i j) < 1

structure CoefficientData where
  N : ℕ
  L : structure_alt_jac N
  w : Fin N → Fin 3
  to_onnf_abbrev : ∀ a b c, L.c a c b ≠ 0 → (w c : ℕ) + 1 = w a + w b
  m : ℕ
  low : Fin m ≃ {a // w a = 0}
variable [Fact p.Prime] (s : CoefficientData)
def commutation_scaling_condition {R : Type} [CommRing R] (k : R) (G : sq_matrix s.N R) : Prop := ∀ x, k • (G * ad s.L R x) = ad s.L R (G *ᵥ x) * G
def Frame (y : vec_2 D.n ℝ) (E : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := E.rank = s.N ∧
  (∀ x, E * ad D.L ℂ x = ad s.L ℂ (E *ᵥ x) * E) ∧ (∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.embed_right_real y' *ᵥ x = 0) ∧
    (E * D.filter_add_step y).rank = s.m ∧ ∀ a, (s.w a ≠ 2 → E a ᵥ* D.filter_add_step y = 0) ∧ (s.w a = 0 → E a ᵥ* D.pm y = E a)
structure refined_local_solution_data (M : ℕ) where
  R : Type
  [ring : CommRing R]
  exists_compl_x : IsAdicComplete (Ideal.span {(p : R)}) R
  list_to_fin_function : IsRegular (p : R)
  t : Fin s.m → R
  etale_and_subring : ∃ f : MvPolynomial (Fin s.m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → vec_2 s.N R
  valuation_implies : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  global_lift_condition : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  is_pull_family : (R →+* v.V) → vec_2 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  ex : ∀ x x' y E, is_pull_family x y E → (∀ c, (∀ i, d i c = 0) → x' c = x c) → ∃ y' E', is_pull_family x' y' E'
  fr : ∀ x y E, is_pull_family x y E → has_good_index v C y ∧ Frame s y E ∧ ∀ y' E', is_pull_family x y' E' ↔
    ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  p_adic_norm_bound : ∀ x y E, is_pull_family x y E → ∀ y', multiplicative_submultiplicative v C M 0 y y' ↔
    ∃! x', (∃ E', is_pull_family x' y' E') ∧ ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
attribute [instance] refined_local_solution_data.ring
variable {v C s} {M M' : ℕ} (a : refined_local_solution_data v C s M) (b : refined_local_solution_data v C s M')
def Flat (η : b.R →+* a.R) (G : sq_matrix s.N a.R) : Prop := ∀ i,
  G.map (a.d i) + G * ad s.L a.R (a.A i) = ad s.L a.R (∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) * G
def shift_le_x (k : ℕ) (η : b.R →+* a.R) (G : sq_matrix s.N a.R) (α : sq_matrix D.n ℚ) (x : a.R →+* v.V) (y : vec_2 D.n ℝ) : Prop :=
  ∃ E E', a.is_pull_family x y E ∧ b.is_pull_family (x.comp η) (transpose_2 α y) E' ∧ (k : ℂ) • (E' * le_pow_base_bound α) = G.map (fun f => (x f : ℂ)) * E
def Lift (φ : a.R →+* a.R) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : a.R)}
def epsilon_lift (φ : a.R →+* a.R) (G : sq_matrix s.N a.R) : Prop := Flat a a φ G ∧ commutation_scaling_condition s (p : a.R) G ∧
  ∃ g : GL (Fin s.N) a.R, G = diagonal (fun c => (p : a.R) ^ (2 - s.w c : ℕ)) * g.1
def strict_weight_vanishing {R : Type} [CommRing R] (G : sq_matrix s.N R) : Prop := ∀ c c', s.w c < s.w c' → G c c' = 0
def Over (η : b.R →+* a.R) (c : GL (Fin s.N) a.R) (α : sq_matrix D.n ℚ) : Prop := Flat a b η c.1 ∧ strict_weight_vanishing c.1 ∧ commutation_scaling_condition s 1 c.1 ∧
  ∀ x y E, a.is_pull_family x y E → shift_le_x a b 1 η c.1 α x y
def cons_vector : List (Fin s.m) → sq_matrix s.N a.R
  | [] => 1
  | i :: l => (cons_vector l).map (a.d i) + cons_vector l * ad s.L a.R (a.A i)
def product_eval (I : Fin s.m → ℕ) : List (Fin s.m) := (List.finRange s.m).flatMap fun i => List.replicate (I i) i
def total_variable_type (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x y E, a.is_pull_family x y E → matrix_inverse_data v C i y ∧ ∀ j, (x (f j) : ℂ) = C.θ 3 y j / C.θ 3 y i
def analytic_at_zero_subalgebra (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop := ∃ R₀ : Subring a.R, (∀ j, f j ∈ R₀) ∧
  (∀ j, a.t j ∈ R₀ ∧ ∀ c, a.A j c ∈ R₀) ∧ (∀ h, ∃ h₀ ∈ R₀, (p : a.R) ∣ h - h₀) ∧ ∀ x y E w, a.is_pull_family x y E → D.is_good_embedding_p_adic_galois_framework w → w 0 = y →
    ∃ (ξ : ℂ → a.R → ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), (∀ h, ξ 0 h = x h) ∧ F 0 = E ∧ ∀ᶠ z in nhds (0 : ℂ),
      Frame s (w z) (F z) ∧ (∀ j, ξ z (f j) = C.θ 3 (w z) j / C.θ 3 (w z) i) ∧
      (∀ h ∈ R₀, (∀ j, a.d j h ∈ R₀) ∧ HasDerivAt (ξ · h) (∑ j, deriv (ξ · (a.t j)) z * ξ z (a.d j h)) z ∧
        ∀ h' ∈ R₀, ξ z (h + h') = ξ z h + ξ z h' ∧ ξ z (h * h') = ξ z h * ξ z h') ∧ ∀ c k, HasDerivAt (F · c k)
          ((ad s.L ℂ (∑ j, deriv (ξ · (a.t j)) z • fun c' => ξ z (a.A j c')) * F z) c k) z
variable (v C s)
structure big_structure (δ : sq_matrix D.n ℚ) (𝒜 : ∀ M, Set (refined_local_solution_data v C s M))
    (Φ : ∀ {M} (a : refined_local_solution_data v C s M), (a.R →+* a.R) → sq_matrix s.N a.R) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.is_pull_family x y E
  cover : ∀ M y, M.Coprime p → has_good_index v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.is_pull_family x y E
  image_set_under_morphism : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → multiplier_structure D D d α → y ∈ D.X → b.is_pull_family x' (transpose_2 α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.is_pull_family x y E) ∧ x.comp η = x' ∧ Over a b η c α
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → multiplier_structure D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.is_pull_family x y E) ∧ ∀ φ, Lift a φ → epsilon_lift a φ (Φ a φ)
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → strict_weight_vanishing (Φ a φ) → ∀ x y E, a.is_pull_family x y E →
    ∃ γ ∈ D.tag_of 3, period_domain_seminorm_axiom_bundle v C (δ * map_int_to_rat γ.1) y ∧ shift_le_x a a p φ (Φ a φ) (δ * map_int_to_rat γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.is_pull_family x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.is_pull_family x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ strict_weight_vanishing (Φ b φ')
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ a_unit_element u₀, v.near_frobenius_condition σ ∨ v.valuation_ring_contraction σ → (∀ x, (σ' x : ℂ) = σ x) → C.is_Galois_equivariant_pair σ y₀ a_unit_element u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.is_pull_family x y E → C.is_Galois_equivariant_pair σ y y' u → congruent_mod_n M (u M) (u₀ M) → ∃ E', b.is_pull_family ((σ'.comp x).comp ι.toRingHom) y' E'
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, total_variable_type a i f ∧ analytic_at_zero_subalgebra a i f ∧ ∀ g, shift_le_out v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.is_pull_family x y E → g y = (∑ l, c l * x (h l) : v.V)
  perturbed_matrix : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' index_map_2, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp index_map_2 η = ξ ∧ RingHom.comp index_map_2 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  valuation_span_proportionality_main : ∃ k : ℕ, ∀ M j α, multiplier_structure D D (p ^ j) α → ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f →
    ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B) (is_pull_family : (B →+* v.V) → vec_2 D.n ℝ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧
      (∀ x y E, a.is_pull_family x y E → ∃ x', RingHom.comp x' ι = x ∧ is_pull_family x' y) ∧
      (∀ x' y, is_pull_family x' y → ∀ l, (x' (g l) : ℂ) * (D.twisted_determinant (le_pow_base_bound α) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (transpose_2 α y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  max_distance : ∀ M, ∀ a ∈ 𝒜 M, ∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : sq_matrix s.N a.R,
    p ^ (c + (∑ i, I i) / e) • cons_vector a (product_eval I) = (∏ i, (I i).factorial) • Q
  epsilon_difference_divisibility : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : sq_matrix s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (cons_vector a (product_eval I)).map φ) * Φ a φ =
        p ^ k • Q
def m_property (S : zeta_measure_structure) : Prop := ∀ D c 𝔱, growth_param_conditions D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : CoefficientData) (r N₀ : ℕ) (f : Polynomial ℤ), r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : transcendental_witness p, (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, matrix_split_data v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, big_structure v (S.C D) s δ 𝒜 Φ))
def valuation_power_of_prime (S : zeta_measure_structure) : Prop := ∀ D D' α z c 𝔱, Top.morphism_data_spectral_diophantine_framework D D' α z → growth_param_conditions D' c 𝔱 → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ →
  ∀ v : transcendental_witness p, ∀ M ∈ admissible_moduli D'.n p, ramification_controlled_set v (S.C D) M 0
def hypotheses_conjunction_adic_valuation_splitting : Prop := approximate_eigenvector_condition ∧ bounded_lattice_approximation ∧ master_axioms ∧ lie_lattice_transfer_property_matrix_quadratic_form_bounds ∧ homomorphism_compatibility ∧ ring_homomorphism_properties ∧ sl2_decomposition_existence ∧ H.iterative_auxiliary_existence ∧ H.m_def_14 ∧
  transfer_structure_congruence.matrix_entries_are_polynomials_of_degree_le ∧ transfer_structure_congruence.expressible_by_small_circuit ∧ transfer_structure_congruence.tensor_compatibility_under_direct_sum ∧ transfer_structure_congruence.all_decomposable ∧ transfer_structure_congruence.step_2_commutator_property ∧ transfer_structure_congruence.orbit_characterization_via_exponential ∧ transfer_structure_congruence.compatibility_of_orbit_translations ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.coordinate_bound_implies_monic_polynomial
def main_implication_1_adic_valuation_splitting : Prop := hypotheses_conjunction_adic_valuation_splitting → ∀ S, is_valid_section S
def main_implication_analytic : Prop := hypotheses_conjunction_adic_valuation_splitting → ∀ S, is_valid_section S → real_ranking_asymptotic
def implies_to_2 : Prop := hypotheses_conjunction_adic_valuation_splitting → real_ranking_asymptotic → ∀ S, is_valid_section S → m_property S
def generic_point_implication : Prop := hypotheses_conjunction_adic_valuation_splitting → ∀ S, is_valid_section S → m_property S → valuation_power_of_prime S

end almost_complex_lattice_automorphic.matrix_degree_bounded
