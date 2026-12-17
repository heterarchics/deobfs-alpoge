import Proofs.bounded_freeness
import Proofs.roth_theorem_height
import Proofs.valuation_quotient_extension
set_option autoImplicit false

namespace transcendence_bounded_freeness
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal Matrix
noncomputable section
abbrev tangent_space_structure (M : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (M + 1)) R
def primrec_fst_of_tuple {M : ℕ} {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (F : Fin (M + 1) → tangent_space_structure M R) (x : Fin (M + 1) → L) :
    Fin (M + 1) → L := fun j => aeval x (F j)

section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
def transcendental_valuation_approximation_2 (O : ValuationSubring L) (u : Fin (n + 1) → L) : Prop := Over k O ∧ u 0 ≠ 0 ∧ O.valuation (u 0) < 1 ∧
  ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1
structure dual_transcendence_basis_transcendence_bounded_freeness (D : Fin n → Derivation k L L) (y : Fin n → L) : Prop where
  tb : IsTranscendenceBasis k y
  dual : ∀ a b, D a (y b) = if a = b then 1 else 0
variable {k}
def is_regular_at_valuation_homogeneous_polynomials_3 (D : Fin (n + 1) → Derivation k L L) (g : L) (A : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∀ O u, transcendental_valuation_approximation_2 k O u → O.valuation g ^ A < O.valuation (normalized_jacobian_ratio D u) ^ A * w O
end
def derivation_jacobi_bound_scheme (P : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ), (Fin (n + 1) → Derivation k L L) → (Fin (n + 1) → L) → Prop) :
    Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] n D y, dual_transcendence_basis_transcendence_bounded_freeness k D y → P k L n D y
def approximation_statement_transcendence_bounded_freeness : Prop := derivation_jacobi_bound_scheme fun k L _ _ _ n D y => ∀ (g : L) (A l : ℕ) (s : Fin l → L), 0 < A → is_regular_at_valuation_homogeneous_polynomials_3 D g A (value_group_of_family · s) →
  ∀ O : ValuationSubring L, Over k O → O ≠ ⊤ → ∃ z : Fin (n + 1) → L,
    (∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) ∧ O.valuation (g * ∏ j, z j) ^ A < value_group_of_family O s
def hypothesis_b_height_bound_dynamical_systems : Prop := derivation_jacobi_bound_scheme fun k L _ _ _ n D y => ∀ (E : IntermediateField k L) (A r l l' l'' : ℕ) (g : Fin r → L) (s : Fin l → L)
  (s' : Fin l' → L) (b : Fin l'' → L), (∀ i, y i ∈ E) → (∀ i, g i ∈ E) → (∀ i, s i ∈ E) → (∀ i, s' i ∈ E) → (∀ i, b i ∈ E) → 0 < A →
  s ≠ 0 → (∀ i, is_regular_at_valuation_homogeneous_polynomials_3 D (g i) A (value_group_of_family · s)) → (∀ O : ValuationSubring L, Over k O → (∀ i, b i ∈ O) → value_group_of_family O s = value_group_of_family O s' ^ A) →
  ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, Over k O → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧
      value_group_of_family O g ^ A ≤ O.valuation (normalized_jacobian_ratio D u) ^ A * (value_group_of_family O s * max 1 (value_group_of_family O b) ^ A)

structure smooth_nonvanishing_theta_structure (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  reg : ∀ a : Ω, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k Ω)
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (tangent_space_structure M Ω)
  hom : Hom I
  holds_commutation_under_algebra_map : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (tangent_space_structure M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → tangent_space_structure M Ω
  map_field_element : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  map_aeval_2 : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ witt_ideal Ω x → value_group_of_family O (primrec_fst_of_tuple F x) = value_group_of_family O x ^ δ
structure auxiliary_data_transcendence_bounded_freeness {M : ℕ} {Ω : Type} [Field Ω] (I : Ideal (tangent_space_structure M Ω)) where
  e : ℕ
  r : Fin 2 → ℕ
  P : ∀ a, Fin (r a) → tangent_space_structure M Ω
  hom : ∀ a j, (P a j).IsHomogeneous (e + 1 + a)
  ind : ∀ a, LinearIndependent Ω fun j => Ideal.Quotient.mk I (P a j)
  mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk I (P 1 j)) =
    Submodule.span Ω (Set.range fun p : Fin (M + 1) × Fin (r 0) => Ideal.Quotient.mk I (X p.1 * P 0 p.2))
  ne : 0 < r 0
def to_function {M m r : ℕ} {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (P : Fin r → tangent_space_structure M Ω) (x : Fin m → Fin (M + 1) → L)
    (J : Fin m → Fin r) : L := ∏ i, aeval (x i) (P (J i))
def period_lift_condition {M : ℕ} {Ω L ι : Type} [Field Ω] [Field L] [Algebra Ω L] (I : Ideal (tangent_space_structure M Ω)) (κ : ℕ) (x : ι → Fin (M + 1) → L) : Prop :=
  (∀ i, I ≤ witt_ideal Ω (x i) ∧ ∃ j, x i j = 1) ∧ ∀ s : Finset ι, sqrt_eight_lambda_eta Ω {a | ∃ i ∈ s, ∃ j, a = x i j} = (s.card * κ : ℕ)
def main_theorem_transcendence_bounded_freeness_2 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : smooth_nonvanishing_theta_structure ℚ Ω), ∃ (A : auxiliary_data_transcendence_bounded_freeness Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), dual_transcendence_basis_transcendence_bounded_freeness ℚ D y → period_lift_condition Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      is_regular_at_valuation_homogeneous_polynomials_3 D (η * (C.map (algebraMap Ω L) *ᵥ to_function (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (value_group_of_family O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, value_group_of_family O ((primrec_fst_of_tuple Φ.F)^[ν] (x i)) ^ w a

instance (σ : ultrafilter_limit_structure_reduction_valuation_roth) : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q σ.Q).injective
structure exterior_clifford_module_structure (σ : ultrafilter_limit_structure_reduction_valuation_roth) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q
  is_homogeneous_7 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → tangent_space_structure M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (tangent_space_structure M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ witt_ideal σ.Q x → primrec_fst_of_tuple F x = 0 → x = 0
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth}
def poly_roots_set (a : σ.Q) : Prop := ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep a i = q
def exterior_clifford_module_structure.P (D : exterior_clifford_module_structure σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ witt_ideal σ.Q x ∧ (∀ j, poly_roots_set (x j)) ∧
  ∀ᶠ i in σ.U, ∃ (m n : ℕ) (c : dual_algebraic_closure_Q), m < n ∧ (primrec_fst_of_tuple (D.f i))^[n] (fun j => σ.rep (x j) i) = c • (primrec_fst_of_tuple (D.f i))^[m] (fun j => σ.rep (x j) i)}
structure enriched_data (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends exterior_clifford_module_structure σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (tangent_space_structure M σ.Q ⧸ I) = (κ + 1 : ℕ)
  stab_u : ∀ x ∈ toexterior_clifford_module_structure.P, ∃ c : σ.Q, c • primrec_fst_of_tuple F x ∈ toexterior_clifford_module_structure.P
  dense : ∀ (G : tangent_space_structure M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toexterior_clifford_module_structure.P, eval x G ≠ 0
def enriched_data.integral_span_condition (D : enriched_data σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  witt_ideal σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ value_group_of_family O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
def is_eigenform_under_fixing_subgroup {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] (E : IntermediateField k Q) (I : Ideal (tangent_space_structure M Q)) (F : Fin (M + 1) → tangent_space_structure M Q) :
    Prop := (∀ j α, (F j).coeff α ∈ E) ∧ (I.comap (MvPolynomial.map (algebraMap E Q))).map (MvPolynomial.map (algebraMap E Q)) = I
structure full_data_transcendence_bounded_freeness (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends enriched_data σ where
  transfer_ideal_transfer : toenriched_data.integral_span_condition
  frame : 1 ∈ toexterior_clifford_module_structure.P ∧ ∀ j, Pi.single j 1 ∈ toexterior_clifford_module_structure.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toexterior_clifford_module_structure.P ∧ y i 0 = 1
  one : σ.norm_tuple y.uncurry = 1
  rel_iff_char_equiv : is_eigenform_under_fixing_subgroup (adjoin ℚ (Set.range y.uncurry)) I F
abbrev full_data_transcendence_bounded_freeness.E (D : full_data_transcendence_bounded_freeness σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev full_data_transcendence_bounded_freeness.J (D : full_data_transcendence_bounded_freeness σ) : Ideal (tangent_space_structure D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def torus_shift_covering : Prop := ¬ separating_polynomial_property_bounded_degree_variety_conjectures → ∃ σ, Nonempty (enriched_data σ)
def every_data_has_dense_range : Prop := ∀ σ, enriched_data σ → ∃ D : enriched_data σ, D.integral_span_condition
def reduction_condition_transcendence_bounded_freeness : Prop := ∀ σ (D : exterior_clifford_module_structure σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → poly_roots_set c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, is_eigenform_under_fixing_subgroup E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → tangent_space_structure D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def measurable_choice : Prop := ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (T : Type) (c : ℕ → σ.I → T → Prop), (∀ n, ∀ᶠ i in σ.U, ∃ t, ∀ m ≤ n, c m i t) →
  ∃ t : σ.I → T, ∀ n, ∀ᶠ i in σ.U, c n i (t i)
def coefficient_field_descent : Prop := ∀ (k Q : Type) [Field k] [Field Q] [IsAlgClosed Q] [Algebra k Q] (E : IntermediateField k Q) M δ (I : Ideal (tangent_space_structure M Q))
  (F : Fin (M + 1) → tangent_space_structure M Q) (Y : Set (Fin (M + 1) → Q)), I.IsPrime → Hom I → (∀ j, (F j).IsHomogeneous δ) →
  (∀ x : Fin (M + 1) → Q, I ≤ witt_ideal Q x → primrec_fst_of_tuple F x = 0 → x = 0) → (∀ (G : tangent_space_structure M Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0) →
  (∀ x ∈ Y, I ≤ witt_ideal Q x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * primrec_fst_of_tuple F x j ∈ E) →
  ∃ (c : Q) (F' : Fin (M + 1) → tangent_space_structure M Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧ is_eigenform_under_fixing_subgroup E I F'
def dense_implies_nonempty_extension : Prop := ∀ σ (D : enriched_data σ), D.integral_span_condition → ∃ σ', Nonempty (full_data_transcendence_bounded_freeness σ')
def bounded_value_group_property : Prop := ∀ σ (D : full_data_transcendence_bounded_freeness σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.norm_tuple x ≤ C
def lam_phi_x_submodule : Prop := ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (T : Set σ.Q), (∀ a ∈ T, poly_roots_set a ∧ σ.norm_tuple ![1, a] ≠ ⊤) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
  (e : L →+* σ.Q) n (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), dual_transcendence_basis_transcendence_bounded_freeness ℚ D y → (∀ i, e (y i) ∈ T) →
  (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0 ∧ ∀ i, e (u i) ∈ T) → σ.bounded_approximation_def (fun u : U => e (normalized_jacobian_ratio D u.1)) (fun u i => e (u.1 i)) 0
def matrix_bound_from_data : Prop := ∀ σ (D : full_data_transcendence_bounded_freeness σ), ∃ (A : auxiliary_data_transcendence_bounded_freeness D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → period_lift_condition D.J D.κ x → σ.norm_tuple (C *ᵥ to_function (A.P a) x) ≤ C₀
def chain_to_matrix_bound : Prop := reduction_condition_transcendence_bounded_freeness → bounded_value_group_property → lam_phi_x_submodule → hypothesis_b_height_bound_dynamical_systems → main_theorem_transcendence_bounded_freeness_2 → matrix_bound_from_data
def hypothesis_a : Prop := ∀ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) σ.Q) (w : Fin m → Fin 2 × Fin r → Fin r → σ.Q)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ≥0∞), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  (∀ i : Fin m → Fin 2 × Fin r, σ.norm_tuple (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, σ.norm_tuple ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * Θ
def compatible_complex_real_algebra_structure : Prop := ∀ σ (D : full_data_transcendence_bounded_freeness σ), ∃ (A : auxiliary_data_transcendence_bounded_freeness D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : tangent_space_structure D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, primrec_fst_of_tuple D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.norm_tuple (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def chain_to_annihilation : Prop := reduction_condition_transcendence_bounded_freeness → measurable_choice → hypothesis_a → matrix_bound_from_data → compatible_complex_real_algebra_structure
def emptiness_of_extension : Prop := reduction_condition_transcendence_bounded_freeness → coefficient_field_descent → bounded_value_group_property → compatible_complex_real_algebra_structure → ∀ σ, IsEmpty (full_data_transcendence_bounded_freeness σ)

theorem univ_case_consequence (red : torus_shift_covering) (hermitian_norm : every_data_has_dense_range) (main_result_5_2 : reduction_condition_transcendence_bounded_freeness) (sat : measurable_choice) (rel_iff_char_equiv : coefficient_field_descent) (main_result_6_2 : dense_implies_nonempty_extension) (hb : bounded_value_group_property) (integrated_slice_measure : lam_phi_x_submodule) (loc : hypothesis_b_height_bound_dynamical_systems) (matrix_determinant_bound_corollary : main_theorem_transcendence_bounded_freeness_2)
    (main_composite_result_height_bounds : chain_to_matrix_bound) (det : hypothesis_a) (cr : chain_to_annihilation) (en : emptiness_of_extension) : separating_polynomial_property_bounded_degree_variety_conjectures := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := hermitian_norm σ D
  obtain ⟨σ, ⟨G⟩⟩ := main_result_6_2 σ D c
  exact (en main_result_5_2 rel_iff_char_equiv hb (cr main_result_5_2 sat det (main_composite_result_height_bounds main_result_5_2 hb integrated_slice_measure loc matrix_determinant_bound_corollary)) σ).false G

end
end transcendence_bounded_freeness
