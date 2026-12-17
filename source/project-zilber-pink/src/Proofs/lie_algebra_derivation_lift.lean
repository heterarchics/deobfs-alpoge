import Proofs.arithmetic_galois_repr
import Proofs.tale_solvability_condition
import Proofs.analytic_convergence_rigidity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace
open Matrix MvPolynomial Filter Topology
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is algebraic_closure_Q_in_C)
open matrix_degree_bounded (CoefficientData Frame commutation_scaling_condition strict_weight_vanishing le_pow_base_bound)

section
variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {N N' n : ℕ}
def ad_equivariance (c : Fin N → sq_matrix N A) (x : vec_2 N A) : sq_matrix N A := ∑ i, x i • c i
def Lie (c : Fin N → sq_matrix N A) : Prop := (∀ i j k, c i k j = -c j k i) ∧ ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k
def block_extract_lower_right (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) : MvPolynomial (Fin N') B :=
  eval₂ (C.comp φ) (g.map C *ᵥ X) Q
variable (A N n) in
structure subspace_data_structure where
  t : Fin n → A
  d : Fin n → Derivation ℤ A A
  c : Fin N → sq_matrix N A
  h : vec_2 N A
  Γ : Fin n → sq_matrix N A
  l : Matrix (Fin n) (Fin N) A
  τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A
namespace subspace_data_structure
variable (P : subspace_data_structure A N n) (φ : A →+* B)
def ad (x : vec_2 N B) : sq_matrix N B := ad_equivariance (fun i => (P.c i).map φ) x
def cons_vector (w : List (Fin n)) (b : Fin n) : vec_2 N A := w.foldr (fun i r => P.d i ∘ r + r ᵥ* P.Γ i) (P.l b)
def derivation_image (d : Derivation ℤ B B) : sq_matrix N B := ∑ j, d (φ (P.t j)) • (P.Γ j).map φ
def has_relatively_compact_range (d : Derivation ℤ B B) : Prop := ∀ a, d (φ a) = ∑ j, d (φ (P.t j)) * φ (P.d j a)
structure base_change_data : Prop where
  dt : ∀ i j, P.d i (P.t j) = (if i = j then 1 else 0) ∧ ∀ a, P.d i (P.d j a) = P.d j (P.d i a)
  lie : Lie P.c
  to_onnf_abbrev : ad_equivariance P.c P.h ^ 3 = ad_equivariance P.c P.h ∧ P.l * ad_equivariance P.c P.h = -P.l
  shift_deriv : ∀ i j, P.Γ i * P.c j - P.c j * P.Γ i = (P.c j).map (P.d i) + ad_equivariance P.c ((P.Γ i)ᵀ j)
  valuation_implies : ∀ i j, (P.Γ j).map (P.d i) - (P.Γ i).map (P.d j) = P.Γ i * P.Γ j - P.Γ j * P.Γ i
  global_lift_condition : ∀ i b, P.cons_vector [i] b ⬝ᵥ P.h = if i = b then -1 else 0
  gen : Submodule.span A {r | ∃ w b, r = P.cons_vector w b} = ⊤
structure equivalence_conditions (P' : subspace_data_structure A' N n) (φ' : A' →+* B) (D : Fin n → Derivation ℤ B B) (c : sq_matrix N B) : Prop where
  ext : ∀ i, (∀ a, D i (φ a) = φ (P.d i a)) ∧ P'.has_relatively_compact_range φ' (D i)
  lie : IsUnit c ∧ ∀ x, c * P.ad φ x = P'.ad φ' (c *ᵥ x) * c
  to_module_map : P'.ad φ' (φ' ∘ P'.h) *ᵥ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h
  flat : ∀ i, c.map (D i) + c * (P.Γ i).map φ = P'.derivation_image φ' (D i) * c
  jac : P'.l.map φ' * c = (of fun b i => D i (φ' (P'.t b))) * P.l.map φ
def p_adic_field_data (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (P' : subspace_data_structure B N n) : Prop := P'.h = φ ∘ P.h ∧ P'.l = P.l.map φ ∧
  (∀ i, P'.c i = (P.c i).map φ) ∧ (∀ Q ∈ 𝒬, P'.τ Q = MvPolynomial.map φ (P.τ Q)) ∧
    ∀ i, P'.t i = φ (P.t i) ∧ P'.Γ i = (P.Γ i).map φ ∧ ∀ a, P'.d i (φ a) = φ (P.d i a)
end subspace_data_structure
def diag_weight_shift (s : CoefficientData) (B : Type) [CommRing B] : sq_matrix s.N B := diagonal fun a => ((s.w a : ℕ) : B) - 1
variable {s : CoefficientData} (P : subspace_data_structure A s.N n) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (φ : A →+* B) (g : sq_matrix s.N B)
def lie_subalgebra_carrier_condition : Prop := IsUnit g ∧ (∀ x, g * P.ad φ x = ad s.L B (g *ᵥ x) * g) ∧ g * P.ad φ (φ ∘ P.h) = diag_weight_shift s B * g
def matroid_isomorphism : Prop := lie_subalgebra_carrier_condition P φ g ∧ ∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom B) g Q = MvPolynomial.map φ (P.τ Q)
def differential_matrix_data (d : Derivation ℤ B B) (a : vec_2 s.N B) : Prop := P.has_relatively_compact_range φ d ∧ g.map d + g * P.derivation_image φ d = ad s.L B a * g
def lifting_property_frame_derivation_lift : Prop := ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
  (x : A →+* k), (∀ a, x a ^ p ^ e = x a) → ∃ (R : Type) (_ : CommRing R) (ι : A →+* R) (g : sq_matrix s.N R) (y : R →+* k),
    ι.Etale ∧ matroid_isomorphism P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
end
def submodule_extension_structure (s : CoefficientData) (B : Type) [CommRing B] : Prop := IsUnit (2 : B) ∧ IsUnit (transpose_relation s.L B).det
def property_holds_on_set (Q : ∀ (s : CoefficientData) {A B : Type} [CommRing A] [CommRing B], subspace_data_structure A s.N s.m → (A →+* B) → Prop) : Prop :=
  ∀ (s : CoefficientData) (A B : Type) [CommRing A] [CommRing B] (P : subspace_data_structure A s.N s.m) (φ : A →+* B), P.base_change_data → submodule_extension_structure s B → Q s P φ
def hensel_intertwiner : Prop := property_holds_on_set fun s {_ B} _ _ P φ => ∀ (I : Ideal B) (g : sq_matrix s.N B), I * I = ⊥ →
  lie_subalgebra_carrier_condition P ((Ideal.Quotient.mk I).comp φ) (g.map (Ideal.Quotient.mk I)) → ∃ g', lie_subalgebra_carrier_condition P φ g' ∧ ∀ i j, (g' - g) i j ∈ I
def jacobian_criterion_2 : Prop := property_holds_on_set fun s {_ B} _ _ P φ => ∀ g, lie_subalgebra_carrier_condition P φ g → (∀ d, P.has_relatively_compact_range φ d → ∃! a, differential_matrix_data P φ g d a) ∧
  (∀ d d' a a', differential_matrix_data P φ g d a → differential_matrix_data P φ g d' a' → (∀ b, d (d' b) = d' (d b)) → d ∘ a' - d' ∘ a = ad s.L B a *ᵥ a') ∧
  ∀ (d : Fin s.m → Derivation ℤ B B) (a : Fin s.m → vec_2 s.N B), (∀ i, differential_matrix_data P φ g (d i) (a i)) →
    IsUnit (of fun i j => d i (φ (P.t j))).det → IsUnit (of fun i j => a i (s.low j).1).det
def transfer_property_frame_derivation_lift : Prop := ∀ (s : CoefficientData) (A A' B R : Type) [CommRing A] [CommRing A'] [CommRing B] [CommRing R] (P : subspace_data_structure A s.N s.m)
  (P' : subspace_data_structure A' s.N s.m) φ φ' D (c : sq_matrix s.N B) (β : B →+* R) g g', submodule_extension_structure s R → P.equivalence_conditions φ P' φ' D c → lie_subalgebra_carrier_condition P (β.comp φ) g →
    lie_subalgebra_carrier_condition P' (β.comp φ') g' → strict_weight_vanishing (g' * c.map β * g⁻¹) ∧ commutation_scaling_condition s 1 (g' * c.map β * g⁻¹) ∧ ∀ d a a', differential_matrix_data P (β.comp φ) g d a →
      differential_matrix_data P' (β.comp φ') g' d a' → (∀ b, d (β b) = ∑ j, d (β (φ (P.t j))) * β (D j b)) →
        (g' * c.map β * g⁻¹).map d + g' * c.map β * g⁻¹ * ad s.L R a = ad s.L R a' * (g' * c.map β * g⁻¹)
def zilber_pink_proof : Prop := ∀ (N n : ℕ) (A A' B : Type) [CommRing A] [CommRing A'] [CommRing B] (P : subspace_data_structure A N n) (P' : subspace_data_structure A' N n) φ φ' D
  (c : sq_matrix N B) (J : sq_matrix n B), P.base_change_data → P'.base_change_data → P.equivalence_conditions φ P' φ' D c → (of fun b i => D i (φ' (P'.t b))) * J = 1 →
    (∀ c', P.equivalence_conditions φ P' φ' D c' → c' = c) ∧ ∀ S : Subring B, φ.range ≤ S → φ'.range ≤ S → (∀ i, ∀ a ∈ S, D i a ∈ S) →
      (∀ i j, J i j ∈ S) → ∀ i j, c i j ∈ S ∧ c⁻¹ i j ∈ S
def hypotheses_implies_contradiction : Prop := ∀ (N n : ℕ) (B : Type) [CommRing B] (P' : subspace_data_structure B N n) 𝒬, P'.base_change_data → ∃ S : Finset B, ∀ (A : Type) [CommRing A]
  (φ : A →+* B), Function.Injective φ → (∀ a ∈ S, a ∈ φ.range) → (∀ i a, P'.d i (φ a) ∈ φ.range) → ∃ P : subspace_data_structure A N n, P.base_change_data ∧ P.p_adic_field_data φ 𝒬 P'
def structure_involution_properties {N l : ℕ} (H : frobenius_lift_framework.graded_structure N l) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := (∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k],
    algebraic_group_decomposition.base_change_data c (⊤ : Subring k) → ∀ g : sq_matrix N k, (g ∈ algebraic_group_decomposition.G H ⊤ ⊤ ↔ Lie.is_good_transform H.L g ∧
      ∀ Q ∈ 𝒬, block_extract_lower_right (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) ∧ ∀ μ, g ∈ algebraic_group_decomposition.G H (algebraic_group_decomposition.weight_ker_subgroup ⊤ μ) ⊤ ↔
        g ∈ algebraic_group_decomposition.G H ⊤ ⊤ ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ) ∧
  (∃ S : Finset (sq_matrix N ℚ), ∀ g, Lie.is_good_transform H.L g → ∃ δ ∈ S, ∃ k ∈ algebraic_group_decomposition.G H ⊤ ⊤, g = k * le_pow_base_bound δ) ∧
  ∀ Z, ad H.L ℂ Z ^ 3 = 0 → Lie.nat_mul_exp_sub_one_le H.L Z ∈ algebraic_group_decomposition.G H ⊤ ⊤
def standard_implies_polys : Prop := ∀ N l (H : frobenius_lift_framework.graded_structure N l), algebraic_group_decomposition.Std H → ∃ 𝒬, structure_involution_properties H 𝒬
structure approx_condition_A (s : CoefficientData) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop where
  constant_direction_field : s.L = H.L ∧ algebraic_group_decomposition.Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ
  inv : structure_involution_properties H 𝒬
def main_conclusion_scheme (Q : ∀ (s : CoefficientData) {A : Type} [CommRing A], subspace_data_structure A s.N s.m → Finset (MvPolynomial (Fin s.N) ℤ) → Prop) : Prop :=
  ∀ (s : CoefficientData) l (H : frobenius_lift_framework.graded_structure s.N l) μ 𝒬 (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (P : subspace_data_structure A s.N s.m), approx_condition_A s H μ 𝒬 → P.base_change_data → (∀ ε : A →+* ℂ, ∃ g, matroid_isomorphism P 𝒬 ε g) → Q s P 𝒬
def fiberwise_approximation_with_scaling : Prop := ∀ (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R], Algebra.Smooth A R → IsReduced R
def existence_x : Prop := main_conclusion_scheme fun s {A} _ P 𝒬 => ∃ (N₀ : ℕ) (R : Type) (_ : CommRing R) (ι : A →+* R) (g₀ : sq_matrix s.N R), 0 < N₀ ∧ ι.Smooth ∧
  matroid_isomorphism P 𝒬 ι g₀ ∧ ∀ (k : Type) [Field k] (x : A →+* k), (N₀ : k) ≠ 0 → (IsAlgClosed k → ∃ g, matroid_isomorphism P 𝒬 x g) ∧
    ∀ g, matroid_isomorphism P 𝒬 x g → ∃! y : R →+* k, y.comp ι = x ∧ g₀.map y = g
def smooth_lift_idempotent : Prop := ∀ (A R k : Type) [CommRing A] [CommRing R] [Field k] (ι : A →+* R) (y : R →+* k) (p e : ℕ) [CharP k p], p.Prime →
  0 < e → ι.Smooth → (∀ r, y r ^ p ^ e = y r) → ∃ (R' : Type) (_ : CommRing R') (ψ : R →+* R') (y' : R' →+* k),
    (ψ.comp ι).Etale ∧ y'.comp ψ = y ∧ ∀ r, y' r ^ p ^ e = y' r
def smooth_implies_smooth_alt : Prop := main_conclusion_scheme fun _ {_} _ P 𝒬 => lifting_property_frame_derivation_lift P 𝒬
def smooth_main_implication : Prop := algebraic_group_decomposition.frobenius_twist_conjugation → existence_x → smooth_lift_idempotent → smooth_implies_smooth_alt
def lie_algebra_diagonalization : Prop := ∀ N (c : Fin N → sq_matrix N ℂ) h, Lie c → (of fun i j => (c i * c j).trace).det ≠ 0 → ad_equivariance c h ^ 3 = ad_equivariance c h →
  (∀ z, ad_equivariance c z * ad_equivariance c h = 0 → z = 0) → ∃ (l : ℕ) (H : frobenius_lift_framework.graded_structure N l) (μ : Fin l → ℤ) (g : sq_matrix N ℂ), algebraic_group_decomposition.Std H ∧ IsUnit g ∧
    (∀ x, g * ad_equivariance c x = ad H.L ℂ (g *ᵥ x) * g) ∧ g * ad_equivariance c h = (diagonal fun i => ((-(H.wt i ⬝ᵥ μ) : ℤ) : ℂ)) * g
def ranking_property : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E] [StarModule ℂ E] (n : ℕ)
  (ρ Q : E → Fin n → ℂ) v, AnalyticAt ℂ ρ v → Differentiable ℂ Q → (∀ᶠ u in 𝓝 v, ρ u ⬝ᵥ Q (star u) = 0) → ∀ u, ρ v ⬝ᵥ Q u = 0

section
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex)
def Val (A : Subgroup T.G) (x : T.X) (a : T.F) (c : ℂ) : Prop := ∃ j, ∃ f ∈ T.span_implies A, ∃ g ∈ T.span_implies A, T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j g ∧
  T.ev x g ≠ 0 ∧ T.φ a * T.ι g = T.ι f ∧ c * T.ev x g = T.ev x f
def rho_structure (g : T.G) (π : T.F →+* T.F) : Prop := ∀ a, T.φ (π a) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ a)
def polynomial_data_structure (x : T.X) : Prop := ∀ a c, Val ⊥ x a c → IsAlgebraic ℚ c
structure local_chart_structure_nonvanishing_interpolation (n : ℕ) where
  I : Fin (T.n + 1) → m.κ
  hn : n = T.n
  t : Fin n → T.F
  d : Fin n → Derivation ℤ T.F T.F
  ht : ∀ b, T.φ (t b) = T.ι (m.z (I (b.cast hn).succ)) / T.ι (m.z (I 0)) ∧ ∀ i, d i (t b) = if i = b then 1 else 0
structure extended_chart_data (n : ℕ) extends local_chart_structure_nonvanishing_interpolation m n where
  e : ℕ
  u : T.R
  cs : Finset algebraic_closure_Q_in_C
  A : Subring T.F
  hu : T.cyclic_vector_property_cartan_subalgebra_spectral e u ∧ ∃ c ∈ m.χ, ∃ u', u = m.z (I 0) * m.J I * m.monomial_two_var c * u' ∧
    {u', m.J I} ⊆ (Subring.closure (algebraMap algebraic_closure_Q_in_C T.R '' cs ∪ Set.range m.z) : Set T.R)
  hA : A.map T.φ = .closure (insert (T.ι (m.z (I 0)) ^ e / T.ι u)
    ((fun q => T.ι (algebraMap algebraic_closure_Q_in_C T.R q)) '' cs ∪ Set.range fun i => T.ι (m.z i) / T.ι (m.z (I 0))))
  st : ∀ i, ∀ a ∈ A, d i a ∈ A
variable {m} {n : ℕ}
def local_chart_structure_nonvanishing_interpolation.monotone_predicate_le (c : local_chart_structure_nonvanishing_interpolation m n) (x : T.X) : Prop := T.ev x (m.z (c.I 0) * m.J c.I) ≠ 0
def local_chart_structure_nonvanishing_interpolation.compatibility_condition_extension_data_boundedness (c : local_chart_structure_nonvanishing_interpolation m n) {A : Subring T.F} {N : ℕ} (P : subspace_data_structure A N n) : Prop := ∀ b, P.t b = c.t b ∧ ∀ a, P.d b a = c.d b a
def extended_chart_data.shift_le_x (a : extended_chart_data m n) (x : T.X) (ε : a.A →+* ℂ) : Prop := T.ev x a.u ≠ 0 ∧ ∀ f : a.A, Val m.Γ x f (ε f)
end
def main_axiom_system : Prop := ∀ T : structure_equiv_lift, (∀ A x, ∃ (L : Subring T.F) (ε : L →+* ℂ), (∀ a c, Val A x a c ↔ ∃ h : a ∈ L, ε ⟨a, h⟩ = c) ∧
    ∀ a : L, ε a ≠ 0 → a.1⁻¹ ∈ L) ∧ (∀ g : T.G, ∃ π, rho_structure g π ∧ ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) ∧ ∀ (m : T.main_structure_graded_algebra_evaluation_complex) n,
  (n = T.n → ∀ x, ∃ c : local_chart_structure_nonvanishing_interpolation m n, c.monotone_predicate_le x) ∧ ∀ c : local_chart_structure_nonvanishing_interpolation m n, (∀ (d : Derivation ℤ T.F T.F) a, d a = ∑ j, d (c.t j) * c.d j a) ∧
    ∀ x, c.monotone_predicate_le x → ∀ i a z, Val m.Γ x a z → ∃ z', Val m.Γ x (c.d i a) z'
def evaluation_nonvanishing_frame_property_frame_derivation_lift_3 : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) n (c : local_chart_structure_nonvanishing_interpolation m n) x (S : Finset T.F), c.monotone_predicate_le x → (∀ a ∈ S, ∃ z, Val m.Γ x a z) →
  ∃ a : extended_chart_data m n, a.tolocal_chart_structure_nonvanishing_interpolation = c ∧ T.ev x a.u ≠ 0 ∧ ∀ f ∈ S, f ∈ a.A
def hodge_locus_property : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) n, (∀ a : extended_chart_data m n, Algebra.FiniteType ℤ a.A ∧ (∀ x, T.ev x a.u ≠ 0 → ∃ ε, a.shift_le_x x ε) ∧
    (a.u ≠ 0 → ∀ ε : a.A →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (x : T.X), a.shift_le_x x (σ.toRingHom.comp ε))) ∧
  ∀ u : T.X → T.R, (∀ x, u x ∈ T.span_implies m.Γ ∧ T.ev x (u x) ≠ 0) → ∃ (r : ℕ) (x : Fin r → T.X), ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.span_implies m.Γ) ∧ m.monomial_two_var c ^ k = ∑ j, b j * u (x j)

section
variable {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex) {s : CoefficientData} {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l)
  (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ)
structure main_hypothesis_bundle_derivation_property_equivalence extends extended_chart_data m s.m where
  P : subspace_data_structure A s.N s.m
  ok : P.base_change_data ∧ tolocal_chart_structure_nonvanishing_interpolation.compatibility_condition_extension_data_boundedness P ∧ lifting_property_frame_derivation_lift P 𝒬
  E : vec_2 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  fr : ∀ x ε, toextended_chart_data.shift_le_x x ε → (∃ g, matroid_isomorphism P 𝒬 ε g) ∧ (∀ g, lie_subalgebra_carrier_condition P ε g → Frame s (o.pr x) (g * E (o.pr x)) ∧
      (matroid_isomorphism P 𝒬 ε g → ∃ k ∈ algebraic_group_decomposition.G H ⊤ (⊤ : Subring ℂ), g * E (o.pr x) = k * E₀)) ∧
    (∀ γ ∈ m.Γ, E (o.pr (γ • x)) * le_pow_base_bound (o.mat γ) = E (o.pr x)) ∧
    (polynomial_data_structure x → ∀ a, transfer_structure_congruence.spectral_sl2_analytic D (o.pr x) a → ∀ i, IsAlgebraic ℚ ((E (o.pr x) *ᵥ unit_conjugate (int_to_rat_coe a)) i))
  perturbed_matrix : ∀ x w, T.ev x u ≠ 0 → D.is_good_embedding_p_adic_galois_framework w → w 0 = o.pr x → ∃ ε : ℂ → A →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), toextended_chart_data.shift_le_x (o.sec (w z)) (ε z) ∧
    (∀ a, HasDerivAt (ε · a) (∑ j, deriv (ε · (P.t j)) z * ε z (P.d j a)) z) ∧ ∀ i k, HasDerivAt (fun z => E (w z) i k)
      (((∑ j, deriv (ε · (P.t j)) z • (P.Γ j).map (ε z)) * E (w z)) i k) z
variable {o m H 𝒬 E₀}
def multiplier_structure (a b : main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀) : Prop := ∀ g π, rho_structure g π → ∃ c, a.P.equivalence_conditions a.A.subtype b.P (π.comp b.A.subtype) a.d c ∧
  ∀ x, T.ev x a.u ≠ 0 → T.ev (g • x) b.u ≠ 0 → ∃ c₀ : sq_matrix s.N ℂ, (∀ i j, Val ⊥ x (c i j) (c₀ i j)) ∧
    b.E (o.pr (g • x)) * le_pow_base_bound (o.mat g) = c₀ * a.E (o.pr x)
end
def induction_on_is_predicate (Q : ∀ {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic}, arithmetic_data_structure_arithmetic_galois_representation_data T D → T.main_structure_graded_algebra_evaluation_complex → Prop) : Prop :=
  ∀ (T : structure_equiv_lift) (D : data_bundle_almost_complex_lattice_automorphic) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (C : D.galois_descent_data_approximation_admissibility) m, Is o 1 C 3 m → Q o m
def lift_to_module_element : Prop := induction_on_is_predicate fun {T D} o m => ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l), ∃ μ 𝒬 E₀, ∃ (r : ℕ) (a : Fin r → main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀),
  approx_condition_A s H μ 𝒬 ∧ (∀ x, D.matrix_entrywise_bounded_analytic (o.pr x) → polynomial_data_structure x) ∧ (∀ i j, multiplier_structure (a i) (a j)) ∧ ∀ c ∈ m.χ,
    ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.span_implies m.Γ) ∧ m.monomial_two_var c ^ k = ∑ j, b j * (a j).u

end almost_complex_lattice_automorphic.evaluation_subspace
