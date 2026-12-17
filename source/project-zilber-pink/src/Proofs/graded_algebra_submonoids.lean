import Proofs.frobenius_lift_framework
import Proofs.cayley_transform_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix IsLocalRing
open frobenius_lift_framework (graded_structure is_clearable_by_scaling Eqv map_to_real_x)
open Lie (is_good_transform commutator_x)
variable {n l : ℕ} (H : graded_structure n l) {R : Type} [CommRing R]

structure Std : Prop where
  transpose_relation : (transpose_relation H.L ℚ).det ≠ 0
  uniform_ball : ∀ i, H.wt i ≠ 0 → ad H.L ℤ (Pi.single i 1) ^ 3 = 0
  base : (∀ k, ∃ i, H.wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ H.wt i ∨ H.wt i ≤ 0
  rank : (Finset.univ.filter fun i => H.wt i = 0).card = l
def x (i : Fin n) (a : R) : sq_matrix n R :=
  1 + a • ad H.L R (Pi.single i 1) + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2
abbrev lie_algebra_basis_structure (l : ℕ) := AddSubgroup (Fin l → ℤ)
variable (Λ : lie_algebra_basis_structure l) (A : Subring R)
def T : Submonoid (sq_matrix n R) := .closure {g | ∃ (ν : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧ g = H.nat_poly_bound_growth_bound_predicates ν u}
def U (Ψ : Set (Fin l → ℤ)) : Submonoid (sq_matrix n R) := .closure {g | ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, g = x H i a}
def G : Submonoid (sq_matrix n R) := T H A ⊔ U H A Λ
def p_adic_field_data (ν : Fin l → ℤ) : Submonoid (sq_matrix n R) := U H A {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}
def N : Set (sq_matrix n R) := {g | g ∈ G H Λ A ∧ ∀ j, H.wt j ≠ 0 → ∃ i, ∀ i', i' ≠ i → g i' j = 0}
def weight_ker_subgroup (ν : Fin l → ℤ) : lie_algebra_basis_structure l := Λ ⊓ (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν).ker
def lead (ν : Fin l → ℤ) (g : sq_matrix n R) : R := (g.submatrix (fun i : {i // 0 ≤ H.wt i ⬝ᵥ ν} => i.1) fun i => i.1).det
def cartan_involution_structure (v : vec_2 n R) : Prop := ∀ i, H.wt i ≠ 0 → v i = 0
def base_change_data (c : ℕ) (A : Subring R) : Prop := ∃ b ∈ A, b * c.factorial = 1
def discrete_valuation_ring_with_uniformizer {F : Type} [Field F] (O : ValuationSubring F) (ϖ : Fˣ) : Prop :=
  IsNoetherianRing O ∧ ∃ h : ϖ.1 ∈ O, maximalIdeal O = Ideal.span {⟨ϖ.1, h⟩}
def comparison_condition (I : Ideal R) (g h : sq_matrix n R) : Prop := ∀ i j, (g - h) i j ∈ I
def holds_free_lattice_evaluation (P : ∀ {n l : ℕ}, graded_structure n l → ℕ → lie_algebra_basis_structure l → Prop) : Prop := ∀ n l (H : graded_structure n l), Std H → ∃ c, 0 < c ∧ ∀ Λ, P H c Λ

def lie_algebra_standardizable : Prop := ∀ n (L : structure_alt_jac n), Lie.matrix_split_data L → (transpose_relation L ℚ).det ≠ 0 →
  (∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) → ∃ (l : ℕ) (H : graded_structure n l), H.L = L ∧ Std H
def definable_lattice_transfer : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), base_change_data c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, is_good_transform H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.nat_poly_bound_growth_bound_predicates ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.nat_poly_bound_growth_bound_predicates ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.nat_poly_bound_growth_bound_predicates ν u * x H i (a * u⁻¹.1))
def jet_uniqueness_up_to_twist : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), base_change_data c A → ∀ ν (s : List _), s.Nodup →
  (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) → ∀ g ∈ p_adic_field_data H Λ A ν, ∃! a : _ → R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧
    g = (s.map fun i => x H i (a i)).prod
def prime_field_extension : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (R : Type) [CommRing R], base_change_data c (⊤ : Subring R) → ∀ ν (g : sq_matrix _ R), is_good_transform H.L g →
  (IsUnit (lead H ν g) ↔ ∃ u ∈ p_adic_field_data H ⊤ (⊤ : Subring R) (-ν), ∃ u' ∈ p_adic_field_data H ⊤ (⊤ : Subring R) ν, ∃ m, is_good_transform H.L m ∧ g = u * m * u' ∧
    ∀ i j, (H.wt i ⬝ᵥ ν).sign ≠ (H.wt j ⬝ᵥ ν).sign → m i j = 0) ∧
  (IsLocalRing R → g ∈ G H Λ (⊤ : Subring R) → IsUnit (lead H ν g) →
    ∃ u ∈ p_adic_field_data H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ p_adic_field_data H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (weight_ker_subgroup Λ ν) (⊤ : Subring R), g = u * m * u')
def Weyl_group_bounded_transversal : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (k : Type) [Field k], base_change_data c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ u ∈ p_adic_field_data H Λ (⊤ : Subring k) 1, ∃ w ∈ N H Λ (⊤ : Subring k), ∃ u' ∈ p_adic_field_data H Λ (⊤ : Subring k) 1, g = u * w * u') ∧
  (∀ w ∈ N H Λ (⊤ : Subring k), ∀ w' ∈ N H Λ (⊤ : Subring k), ∀ u ∈ p_adic_field_data H Λ (⊤ : Subring k) 1, ∀ u' ∈ p_adic_field_data H Λ (⊤ : Subring k) 1, u * w = w' * u' → w = w') ∧
  ∃ 𝒩 : Finset (sq_matrix _ k), 𝒩.card ≤ c ∧ ↑𝒩 ⊆ N H Λ (⊤ : Subring k) ∧ ∀ w ∈ N H Λ (⊤ : Subring k), ∃ w₀ ∈ 𝒩, ∃ t ∈ T H (⊤ : Subring k), w = w₀ * t
def structural_axioms : Prop := holds_free_lattice_evaluation fun H c _ => ∃ 𝒟 : Finset (sq_matrix _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], base_change_data c (⊤ : Subring R) → ∀ g : sq_matrix _ R,
    is_good_transform H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def valuation_ring_Iwasawa_decomposition : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), base_change_data c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ p_adic_field_data H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def all_subsets_satisfy_property : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, discrete_valuation_ring_with_uniformizer O ϖ → base_change_data c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.nat_poly_bound_growth_bound_predicates ν ϖ * k'
def bounded_root_element_factorization : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O → base_change_data c O.toSubring →
  ∀ ν, ∀ k ∈ G H Λ O.toSubring, H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * k * H.nat_poly_bound_growth_bound_predicates ν ϖ ∈ G H Λ O.toSubring → ∃ s : List (_ × F), s.length ≤ c ∧
    (∀ p ∈ s, H.wt p.1 ≠ 0 ∧ H.wt p.1 ∈ Λ ∧ p.2 ∈ O ∧ (ϖ ^ (-(H.wt p.1 ⬝ᵥ ν)) : Fˣ) * p.2 ∈ O) ∧
      ∃ t ∈ T H O.toSubring, k = (s.map fun p => x H p.1 p.2).prod * t
def linear_recurrence_and_polynomial_bounds : Prop := holds_free_lattice_evaluation fun H c _ => ∀ (R : Type) [CommRing R] (A : Subring R), base_change_data c A →
  (∀ g ∈ H.K A, ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ∧ ∀ t ∈ T H A, t ^ c ∈ U H A Set.univ
def property_with_bound : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), discrete_valuation_ring_with_uniformizer O ϖ → base_change_data c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (sq_matrix _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.nat_poly_bound_growth_bound_predicates ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ m ≤ c * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
def conjugation_integrality : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), base_change_data c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O

def ring_closure_property : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  base_change_data c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), comparison_condition I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), comparison_condition I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : vec_2 _ O, cartan_involution_structure H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), comparison_condition I k 1 ∧ cartan_involution_structure H (k *ᵥ y)
def separable_element : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], base_change_data c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ p_adic_field_data H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : vec_2 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), cartan_involution_structure H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def is_bounded_matrix : Prop := ∀ n (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K], (transpose_relation L ℚ).det ≠ 0 → ∀ g : sq_matrix n K, is_good_transform L g →
  ∃ (s : sq_matrix n K) (e h f : vec_2 n K), is_good_transform L s ∧ Module.End.IsSemisimple (toLin' s) ∧ s ∈ Algebra.adjoin K {g} ∧
    IsNilpotent (ad L K e) ∧ g = s * IsNilpotent.exp (ad L K e) ∧ s *ᵥ e = e ∧ s *ᵥ f = f ∧ commutator_x L K e f = h ∧
    commutator_x L K h e = (2 : K) • e ∧ commutator_x L K h f = -((2 : K) • f)
def diagonalization_by_weight_action_algebraic_group_decomposition_3 : Prop := holds_free_lattice_evaluation fun H _ _ => ∀ (K : Type) [Field K] [CharZero K] (h : vec_2 _ K),
  ⨆ j : ℤ, Module.End.eigenspace (toLin' (ad H.L K h)) j = ⊤ →
    ∃ k ∈ H.K (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K)
def frobenius_twist_conjugation : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : sq_matrix _ O), 2 ≤ q →
  base_change_data c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → is_good_transform H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def primitive_root_conjugation : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), base_change_data c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.nat_poly_bound_growth_bound_predicates ν ζ * k.map τ
def subgroup_generation_by_frobenius : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [ExpChar k p], c < p →
  ∀ S ≤ G H Λ (⊥ : Subring k), (∀ w ∈ N H Λ (⊥ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), (∃ t ∈ T H (⊤ : Subring k), h.map (frobenius k p) = h * w * t) ∧
    ∀ g ∈ G H Λ (⊥ : Subring k), (∃ t ∈ T H (⊤ : Subring k), g * h = h * t) → g ∈ S) → S = G H Λ (⊥ : Subring k)
def realization_and_frame_condition : Prop := holds_free_lattice_evaluation fun H c Λ => ∀ (p : ℕ) [Fact p.Prime], c < p → ∀ S ≤ G H Λ (⊤ : Subring ℤ_[p]), T H (⊤ : Subring ℤ_[p]) ≤ S →
  (∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∃ s ∈ S, comparison_condition (Ideal.span {(p : ℤ_[p])}) g s) →
    ∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∀ j : ℕ, ∃ s ∈ S, comparison_condition (Ideal.span {(p : ℤ_[p]) ^ j}) g s
def product_in_number_field : Prop := holds_free_lattice_evaluation fun H c _ => ∃ 𝒬 : Finset (MvPolynomial _ ℤ), ∀ (k : Type) [Field k], base_change_data c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : vec_2 _ k,
    cartan_involution_structure H y → cartan_involution_structure H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y
def finite_subgroup_bounded_index : Prop := ∀ n, ∃ c : ℕ, ∀ S : Subgroup (GL (Fin n) ℂ), Finite S → ∃ B : Subgroup S, B.Normal ∧ B.index ≤ c ∧
  ∀ a ∈ B, ∀ b ∈ B, a * b = b * a

def circuit_element (D : data_bundle_almost_complex_lattice_automorphic) {r : ℕ} [Fact r.Prime] (P : Matrix (Fin D.n) (Fin n) ℚ_[r]) : Prop := P.rank = n ∧
  (∀ y, P * ad H.L ℚ_[r] y = ad D.L ℚ_[r] (P *ᵥ y) * P) ∧ ∀ a y, ∃ y', ad D.L ℚ_[r] a *ᵥ P *ᵥ y = P *ᵥ y'
def submodule_extension_structure (D : data_bundle_almost_complex_lattice_automorphic) (r M : ℕ) : Set (sq_matrix D.n ℚ) := {α | D.Hom D α ∧ (∃ j, is_clearable_by_scaling (r ^ j) α) ∧ Eqv r M α 1}
def weight_module_invariance : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) (K : Type) [Field K] [CharZero K], 0 < M →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe a = 0) → a = 0) → ∀ W : Submodule K (vec_2 D.n K),
    (∀ γ ∈ D.tag_of M, ∀ a ∈ W, γ.1.map (Int.cast : ℤ → K) *ᵥ a ∈ W) → ∀ b, ∀ a ∈ W, ad D.L K b *ᵥ a ∈ W
def hat_predicate : Prop := holds_free_lattice_evaluation fun H c _ => ∀ (D : data_bundle_almost_complex_lattice_automorphic) (r : ℕ) [Fact r.Prime] P, c < r → circuit_element H D (r := r) P →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe a = 0) → a = 0) → ∀ M, 0 < M → M.Coprime r → ∀ i, H.wt i ≠ 0 → ∀ (a : ℚ_[r]) (ε : ℝ),
    0 < ε → ∃ α ∈ submodule_extension_structure D r M, ∀ j j', ‖(α j j' : ℚ_[r]) - (1 + a • ad D.L ℚ_[r] (Pᵀ i) +
      (a ^ 2 / 2) • ad D.L ℚ_[r] (Pᵀ i) ^ 2 : sq_matrix D.n ℚ_[r]) j j'‖ < ε
def approximation_by_submonoid_closure : Prop := holds_free_lattice_evaluation fun {n _} H c _ => ∀ (D : data_bundle_almost_complex_lattice_automorphic) (r : ℕ) [Fact r.Prime] P, c < r → circuit_element H D (r := r) P → n = D.n →
  ∀ M, 0 < M → M.Coprime r → ∃ s : Finset (sq_matrix D.n ℚ), ↑s ⊆ submodule_extension_structure D r M ∧ ∀ Y ∈ D.pp D.y₀, ∀ (F : Finset (vec_2 D.n ℝ)) (ε : ℝ),
    ↑F ⊆ D.X → 0 < ε → ∃ α ∈ Submonoid.closure (↑s ∪ {α | ∃ γ ∈ D.tag_of M, α = frobenius_lift_framework.map_int_to_rat γ.1} : Set (sq_matrix D.n ℚ)),
      ∀ y ∈ F, ‖map_to_real_x α *ᵥ y - NormedSpace.exp (ad D.L ℝ Y) *ᵥ y‖ < ε
def polynomial_identity_on_dense_range : Prop := ∀ (Δ 𝒢 : Type) [Group Δ] [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [ConnectedSpace 𝒢]
  (ι : Δ →* 𝒢), DenseRange ι → ∀ (K : Type) [Field K] m (f : Δ →* sq_matrix m K) (V : Set 𝒢), IsOpen V → V.Nonempty →
    ∀ Q : MvPolynomial (Fin m × Fin m) K, (∀ δ, ι δ ∈ V → MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0) →
      ∀ δ, MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0
def nilpotent_ad_implies_zero_rational : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ E r A (P : Lie.root_data_structure L J E (r := r) A ⊤), Lie.matrix_entrywise_bounded_analytic E → P.normalization_structure →
  ∃ J' ∈ affine_set L J, ∃ P' : Lie.root_data_structure L J' E A ⊤, P'.normalization_structure ∧ P'.μ = P.μ ∧ ∀ (v : Fin r → ℤ) (e : vec_2 n ℂ), Lie.local_solution_data_group_action_analytic_solution A v →
    (∃ j, Odd ((v ᵥ* A) j)) → (∀ i, e i ∈ E) → (∀ j, commutator_x L ℂ (commutator_x L ℂ (P'.e j) (P'.f j)) e = (v ᵥ* A) j • e) →
    ∀ a : vec_2 n ℚ, (fun i => (a i : ℂ)) ∈ Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, z = σ ∘ e ∨ z = σ ∘ commutator_x L ℂ e (star e)} →
      IsNilpotent (ad L ℚ a) → a = 0
def main_implication_one_algebraic_group_decomposition : Prop := weight_module_invariance → definable_lattice_transfer → ring_closure_property → hat_predicate
def main_implication_two_algebraic_group_decomposition : Prop := weight_module_invariance → ring_closure_property → Lie.main_structural_properties → approximation_by_submonoid_closure

end almost_complex_lattice_automorphic.algebraic_group_decomposition
