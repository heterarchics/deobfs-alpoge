import Proofs.transcendence_bounded_freeness_7
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
open IntermediateField Filter reduction_valuation_roth Submodule
noncomputable section
section
variable {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
structure dual_basis_structure_galois_valuation_descent (z : σ → L) (D : σ → Derivation k L L) : Prop where
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
  ind : AlgebraicIndependent k z
  fin : FiniteDimensional (adjoin k (Set.range z)) L
  sep : Algebra.IsSeparable (adjoin k (Set.range z)) L
def to_matrix (D : σ → Derivation k L L) (h : σ → L) : L := (Matrix.of fun a b => D a (h b)).det
def algebra_trace (α : K →+* L) (g : L) : K := letI := α.toAlgebra; Algebra.trace K L g
structure p_basis_structure (p : ℕ) (z : σ → L) (C : L →+ L) : Prop where
  gen : ∀ g, ∃ h : (σ → Fin p) → L, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0
end
def holds_for_all_fields (P : ∀ (_ : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ], (σ → L) → (σ → Derivation k L L) → Prop) :
    Prop := ∀ (p : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] [CharP k p] [PerfectField k] z D,
  p.Prime → dual_basis_structure_galois_valuation_descent z D → P p k L σ z D
def existence_of_constant_foundations : Prop := holds_for_all_fields fun p _ _ _ _ _ _ _ _ z _ => ∃ C, p_basis_structure p z C
def diagram_det_extension_property : Prop := holds_for_all_fields fun p _ _ _ _ _ _ _ _ z D => ∀ C h, p_basis_structure p z C → to_matrix D h ≠ 0 → ∃ C', p_basis_structure p h C' ∧ ∀ g, C (g * to_matrix D h) = C' g * to_matrix D h
def contraction_fixed_point : Prop := ∀ (p : ℕ) (K L σ : Type) [Field K] [Field L] [Fintype σ] [DecidableEq σ] [CharP K p] (α : K →+* L) (z : σ → K) C C',
  p.Prime → p_basis_structure p z C → p_basis_structure p (α ∘ z) C' → (∀ a, C' (α a) = α (C a)) ∧ ∀ g, algebra_trace α (C' g) = C (algebra_trace α g)

structure dimension_parameters where (q κ M δ c d D : ℕ)
structure construction_data_foundations (ν : dimension_parameters) (Ω Y R : Type) [Field Ω] [Field R] [Algebra Ω R] where
  t : Fin ν.q → Ω
  y : Fin ν.κ → Y
  x : Fin (ν.M + 1) → R
  m : Fin ν.D → R
  φ : R →ₐ[Ω] R
  lam : R
  τ : R →ₗ[Ω] R
namespace construction_data_foundations
variable {ν : dimension_parameters} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : construction_data_foundations ν Ω Y R)
def V : Submodule Ω R := span Ω (Set.range S.x)
def P : Submodule Ω R := span Ω (insert 1 (Set.range (algebraMap Y R ∘ S.y)))
def lam_phi_x_submodule : Submodule Ω R := span Ω (Set.range fun i => S.lam * S.φ (S.x i))
def z : Fin ν.q ⊕ Fin ν.κ → R := algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y
def T (a : ℕ) : R →ₗ[Ω] R := S.τ ∘ₗ LinearMap.mulLeft Ω (S.lam⁻¹ ^ a)
def E : ℕ → ℕ → Submodule Ω R
  | 0, a => S.V ^ (a - (ν.κ + 1))
  | n + 1, a => S.V ^ (a - (ν.κ + 1)) ⊔ (E n (a * ν.δ)).map (S.T a)
structure density_condition_good_points_density (k : Type) [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] : Prop where
  tow : IsScalarTower Ω Y R ∧ IsScalarTower k Ω Y ∧ IsScalarTower k Y R
  two : 2 ≤ ν.δ
  fr : (∃ D, dual_basis_structure_galois_valuation_descent (k := k) S.t D) ∧ (∃ D, dual_basis_structure_galois_valuation_descent (k := k) (Sum.elim (algebraMap Ω Y ∘ S.t) S.y) D) ∧
    ∃ D, dual_basis_structure_galois_valuation_descent (k := k) S.z D ∧ to_matrix D (S.φ ∘ S.z) ≠ 0 ∧ ∀ g, S.τ g = algebra_trace (S.φ : R →+* R) (g / to_matrix D (S.φ ∘ S.z))
  lin : insert 1 (Set.range (algebraMap Y R ∘ S.y)) ⊆ span k (Set.range S.x)
  top : adjoin Ω (Set.range S.y) = ⊤
  bas : LinearIndependent Y S.m ∧ span Y (Set.range S.m) = ⊤ ∧ ∀ l, S.m l ∈ S.V ^ ν.d
  int : S.V ^ (ν.c + 1) ≤ S.P * S.V ^ ν.c ∧ ∀ j ≤ ν.c, ∀ g ∈ S.V ^ j, algebraMap Y R (Algebra.trace Y R g) ∈ S.P ^ j
  map_aeval_2 : S.lam ≠ 0 ∧ S.τ ≠ 0 ∧ S.lam_phi_x_submodule ≤ S.V ^ ν.δ ∧ S.V ^ (ν.c + ν.δ) ≤ S.lam_phi_x_submodule * S.V ^ ν.c
structure normalization_structure (a n e : ℕ) : Prop where
  le : ν.κ + 1 ≤ a
  stab_u : ∀ j ≤ ν.c, (S.V ^ ((a + j) * ν.δ - a) * S.E n a).map (S.T (a + j)) ≤ S.V ^ j * S.E n a
  del : ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧ ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1))
variable {L : Type} [Field L] [Algebra Ω L] {m : ℕ} (ι : Fin m → R →ₐ[Ω] L)
def Z : Fin ν.q ⊕ Fin m × Fin ν.κ → L := Sum.elim (algebraMap Ω L ∘ S.t) fun i => ι i.1 (algebraMap Y R (S.y i.2))
variable (k : Type) [Field k] [Algebra k L]
def G {l : ℕ} (X : Fin l → R) (j j' : ℕ) : Submodule k L :=
  span k (insert 1 (Set.range (algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span k (Set.range (ι i ∘ X)) ^ j'
end construction_data_foundations
def induction_scheme_height_bound_dynamical_systems (ν : dimension_parameters) (k : Type) [Field k] (P : ∀ {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
    [Algebra k Ω], construction_data_foundations ν Ω Y R → Prop) : Prop := ∀ (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  [Algebra k Ω] [Algebra k Y] [Algebra k R] (S : construction_data_foundations ν Ω Y R), S.density_condition_good_points_density k → P S
def exists_torsion_bound : Prop := ∀ ν, induction_scheme_height_bound_dynamical_systems ν ℚ fun S => ∃ a n e, S.normalization_structure a n e ∧ S.normalization_structure (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a
def ratio_in_submodule {ν : dimension_parameters} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : construction_data_foundations ν Ω Y R) (p a n : ℕ) :
    Prop := ∀ C, p_basis_structure p S.z C → (∀ g ∈ S.V ^ (a * p - (ν.κ + 1)), C g ∈ S.E n a) ∧ ∀ h ∈ S.E n a,
  ∃ g ∈ S.V ^ (a * p - (ν.κ + 1)), ∀ c : Ω, C (c • g) = C (c • ∏ i, algebraMap Y R (S.y i) ^ (p - 1)) * h
def homomorphism_height_bound : Prop := ∀ ν a n e, ∀ᶠ p in atTop, p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k],
  induction_scheme_height_bound_dynamical_systems ν k fun S => S.normalization_structure a n e → ratio_in_submodule S p a n
def local_analytic_stratification : Prop := ∀ ν (p a n : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k], induction_scheme_height_bound_dynamical_systems ν k fun {Ω _ R _ _ _ _ _ _ _} S =>
  ratio_in_submodule S p a n → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R)
    (s c j r : ℕ) C, p_basis_structure p (S.Z ι) C → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → p = s * j + r → c + ν.κ + 1 ≤ a * r →
      span Ω (C '' (S.G ι k X (ν.q * s) a ^ j * S.G ι k S.x (ν.q * r) (a * r - (ν.κ + 1)) :)) = ∏ i, (S.E n a).map (ι i).toLinearMap

section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) (W' : ValuationSubring K')
def lattice_structure : Type := IsLocalRing.ResidueField W
instance : Field (lattice_structure W) := inferInstanceAs (Field (IsLocalRing.ResidueField W))
open Classical in
def real_span_lie (a : K) : lattice_structure W := if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0
def compatible_ring_hom_pair (α : K →+* K') (β : lattice_structure W →+* lattice_structure W') : Prop := W'.comap α = W ∧ ∀ a, β (real_span_lie W a) = real_span_lie W' (α a)
class CompatibleResidueMapClass [Algebra K K'] where
  β : lattice_structure W →+* lattice_structure W'
  monotone_in_exponent_height_place_bounds_3 : compatible_ring_hom_pair W W' (algebraMap K K') β
instance [Algebra K K'] [o : CompatibleResidueMapClass W W'] : Algebra (lattice_structure W) (lattice_structure W') := o.β.toAlgebra
def d_minus [Algebra K K'] [CompatibleResidueMapClass W W'] (U : Submodule K K') : Submodule (lattice_structure W) (lattice_structure W') := span _ (real_span_lie W' '' U)
variable (K) in
class good_ring : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
  reg : ∀ a : K, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ K)
end
def approximation_transfer_3 : Filter ℕ := atTop ⊓ principal {p | p.Prime}
abbrev unit_congruence_pair := ∀ (K : Type) [Field K], ℕ → ValuationSubring K
structure GoodValuationFamily (W : unit_congruence_pair) : Prop where
  main_product_construction : ∀ᶠ p in approximation_transfer_3, (W ℚ p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [good_ring K] (a : K), ∀ᶠ p in approximation_transfer_3, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [good_ring K] [good_ring K'] (α : K →+* K'), ∀ᶠ p in approximation_transfer_3, (W K' p).comap α = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [good_ring K] [good_ring K'] [Algebra K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], LinearIndependent (lattice_structure (W K p)) (real_span_lie (W K' p) ∘ g)
  reduction_map_adjoin_preserved : ∀ (K ι : Type) [Field K] [good_ring K] [Finite ι] (z : ι → K), AlgebraicIndependent ℚ z →
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W ℚ p) (W K p)], AlgebraicIndependent (lattice_structure (W ℚ p)) (real_span_lie (W K p) ∘ z)
def exists_reduction_family : Prop := ∃ W, GoodValuationFamily W
def universal_predicate (P : ∀ (_ : unit_congruence_pair) (K K' : Type) [Field K] [Field K'] [good_ring K] [good_ring K'] [Algebra K K'], Prop) : Prop :=
  ∀ W, GoodValuationFamily W → ∀ (K K' : Type) [Field K] [Field K'] [good_ring K] [good_ring K'] [Algebra K K'], P W K K'
def reduction_preserves_module_structure : Prop := universal_predicate fun W K K' _ _ _ _ _ => (∀ᶠ p in approximation_transfer_3, Nonempty (CompatibleResidueMapClass (W K p) (W K' p)) ∧ CharP (lattice_structure (W K p)) p ∧ PerfectField (lattice_structure (W ℚ p))) ∧
  (∀ p [CompatibleResidueMapClass (W K p) (W K' p)] U a, a ∈ d_minus (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ real_span_lie _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], d_minus (W K p) (W K' p) (span K s) = span _ (real_span_lie _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (lattice_structure (W K p)) (real_span_lie (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], d_minus (W K p) (W K' p) (U * U') = d_minus _ _ U * d_minus _ _ U' ∧
    d_minus (W K p) (W K' p) (U ⊔ U') = d_minus _ _ U ⊔ d_minus _ _ U' ∧ (d_minus (W K p) (W K' p) U ≤ d_minus _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in approximation_transfer_3, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (real_span_lie (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ real_span_lie (W K' p) g' = real_span_lie _ g)
def reduction_preserves_trace_and_derivatives : Prop := universal_predicate fun W K K' _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)],
    Module.finrank (lattice_structure (W K p)) (lattice_structure (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (lattice_structure (W K p)) _ (real_span_lie (W K' p) a) = real_span_lie _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, dual_basis_structure_galois_valuation_descent (k := ℚ) z D → ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W ℚ p) (W K p)],
    ∃ D', dual_basis_structure_galois_valuation_descent (k := lattice_structure (W ℚ p)) (real_span_lie (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (real_span_lie _ a) = real_span_lie _ (D i a)
def reduction_preserves_schemes_foundations : Prop := ∀ W, GoodValuationFamily W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [good_ring Ω] [good_ring Y] [good_ring R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : construction_data_foundations ν Ω Y R), S.density_condition_good_points_density ℚ → S.normalization_structure a n e → ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Ω p) (W Y p)] [CompatibleResidueMapClass (W Y p) (W R p)]
    [CompatibleResidueMapClass (W ℚ p) (W Ω p)] [CompatibleResidueMapClass (W ℚ p) (W Y p)] [CompatibleResidueMapClass (W ℚ p) (W R p)], ∃ S' : construction_data_foundations ν (lattice_structure (W Ω p)) (lattice_structure (W Y p)) (lattice_structure (W R p)),
      S'.density_condition_good_points_density (lattice_structure (W ℚ p)) ∧ S'.normalization_structure a n e ∧ S'.t = real_span_lie _ ∘ S.t ∧ S'.y = real_span_lie _ ∘ S.y ∧ S'.x = real_span_lie _ ∘ S.x ∧ S'.E n a = d_minus _ _ (S.E n a)

section
variable {L σ : Type} [Field L] [good_ring L] [Fintype σ] [DecidableEq σ]
def good_basis_data (W : unit_congruence_pair) (z : σ → L) (s : ℕ) (G : Submodule ℚ L) (I : Finset ℕ) (H : ℕ → Submodule ℚ L) (U : Set L) : Prop :=
  ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W ℚ p) (W L p)] C, p_basis_structure p (real_span_lie (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ d_minus (W ℚ p) (W L p) G ^ j * d_minus _ _ (H r), C g ∈ real_span_lie (W L p) '' U
def derivation_structure_standard_etale_charts {L σ : Type} [Field L] [CharZero L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over ℚ O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def universal_property_holds_for_all_ab (P : ∀ {L σ : Type} [Field L] [good_ring L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule ℚ L → Finset ℕ → (ℕ → Submodule ℚ L) →
    (Set L → Prop) → Prop) : Prop := ∀ W, GoodValuationFamily W → ∀ (L σ : Type) [Field L] [good_ring L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  dual_basis_structure_galois_valuation_descent (k := ℚ) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (good_basis_data W z s G I H)
def finite_dominating_set : Prop := universal_property_holds_for_all_ab fun {L _ _ _ _ _} _ _ _ _ _ full_data_transcendence_bounded_freeness => ∃ M : Submodule ℚ L, M.FG ∧ full_data_transcendence_bounded_freeness M
def reduction_valuation_descent : Prop := universal_property_holds_for_all_ab fun {L _ _ _ _ _} z s G I H full_data_transcendence_bounded_freeness => ∀ (M : Submodule ℚ L) O u i D (w : L), M.FG → full_data_transcendence_bounded_freeness M → dual_basis_structure_galois_valuation_descent (k := ℚ) u D → derivation_structure_standard_etale_charts O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * to_matrix D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * to_matrix D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, full_data_transcendence_bounded_freeness M'
def fg_intersection_closed : Prop := universal_property_holds_for_all_ab fun {L _ _ _ _ _} _ _ _ _ _ full_data_transcendence_bounded_freeness => ∀ (M : Submodule ℚ L) (Ω : Type) [Field Ω] [good_ring Ω] [Algebra Ω L] (U : Submodule Ω L),
  M.FG → U.FG → full_data_transcendence_bounded_freeness M → full_data_transcendence_bounded_freeness U → full_data_transcendence_bounded_freeness (M ∩ U)
def valuation_bound_on_basis : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, dual_basis_structure_galois_valuation_descent (k := ℚ) u D → derivation_structure_standard_etale_charts O u i →
  O.valuation (to_matrix D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (to_matrix D z * u i) < 1)
def reduction_main_inequality : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [good_ring Ω] [good_ring Y] [good_ring R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : construction_data_foundations ν Ω Y R), S.density_condition_good_points_density ℚ → S.normalization_structure a n e → ∀ (L : Type) [Field L] [good_ring L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, dual_basis_structure_galois_valuation_descent (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → value_group_of_family O S.x ^ s ≤ value_group_of_family O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, dual_basis_structure_galois_valuation_descent (k := ℚ) u D → derivation_structure_standard_etale_charts O u i →
    O.valuation (g * to_matrix D (S.Z ι) * u i) ^ s < max 1 (value_group_of_family O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, value_group_of_family O (ι j ∘ X) ^ a
def main_theorem_implication_chain_foundations : Prop := existence_of_constant_foundations → homomorphism_height_bound → local_analytic_stratification → exists_reduction_family → reduction_preserves_module_structure → reduction_preserves_trace_and_derivatives → reduction_preserves_schemes_foundations → finite_dominating_set → reduction_valuation_descent → fg_intersection_closed → valuation_bound_on_basis → reduction_main_inequality
def corollary_implication_foundations : Prop := exists_torsion_bound → reduction_main_inequality → main_theorem_transcendence_bounded_freeness_2

end
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
