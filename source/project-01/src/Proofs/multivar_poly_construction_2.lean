import Proofs.height_bound_nullstellensatz
set_option autoImplicit false

namespace parametrization_bound_main_framework.M
end parametrization_bound_main_framework.M
namespace effective_nullstellensatz_2.M
open parametrization_bound_main_framework parametrization_bound_main_framework.M
variable [height_bound_class]
open MvPolynomial IntermediateField reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure
open hilbert_function_degree_bounds.C (main_result_6_2 invariant_under_equivalence algebraic_dependence_evaluation)
open Fintype (card)
noncomputable section
abbrev bounded_poly_property (N d : ℕ) := Fin (N + 1) → Fin (d + 1)
section
variable {M κ δ : ℕ} {K : Type} [Field K]
def polynomial_hom_add_variable : tangent_space_structure (κ + 1) K →ₐ[K] tangent_space_structure κ K := bind₁ (Fin.cons 1 X)
def polynomial_hom_rename_and_bind (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) : tangent_space_structure (κ + 1) K →ₐ[K] tangent_space_structure M K :=
  bind₁ (Fin.cons (X (e 0)) (Fin.cons (∑ i, C (n i) * X i) fun j => X (e j.succ)))
structure sieve_parameter_conditions (I : Ideal (tangent_space_structure M K)) (e : Fin (κ + 1) ↪ Fin (M + 1)) (n : Fin (M + 1) → K) (H : tangent_space_structure (κ + 1) K)
    (A : Fin (M + 1) → tangent_space_structure (κ + 1) K) : Prop where
  ind : ∀ P : tangent_space_structure κ K, rename e P ∈ I → P = 0
  join_adjoin_refinement : Irreducible (polynomial_hom_add_variable H)
  key : ∀ R m, R.IsHomogeneous m → (polynomial_hom_rename_and_bind e n R ∈ I ↔ polynomial_hom_add_variable H ∣ polynomial_hom_add_variable R)
  eq : ∀ i, polynomial_hom_rename_and_bind e n (A i) * X (e 0) - polynomial_hom_rename_and_bind e n (A (e 0)) * X i ∈ I
  off : polynomial_hom_rename_and_bind e n (A (e 0)) ∉ I
end
structure approx_condition_A (M κ δ : ℕ) where
  (s d t : ℕ)
  e : Fin (κ + 1) ↪ Fin (M + 1)
  n : Fin (M + 1) → Fin s
  h : bounded_poly_property (κ + 1) d → Fin s
  a : Fin (M + 1) → bounded_poly_property (κ + 1) d → Fin s
  f : Fin (M + 1) → bounded_poly_property M δ → Fin s
  c : Fin (M + 1) → Fin (M + 1) → bounded_poly_property M t → Fin s
  μ : bounded_poly_property (κ + 1) d
  deg : ∑ i, (μ i : ℕ) = d
  pos : (μ 1 : ℕ) ≠ 0
namespace approx_condition_A
variable {M κ δ : ℕ} (σ : approx_condition_A M κ δ) {K : Type} [Field K] (b : Fin σ.s → K)
def Le (g : ℕ) : Prop := M + δ + σ.s + σ.d + σ.t ≤ g
abbrev H : tangent_space_structure (κ + 1) K := main_result_6_2 (b ∘ σ.h)
abbrev A (i : Fin (M + 1)) : tangent_space_structure (κ + 1) K := main_result_6_2 (b ∘ σ.a i)
abbrev F (i : Fin (M + 1)) : tangent_space_structure M K := main_result_6_2 (b ∘ σ.f i)
abbrev π : tangent_space_structure (κ + 1) K →ₐ[K] tangent_space_structure M K := polynomial_hom_rename_and_bind σ.e (b ∘ σ.n)
abbrev number_field_discriminant_height_bounds (i : Fin (M + 1)) : tangent_space_structure M K := X i ^ (σ.t + δ) - ∑ l, main_result_6_2 (b ∘ σ.c i l) * σ.F b l
def divisibility_condition_construction_data (P : tangent_space_structure M K) : Prop := polynomial_hom_add_variable (σ.H b) ∣ bind₁ (fun i => polynomial_hom_add_variable (σ.A b i)) P
structure graded_data_structure : Prop where
  one : b (σ.h σ.μ) = 1
  join_adjoin_refinement : Irreducible (polynomial_hom_add_variable (σ.H b))
  del : ¬ σ.divisibility_condition_construction_data b (X (σ.e 0))
  main_result_3_2 : ∀ j : Fin κ, polynomial_hom_add_variable (σ.H b) ∣ polynomial_hom_add_variable (σ.A b (σ.e j.succ)) - polynomial_hom_add_variable (σ.A b (σ.e 0)) * X j.succ
  on : σ.divisibility_condition_construction_data b (bind₁ (σ.F b) (σ.π b (σ.H b)))
  eq : ∀ i, σ.divisibility_condition_construction_data b (bind₁ (σ.F b) (σ.π b (σ.A b i) * X (σ.e 0) - σ.π b (σ.A b (σ.e 0)) * X i))
  off : ¬ σ.divisibility_condition_construction_data b (bind₁ (σ.F b) (X (σ.e 0) * σ.π b (σ.A b (σ.e 0))))
  integral_dependence_property_proof : ∀ i, σ.divisibility_condition_construction_data b (σ.number_field_discriminant_height_bounds b i)
def Ab : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L], σ.graded_data_structure (algebraMap K L ∘ b)
def ideal_homogeneous_condition (I : Ideal (tangent_space_structure M K)) : Prop := Hom I ∧ ∀ P m, P.IsHomogeneous m → (P ∈ I ↔ σ.divisibility_condition_construction_data b P)
def tale_point_data (z : Fin (M + 1) → K) : Prop := ∃ w, eval w (polynomial_hom_add_variable (σ.H b)) = 0 ∧ eval w (polynomial_hom_add_variable (σ.A b (σ.e 0))) ≠ 0 ∧
  ∀ i, eval w (polynomial_hom_add_variable (σ.A b i)) = eval w (polynomial_hom_add_variable (σ.A b (σ.e 0))) * z i
end approx_condition_A

def dense_implies_nonempty_extension : Prop := ∀ (K : Type) [Field K] N d, (∀ u : bounded_poly_property N d → K, (main_result_6_2 u).IsHomogeneous d ∧ (∀ (L : Type) [Field L] (φ : K →+* L),
  MvPolynomial.map φ (main_result_6_2 u) = main_result_6_2 (φ ∘ u))) ∧ (∀ P : tangent_space_structure N K, P.IsHomogeneous d → ∃ u : bounded_poly_property N d → K, main_result_6_2 u = P) ∧
  (∀ P : tangent_space_structure N K, P.totalDegree ≤ d → ∃ u : bounded_poly_property (N + 1) d → K, polynomial_hom_add_variable (main_result_6_2 u) = P) ∧ ∀ u : bounded_poly_property (N + 1) d → K, (polynomial_hom_add_variable (main_result_6_2 u)).totalDegree ≤ d ∧
    (∀ μ : bounded_poly_property (N + 1) d, ∑ i, (μ i : ℕ) = d → (polynomial_hom_add_variable (main_result_6_2 u)).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i.succ) = u μ) ∧
    ∀ α ∈ (polynomial_hom_add_variable (main_result_6_2 u)).support, ∃ μ : bounded_poly_property (N + 1) d, ∑ i, (μ i : ℕ) = d ∧ ∀ i, α i = μ i.succ
def property_extension : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] κ (χ : tangent_space_structure κ K) (w : Fin (κ + 1) → L), Irreducible χ →
  (AlgebraicIndependent K fun j : Fin κ => w j.succ) → aeval w χ = 0 → ∀ P, aeval w P = 0 → χ ∣ P
def ring_map_divisibility_main : Prop := ∀ (R K : Type) [CommRing R] [CommRing K] (φ : R →+* K) κ (χ P : tangent_space_structure κ R) α, Function.Injective φ → χ.coeff α = 1 →
  MvPolynomial.map φ χ ∣ MvPolynomial.map φ P → χ ∣ P

def existence_with_embedding : Prop := induction_scheme_height_bound_dynamical_systems fun {M κ _} D k _ => ∃ (L : Type) (_ : Field L) (_ : Algebra dual_algebraic_closure_Q L) (x : Fin (M + 1) → L) (e : Fin (κ + 1) ↪ Fin (M + 1)),
  (∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I)) ∧ (∀ P : tangent_space_structure κ dual_algebraic_closure_Q, rename e P ∈ D.I → P = 0) ∧ x (e 0) = 1 ∧
    char_zero_reduction_valuation dual_algebraic_closure_Q (T 9 k) (fun j : Fin κ => x (e j.succ)) x
def coefficient_nonvanishing : Prop := induction_scheme_height_bound_dynamical_systems fun {M κ _} D k _ => ∃ d ≤ T 20 k, ∃ (e : _) (n : Fin (M + 1) → ℕ) (u : bounded_poly_property (κ + 1) d → dual_algebraic_closure_Q)
  (a : Fin (M + 1) → bounded_poly_property (κ + 1) d → dual_algebraic_closure_Q) (μ : bounded_poly_property (κ + 1) d), (∀ i, n i ≤ d) ∧ sieve_parameter_conditions D.I e (fun i => n i) (main_result_6_2 u) (fun i => main_result_6_2 (a i)) ∧
    ∑ i, (μ i : ℕ) = d ∧ (μ 1 : ℕ) ≠ 0 ∧ u μ ≠ 0
def ge_pow_two (U : ℝ) {ι : Type} (q : ι → carrier_type) : Prop := ∀ i, height_chain_conjectures.log_house ![1, q i] ≤ U
def height_estimates : Prop := (∀ (γ : Type) [Fintype γ] g (R : MvPolynomial γ ℤ) (c : γ → carrier_type) (U : ℝ), card γ ≤ g → bounded_height_number_field_conditions g R → 1 ≤ U → ge_pow_two U c →
  height_chain_conjectures.log_house ![1, aeval c R] ≤ (T 6 g : ℕ) * U) ∧ (∀ a b : carrier_type, height_chain_conjectures.log_house ![1, a / b] ≤ height_chain_conjectures.log_house ![1, a] + height_chain_conjectures.log_house ![1, b]) ∧ ∀ n : ℕ, height_chain_conjectures.log_house ![1, (n : carrier_type)] ≤ n
def matrix_extension_degree_bound : Prop := ∀ (α ι V : Type) [Fintype ι] [AddCommGroup V] [Module dual_algebraic_closure_Q V] (v : α → ι → carrier_type) (φ : (ι → dual_algebraic_closure_Q) →ₗ[dual_algebraic_closure_Q] V) (u : ι → dual_algebraic_closure_Q)
  (U : ℝ), 1 ≤ U → (∀ a, ge_pow_two U (v a)) → (∀ a, ∑ l, u l * v a l = 0) → φ u ≠ 0 → ∃ u' : ι → carrier_type, ge_pow_two ((T 10 (card ι) : ℕ) * U) u' ∧
    (∀ a, ∑ l, u' l * v a l = 0) ∧ φ (fun l => u' l) ≠ 0 ∧ ∀ l, u l = 0 → u' l = 0
def local_meromorphic_solution : Prop := induction_scheme_height_bound_dynamical_systems fun {M _ _} D k G => k ≤ G → ∀ U : ℝ, D.main_arithmetic_geometry_results 1 U → D.dense_predicate G {x | D.I ≤ witt_ideal dual_algebraic_closure_Q x ∧ ∃ (p q : Fin (M + 1) → carrier_type) (c : dual_algebraic_closure_Q),
  ge_pow_two U p ∧ ge_pow_two U q ∧ c ≠ 0 ∧ (x = fun i => (p i : dual_algebraic_closure_Q)) ∧ c • primrec_fst_of_tuple D.F x = fun i => (q i : dual_algebraic_closure_Q)}
structure specialization_structure_main {M κ δ : ℕ} (D : diagonal_structure M κ δ) (σ : approx_condition_A M κ δ) (b : Fin σ.s → dual_algebraic_closure_Q) : Prop where
  one : b (σ.h σ.μ) = 1
  par : sieve_parameter_conditions D.I σ.e (b ∘ σ.n) (σ.H b) (σ.A b)
  sp : ∃ a : dual_algebraic_closure_Q, a ≠ 0 ∧ ∀ i, σ.F b i - C a * D.F i ∈ D.I ∧ σ.number_field_discriminant_height_bounds b i ∈ D.I
def existence_of_specialization_main : Prop := induction_scheme_height_bound_dynamical_systems fun {M κ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.main_arithmetic_geometry_results 1 U → ∃ (σ : approx_condition_A M κ δ) (b : Fin σ.s → carrier_type),
  σ.Le (T 30 k) ∧ ge_pow_two ((T 40 k : ℕ) * U) b ∧ specialization_structure_main D σ fun i => b i
def specialization_homogeneity_transfer : Prop := ∀ M κ δ (D : diagonal_structure M κ δ) σ b, specialization_structure_main D σ b → σ.graded_data_structure b ∧ (σ.π b (σ.A b (σ.e 0))).IsHomogeneous σ.d ∧
  ∀ z, D.I ≤ witt_ideal dual_algebraic_closure_Q z → z (σ.e 0) = 1 → eval z (σ.π b (σ.A b (σ.e 0))) ≠ 0 → σ.tale_point_data b z

def g_field_transfer {ι K F : Type} [Field K] [Field F] (g : ℕ) (β : ι → K) (b : ι → F) : Prop :=
  zero_preserving_map β b ∧ ∀ R : MvPolynomial ι ℤ, bounded_height_number_field_conditions g R → aeval b R = 0 → aeval β R = 0
def auxiliary_data_reduction : Prop := ∀ (ι : Type) [Fintype ι] (b : ι → carrier_type) (S : Finset ι) k G, 2 * card ι ≤ k → T 2 k ≤ G →
  (∀ i, bounded_dependence_with_constant k (fun t : S => b t) (b i)) → ¬ has_small_degree_annihilator (T 10 G) (fun t : S => b t) → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω)
    (β : ι → Ω), adjoin ℚ (Set.range β) = ⊤ ∧
      B.smooth_nonvanishing_theta_structure (T 2 k) (fun t : S => β t) β ∧ g_field_transfer G β b
def elementary_transfer_algebraically_closed : Prop := ∀ (ι K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g (β : ι → K) (b : ι → F)
  (P : algebraic_dependence_evaluation ι), g_field_transfer (T 8 g) β b → invariant_under_equivalence g P → (P K β ↔ P F b)
def specialization_transfer_preservation_main : Prop := ∀ M κ δ (σ : approx_condition_A M κ δ) (K F : Type) [Field K] [Field F] [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] g
  (β : Fin σ.s → K) (b : Fin σ.s → F), σ.Le g → g_field_transfer (T 20 g) β b → σ.graded_data_structure b → σ.graded_data_structure β

def universal_property_holds_for_all_ab (P : ∀ {M κ δ : ℕ} (σ : approx_condition_A M κ δ) (Ω : Type) [Field Ω] [CharZero Ω], (Fin σ.s → Ω) → Prop) : Prop :=
  ∀ M κ δ (σ : approx_condition_A M κ δ) (Ω : Type) [Field Ω] [CharZero Ω] β, σ.Ab β → P σ Ω β
def prime_ideal_existence_main : Prop := universal_property_holds_for_all_ab fun {M κ _} σ Ω _ _ β => ∃ I : Ideal (tangent_space_structure M Ω), σ.ideal_homogeneous_condition β I ∧
  (∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime) ∧
  Algebra.trdeg Ω (tangent_space_structure M Ω ⧸ I) = (κ + 1 : ℕ) ∧ (∀ P ∈ I, bind₁ (σ.F β) P ∈ I) ∧ ∀ i, σ.number_field_discriminant_height_bounds β i ∈ I
def transcendence_basis_extension_main : Prop := universal_property_holds_for_all_ab fun {M κ _} σ Ω _ _ β => ∀ I, σ.ideal_homogeneous_condition β I → ∀ q (S : Fin q → Fin σ.s) j m, σ.Le j → B.smooth_nonvanishing_theta_structure j (β ∘ S) β →
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), period_lift_condition I κ x ∧
    (∀ i, x i (σ.e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (σ.e p.2.succ)) ∧
    (∀ i l, bounded_dependence_with_constant (T 25 j) (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (σ.e p.succ)) (x i l)) ∧
    ∀ (b : Fin σ.s → dual_algebraic_closure_Q) (z : Fin m → affine_space_over_algebraic_closure_polynomial_degree_height_tower M), zero_preserving_map β b → (∀ i, σ.tale_point_data b (z i)) →
      zero_preserving_map (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim b z.uncurry)
def main_theorem_hypotheses_main : Prop := B.linear_recurrence_and_polynomial_bounds → existence_of_specialization_main → specialization_homogeneity_transfer → auxiliary_data_reduction → specialization_transfer_preservation_main → prime_ideal_existence_main → transcendence_basis_extension_main → base_iteration_existence

end
end effective_nullstellensatz_2.M
