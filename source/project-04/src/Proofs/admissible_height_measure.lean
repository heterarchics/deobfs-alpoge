import Proofs.transcendence_valuation_cover

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
abbrev galois_descent_twist := ℂ ≃+* ℂ
instance : MeasurableSpace galois_descent_twist := .comap (fun τ a => τ a) (inferInstance : MeasurableSpace (ℂ → ℂ))
abbrev place_type_measure_minkowski_constructions (ι : Type) := MvPolynomial ι ℂ
def ht {κ : Type} [Fintype κ] (P : Measure galois_descent_twist) (H : Submodule ℤ ℂ → ℝ) (x : κ → ℂ) : ℝ :=
  H (.span ℤ (Set.range x)) + ∫ τ : galois_descent_twist, Real.log ‖τ ∘ x‖ ∂P
structure admissible_data_complex_height_admissible_measure where
  P : Measure galois_descent_twist
  normalized_squared_norm : IsProbabilityMeasure P
  H : Submodule ℤ ℂ → ℝ
  int : ∀ a, Integrable (fun τ : galois_descent_twist => Real.log ‖τ a‖) P
  mono : ∀ M N, M ≠ ⊥ → N.FG → M ≤ N → H M ≤ H N
  mul : ∀ M N, M ≠ ⊥ → N ≠ ⊥ → M.FG → N.FG → H (M * N) = H M + H N
  pf : ∀ a ≠ 0, ht P H ![a] = 0
abbrev admissible_data_complex_height_admissible_measure.h (A : admissible_data_complex_height_admissible_measure) {κ : Type} [Fintype κ] (x : κ → ℂ) : ℝ := ht A.P A.H x
def admissible_data_complex_height_admissible_measure.valuation_filtration (A : admissible_data_complex_height_admissible_measure) : Prop := ∀ (c : Finset ℂ) (B : ℝ), {a ∈ Subfield.closure (c : Set ℂ) | A.h ![1, a] ≤ B}.Finite
structure mass_structure extends admissible_data_complex_height_admissible_measure where
  alg_closed_filtration_parametrization : toadmissible_data_complex_height_admissible_measure.valuation_filtration

section feasible_set_def
variable {ι κ κ' : Type}
def ideal_zero_set_complex_height_admissible_measure (p : Ideal (place_type_measure_minkowski_constructions ι)) : Set (ι → ℂ) := {x | p ≤ reduction_valuation_roth.witt_ideal ℂ x}
def ev (s : κ → place_type_measure_minkowski_constructions ι) (x : ι → ℂ) : κ → ℂ := fun k => eval x (s k)
def predicate_closed_under_iterate (τ : galois_descent_twist) (s : κ → place_type_measure_minkowski_constructions ι) : κ → place_type_measure_minkowski_constructions ι := fun k => map (τ : ℂ →+* ℂ) (s k)
def map_ideal_by_equiv (τ : galois_descent_twist) (p : Ideal (place_type_measure_minkowski_constructions ι)) : Ideal (place_type_measure_minkowski_constructions ι) := p.map (MvPolynomial.map (τ : ℂ →+* ℂ) : place_type_measure_minkowski_constructions ι →+* place_type_measure_minkowski_constructions ι)
def gen (p : Ideal (place_type_measure_minkowski_constructions ι)) : Filter (ι → ℂ) := ⨅ g ∉ p, 𝓟 {x ∈ ideal_zero_set_complex_height_admissible_measure p | eval x g ≠ 0}
def tree_node_tree_pullback_submodule (p : Ideal (place_type_measure_minkowski_constructions ι)) (r : ℕ) : Prop := p.IsPrime ∧ Algebra.trdeg ℂ (place_type_measure_minkowski_constructions ι ⧸ p) = r
abbrev index_type_sum_product (p : Ideal (place_type_measure_minkowski_constructions ι)) := Submodule ℂ (place_type_measure_minkowski_constructions ι ⧸ p)
def span_of_images (p : Ideal (place_type_measure_minkowski_constructions ι)) (s : κ → place_type_measure_minkowski_constructions ι) : index_type_sum_product p := .span ℂ (Set.range fun k => Ideal.Quotient.mk p (s k))
def Sub {p : Ideal (place_type_measure_minkowski_constructions ι)} (B L : index_type_sum_product p) : Prop := ∃ (g : place_type_measure_minkowski_constructions ι ⧸ p) (N : index_type_sum_product p), g ≠ 0 ∧ N ≠ ⊥ ∧ N.FG ∧ .span ℂ {g} * B * N ≤ L * N
def regular_add_scalar (ι : Type) : Option ι → place_type_measure_minkowski_constructions ι := fun o => o.elim 1 X
def growth_param_conditions (p : Ideal (place_type_measure_minkowski_constructions ι)) (s : κ → place_type_measure_minkowski_constructions ι) : Prop := ∃ m, Sub (span_of_images p (regular_add_scalar ι)) (span_of_images p s ^ (m + 1))
def asymptotic_growth_condition {p : Ideal (place_type_measure_minkowski_constructions ι)} (L : index_type_sum_product p) (r δ : ℕ) : Prop := 0 < δ ∧ ∃ b₀ : index_type_sum_product p, b₀.FG ∧ ∀ b : index_type_sum_product p, b.FG → b₀ ≤ b →
  Tendsto (fun e : ℕ => (Module.finrank ℂ ↥(L ^ e * b) : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)
def zero_set_of_polynomials {r : ℕ} (p : Ideal (place_type_measure_minkowski_constructions ι)) (q : Fin (r + 1) → place_type_measure_minkowski_constructions ι) (t : Fin r → ℂ) : Set (ι → ℂ) :=
  {z ∈ ideal_zero_set_complex_height_admissible_measure p | ev q z 0 ≠ 0 ∧ ∀ i, ev q z i.succ = t i * ev q z 0}
def reduction_structure_residue_map_module_structure {r : ℕ} (ν : Measure (Fin r → ℂ)) (c : ℝ) : Prop := IsProbabilityMeasure ν ∧ ν ≪ volume ∧
  (∀ θ : Fin r → ℂ, (∀ i, ‖θ i‖ = 1) → ν.map (θ * ·) = ν) ∧ ∫⁻ t, .ofReal (∑ i, |Real.log ‖t i‖|) ∂ν ≤ .ofReal c ∧ 0 ≤ c
def measure_factorization {r : ℕ} (p : Ideal (place_type_measure_minkowski_constructions ι)) (q : Fin (r + 1) → place_type_measure_minkowski_constructions ι) (ν : Measure (Fin r → ℂ)) (δ : ℕ) (m : Measure (ι → ℂ)) : Prop :=
  IsProbabilityMeasure m ∧ ∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ zero_set_of_polynomials p q t).encard ∂ν
structure test_data (ι : Type) where
  n : ℕ
  a : Fin n → place_type_measure_minkowski_constructions ι
  b : Fin n → place_type_measure_minkowski_constructions ι
  t : NNReal
def test_data.at (ψ : test_data ι) (τ : galois_descent_twist) (z : ι → ℂ) : ℝ := Real.log (max ‖ev (predicate_closed_under_iterate τ ψ.a) z‖ ‖ev (predicate_closed_under_iterate τ ψ.b) z‖) -
  Real.log (max (Real.exp (-ψ.t) * ‖ev (predicate_closed_under_iterate τ ψ.a) z‖) ‖ev (predicate_closed_under_iterate τ ψ.b) z‖)
def main_structure_valuation_derivation_bounds_2 (χ : galois_descent_twist → ℝ) : Prop := Measurable χ ∧ ∃ C, ∀ τ, |χ τ| ≤ C
abbrev character_to_measure_map (ι : Type) := galois_descent_twist → Measure (ι → ℂ)
variable (A : mass_structure)
def character_to_measure_map.valid_encoding_structure_conditional_midpoint_protocol (p : Ideal (place_type_measure_minkowski_constructions ι)) (m : character_to_measure_map ι) : Prop := (∀ᵐ τ ∂A.P, IsProbabilityMeasure (m τ) ∧ m τ (ideal_zero_set_complex_height_admissible_measure (map_ideal_by_equiv τ p))ᶜ = 0) ∧
  (∀ ψ : test_data ι, AEMeasurable (fun τ => ∫ z, ψ.at τ z ∂m τ) A.P) ∧ ∀ g ∉ p, ∀ᵐ τ ∂A.P, m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0
def distance_p1X_2L (m : character_to_measure_map ι) (χ : galois_descent_twist → ℝ) (ψ : test_data ι) (y : ι → ℂ) : ℝ := ∫ τ, χ τ * (ψ.at τ (τ ∘ y) - ∫ z, ψ.at τ z ∂m τ) ∂A.P
def lower_bound_eventually [Fintype κ] (p : Ideal (place_type_measure_minkowski_constructions ι)) (s : κ → place_type_measure_minkowski_constructions ι) (η : ℝ) (m : character_to_measure_map ι) : Prop := m.valid_encoding_structure_conditional_midpoint_protocol A p ∧
  ∀ n (χ : Fin n → galois_descent_twist → ℝ) (ψ : Fin n → test_data ι), (∀ i, main_structure_valuation_derivation_bounds_2 (χ i)) → ∀ δ > 0, ∃ᶠ y in gen p, A.h (ev s y) - η - δ ≤ ∑ i, distance_p1X_2L A m (χ i) (ψ i) y
def vanishing_limit_condition (p : Ideal (place_type_measure_minkowski_constructions ι)) (𝓕 : Filter (ι → ℂ)) (μ : character_to_measure_map ι) : Prop := μ.valid_encoding_structure_conditional_midpoint_protocol A p ∧ ∀ χ ψ, main_structure_valuation_derivation_bounds_2 χ → Tendsto (distance_p1X_2L A μ χ ψ) 𝓕 (𝓝 0)
end feasible_set_def

structure homogeneous_dynamical_system (d : ℕ) where
  κ : Type
  [fin : Fintype κ]
  J : Ideal (place_type_measure_minkowski_constructions κ)
  F : κ → place_type_measure_minkowski_constructions κ
  hom : ∀ k, (F k).IsHomogeneous d
  cone : ∀ x ∈ ideal_zero_set_complex_height_admissible_measure J, ∀ c : ℂ, c • x ∈ ideal_zero_set_complex_height_admissible_measure J
  maps : Set.MapsTo (ev F) (ideal_zero_set_complex_height_admissible_measure J) (ideal_zero_set_complex_height_admissible_measure J)
  nz : ∀ x ∈ ideal_zero_set_complex_height_admissible_measure J, ev F x = 0 → x = 0
attribute [instance] homogeneous_dynamical_system.fin
section dyn
variable {ι I : Type} [Fintype I] {d : ℕ} (A : mass_structure)
def normalized_iterate_limit (C : homogeneous_dynamical_system d) (x : C.κ → ℂ) : ℝ := limUnder atTop fun l => A.h ((ev C.F)^[l] x) / d ^ l
def A_is_normal {κ : Type} [Fintype κ] (F : κ → place_type_measure_minkowski_constructions κ) (d : ℕ) (z : κ → ℂ) : ℝ := limUnder atTop fun l => Real.log ‖(ev F)^[l] z‖ / d ^ l
def homogeneous_dynamical_system.extended_structure_with_deg_bound (C : homogeneous_dynamical_system d) (x : C.κ → ℂ) : Prop := ∃ a b, a < b ∧ ∃ c : ℂ, (ev C.F)^[b] x = c • (ev C.F)^[a] x
variable (p : Ideal (place_type_measure_minkowski_constructions ι)) (C : I → homogeneous_dynamical_system d) (s : ∀ i, (C i).κ → place_type_measure_minkowski_constructions ι)
def is_pull_family : Prop := 2 ≤ d ∧ ∀ i, Set.MapsTo (ev (s i)) (ideal_zero_set_complex_height_admissible_measure p) (ideal_zero_set_complex_height_admissible_measure (C i).J) ∧ ∃ k, s i k ∉ p
def joint_filter : Filter (ι → ℂ) := gen p ⊓ ⨅ i, comap (fun x => normalized_iterate_limit A (C i) (ev (s i) x)) (𝓝 0)
def to_function (l : ℕ) : (∀ i, (C i).κ) → place_type_measure_minkowski_constructions ι := fun k => ∏ i, bind₁ (s i) ((bind₁ (C i).F)^[l] (X (k i)))
def equidistribution_approximation [Fintype ι] (τ : galois_descent_twist) {r : ℕ} (ν : Measure (Fin r → ℂ)) (δ : ℕ) (μ : Measure (ι → ℂ)) : Prop :=
  (∀ g ∉ map_ideal_by_equiv τ p, μ {z | eval z g = 0} = 0) ∧ ∀ (D : Set (Fin r → ℂ)) (γ : (Fin r → ℂ) → ι → ℂ) L, IsCompact D → LipschitzOnWith L γ D →
    (∀ z ∈ D, γ z ∈ ideal_zero_set_complex_height_admissible_measure (map_ideal_by_equiv τ p) ∧ ∀ i, ev (predicate_closed_under_iterate τ (s i)) (γ z) ≠ 0) → ∃ (q : ℕ → Fin (r + 1) → place_type_measure_minkowski_constructions ι) (m : ℕ → Measure (ι → ℂ)),
      (∀ l, measure_factorization (map_ideal_by_equiv τ p) (q l) ν (d ^ (l * r) * δ) (m l) ∧ growth_param_conditions (map_ideal_by_equiv τ p) (q l) ∧ ∃ c : ℝ, ∀ z ∈ ideal_zero_set_complex_height_admissible_measure (map_ideal_by_equiv τ p),
        ‖ev (predicate_closed_under_iterate τ (to_function C s l)) z‖ ≤ c * ‖ev (q l) z‖ ∧ ‖ev (q l) z‖ ≤ c * ‖ev (predicate_closed_under_iterate τ (to_function C s l)) z‖) ∧
      (∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      TendstoUniformlyOn (fun l z => Real.log ‖ev (q l) (γ z)‖ / d ^ l) (fun z => ∑ i, A_is_normal (predicate_closed_under_iterate τ (C i).F) d (ev (predicate_closed_under_iterate τ (s i)) (γ z))) atTop D
def choice_admissibility {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ∀ i, (C i).κ → Ω) : Prop :=
  is_pull_family (reduction_valuation_roth.witt_ideal ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C (fun i k => X ⟨i, k⟩) ∧
    (joint_filter A (reduction_valuation_roth.witt_ideal ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C fun i k => X ⟨i, k⟩).NeBot
end dyn
def zero_density (S : Set ℕ) : Prop := Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)
def step_mean (N : ℕ) (a : ℕ → ℝ) : ℝ := (∑ n ∈ Finset.range N, a n) / N
def coefficients_in_subfield_complex_height_admissible_measure {ι : Type} (c : Finset ℂ) (p : Ideal (place_type_measure_minkowski_constructions ι)) : Prop := p ≤ .span {g ∈ p | ∀ m, g.coeff m ∈ Subfield.closure (c : Set ℂ)}
def universal_property_quantifier_complex_height_admissible_measure (P : ∀ (ι : Type) [Fintype ι], Ideal (place_type_measure_minkowski_constructions ι) → ℕ → Prop) : Prop := ∀ (ι : Type) [Fintype ι] p r, tree_node_tree_pullback_submodule p r → P ι p r

def evaluation_subspace : Prop := ∀ (B : Type) (P : place_type_measure_minkowski_constructions B), P ≠ 0 → let μ := Measure.infinitePi fun _ : B => (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let f := fun θ : B → ℝ => ‖eval (fun b => Complex.exp (2 * Real.pi * Complex.I * θ b)) P‖
  (∀ᵐ θ ∂μ, f θ ≠ 0) ∧ Integrable (fun θ => Real.log (f θ)) μ ∧ ∀ m ∈ P.support, Real.log ‖P.coeff m‖ ≤ ∫ θ, Real.log (f θ) ∂μ + Real.log 2 * ∑ b ∈ P.vars, (P.degreeOf b : ℝ)
def nonarchimedean_extension_exists : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (v : AbsoluteValue F ℝ), IsNonarchimedean v →
  ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap F L a) = v a
def measurable_field_homomorphism {F Ω : Type} [Field F] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ) : Prop := (∀ a, Measurable (σ a)) ∧ σ 1 =ᵐ[μ] 1 ∧
  ∀ a b, σ (a + b) =ᵐ[μ] σ a + σ b ∧ σ (a * b) =ᵐ[μ] σ a * σ b
def measurable_homomorphism_extension_exists : Prop := ∀ (F L Ω : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ),
  measurable_field_homomorphism μ σ → ∃ σ' : L → Ω → ℂ, measurable_field_homomorphism μ σ' ∧ ∀ a, σ' (algebraMap F L a) =ᵐ[μ] σ a
def pushforward_measure_on_galois_exists : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℂ → Ω → ℂ), measurable_field_homomorphism μ σ →
  ∃ P : Measure galois_descent_twist, P.map (fun τ a => τ a) = μ.map fun ω a => σ a ω
def height_axiom_system_complex_height_admissible_measure : Prop := ∀ (A : admissible_data_complex_height_admissible_measure) (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ), x ≠ 0 → Integrable (fun τ : galois_descent_twist => Real.log ‖τ ∘ x‖) A.P ∧ 0 ≤ A.h x ∧
  (∀ c : ℂ, c ≠ 0 → A.h (c • x) = A.h x) ∧ (∀ n : ℕ, A.h (x ^ n) = n * A.h x) ∧ (∀ y : κ' → ℂ, y ≠ 0 → A.h (fun k : κ × κ' => x k.1 * y k.2) = A.h x + A.h y) ∧
  (∀ y : κ' → ℂ, y ≠ 0 → Set.range y ⊆ insert 0 (Set.range x) → A.h y ≤ A.h x) ∧
  (∀ a : Matrix κ' κ ℂ, a.mulVec x ≠ 0 → A.h (a.mulVec x) ≤ A.h (fun k : κ' × κ => a k.1 k.2) + A.h x + Real.log (Fintype.card κ)) ∧
  (∀ k, x k ≠ 0 → ∫ τ : galois_descent_twist, (Real.log ‖τ ∘ x‖ - Real.log ‖τ (x k)‖) ∂A.P ≤ A.h x ∧ A.h x ≤ ∑ j, A.h ![x k, x j]) ∧
  ∀ R : ℝ, (∀ k, IsIntegral ℤ (x k) ∧ ∀ τ : galois_descent_twist, ‖τ (x k)‖ ≤ R) → A.h x ≤ Real.log R
def rule_entry {F I : Type} [Field F] (v : I → AbsoluteValue F ℝ) : Prop := (∀ i, IsNonarchimedean (v i)) ∧ ∀ a ≠ 0, {i | v i a ≠ 1}.Finite
def not_implies_x : Prop := ∀ (B F : Type) [Field F] [Algebra (MvPolynomial B ℤ) F] [IsFractionRing (MvPolynomial B ℤ) F] (m : MvPolynomial B ℤ → ℝ),
  (∀ P Q, P ≠ 0 → Q ≠ 0 → m (P * Q) = m P + m Q) → (∀ P ≠ 0, 0 ≤ m P + ∑ᶠ b, (P.degreeOf b : ℝ)) → ∃ (I : Type) (v : I → AbsoluteValue F ℝ), rule_entry v ∧
    ∀ P ≠ 0, ∑ᶠ i, Real.log (v i (algebraMap _ F P)) = - m P ∧ ∀ Q, IsRelPrime P Q →
      ∑ᶠ i, Real.log (max (v i (algebraMap _ F P)) (v i (algebraMap _ F Q))) = ∑ᶠ b, (max (P.degreeOf b) (Q.degreeOf b) : ℕ)
structure Base where
  F : IntermediateField ℚ ℂ
  alg : Algebra.IsAlgebraic F ℂ
  rat : ∀ a ∈ F, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ ℂ)
  I : Type
  v : I → AbsoluteValue F ℝ
  index_to_variable : rule_entry v
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  normalized_squared_norm : IsProbabilityMeasure μ
  σ : F → Ω → ℂ
  hom : measurable_field_homomorphism μ σ
  pf : ∀ a ≠ 0, Integrable (fun ω => Real.log ‖σ a ω‖) μ ∧ ∑ᶠ i, Real.log (v i a) + ∫ ω, Real.log ‖σ a ω‖ ∂μ = 0
  alg_closed_filtration_parametrization : ∀ (c : Finset ℂ) (B : ℝ), {a : F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) (a : ℂ) ∧
    ∑ᶠ i, Real.log (max 1 (v i a)) + ∫ ω, Real.log (max 1 ‖σ a ω‖) ∂μ ≤ B}.Finite
attribute [instance] Base.ms
def algebraic_independence_quotient_vars : Prop := ∀ (B : Type) (t : B → ℂ) (S : Set B) (P Q : MvPolynomial B ℤ), AlgebraicIndependent ℚ t → P ≠ 0 → IsRelPrime P Q →
  IsAlgebraic (IntermediateField.adjoin ℚ (t '' S)) (aeval t Q / aeval t P) → ↑P.vars ⊆ S ∧ ↑Q.vars ⊆ S
def base_exists_for_all_c_complex_height_admissible_measure : Prop := evaluation_subspace → not_implies_x → algebraic_independence_quotient_vars → Nonempty Base
def galois_invariant_measure_exists : Prop := ∀ (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], ∃ ν : Measure galois_descent_twist, IsProbabilityMeasure ν ∧ (∀ a ∈ F, ∀ᵐ g ∂ν, g a = a) ∧
  (∀ g : ℂ ≃ₐ[F] ℂ, ν.map g.toRingEquiv.trans = ν) ∧ ∀ (a : ℂ) (f : ℂ → ℝ), ∫ g, f (g a) ∂ν = (((minpoly F a).aroots ℂ).map f).sum / (minpoly F a).natDegree
def height_on_submodules_conditional : Prop := nonarchimedean_extension_exists → galois_invariant_measure_exists → ∀ b : Base, ∃ H : Submodule ℤ ℂ → ℝ, (∀ M N, M ≠ ⊥ → N.FG → (M ≤ N → H M ≤ H N) ∧ (N ≠ ⊥ → M.FG → H (M * N) = H M + H N)) ∧
  (∀ (g : ℂ ≃ₐ[b.F] ℂ) (S : Set ℂ), S.Finite → H (.span ℤ (g '' S)) = H (.span ℤ S)) ∧
  (∀ a ≠ 0, H (.span ℤ {a}) = (∑ᶠ i, Real.log (b.v i ((minpoly b.F a).coeff 0))) / (minpoly b.F a).natDegree) ∧
  ∀ a : b.F, H (.span ℤ {1, (a : ℂ)}) = ∑ᶠ i, Real.log (max 1 (b.v i a))
def galois_invariant_measure_compatible_conditional : Prop := measurable_homomorphism_extension_exists → pushforward_measure_on_galois_exists → galois_invariant_measure_exists → ∀ b : Base, ∃ P : Measure galois_descent_twist, IsProbabilityMeasure P ∧ (∀ g : ℂ ≃ₐ[b.F] ℂ, P.map g.toRingEquiv.trans = P) ∧
  (∀ a : b.F, P.map (fun τ => τ a) = b.μ.map (b.σ a)) ∧ ∀ a, Integrable (fun τ : galois_descent_twist => Real.log ‖τ a‖) P
def bounded_set_by_valuation : Prop := height_axiom_system_complex_height_admissible_measure → ∀ (A : admissible_data_complex_height_admissible_measure) (K : Type) [Field K] [NumberField K] (j : K →+* ℂ), (∀ j' : K →+* ℂ, ∃ g : galois_descent_twist, g ∘ j = j' ∧ A.P.map g.trans = A.P) →
  ∀ n (x : Fin n → K), x ≠ 0 → A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def height_finiteness_conditional : Prop := height_axiom_system_complex_height_admissible_measure → ∀ (A : admissible_data_complex_height_admissible_measure) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], (∀ (g : ℂ ≃ₐ[F] ℂ) a, A.h ![1, g a] = A.h ![1, a]) →
  (∀ (c : Finset ℂ) (B : ℝ), {a ∈ F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) a ∧ A.h ![1, a] ≤ B}.Finite) → A.valuation_filtration
def height_realization_exists : Prop := ∃ A : mass_structure, ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) n (x : Fin n → K), x ≠ 0 →
  A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def chain_of_hypotheses : Prop := Nonempty Base → nonarchimedean_extension_exists → measurable_homomorphism_extension_exists → pushforward_measure_on_galois_exists → galois_invariant_measure_exists → height_axiom_system_complex_height_admissible_measure → height_on_submodules_conditional → galois_invariant_measure_compatible_conditional → bounded_set_by_valuation → height_finiteness_conditional → height_realization_exists
def exists_compatible_transform : Prop := ∀ (A : mass_structure) (τ : galois_descent_twist), ∃ A' : mass_structure, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), A'.h (τ ∘ x) = A.h x

def filter_map_eval_ratio : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a : κ → place_type_measure_minkowski_constructions ι) (g : place_type_measure_minkowski_constructions ι), aeval y g ≠ 0 →
  (gen (reduction_valuation_roth.witt_ideal ℂ y)).NeBot ∧ Filter.map (fun x => (eval x g)⁻¹ • ev a x) (gen (reduction_valuation_roth.witt_ideal ℂ y)) = gen (reduction_valuation_roth.witt_ideal ℂ fun k => aeval y (a k) / aeval y g)
def height_reduction_statement : Prop := universal_property_quantifier_complex_height_admissible_measure fun ι _ p r => (∀ B L M : index_type_sum_product p, (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M))) ∧
  ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → place_type_measure_minkowski_constructions ι), reduction_valuation_roth.witt_ideal ℂ y = p → (∃ k, s k ∉ p) →
    (growth_param_conditions p s ↔ reduction_valuation_roth.trace_and_rank_formula ℂ (reduction_valuation_roth.quotient_set_of_family fun k => aeval y (s k)) = r) ∧ (growth_param_conditions p s → ∀ B : index_type_sum_product p, B.FG → ∃ m, Sub B (span_of_images p s ^ (m + 1))) ∧
    ∀ n (s' : Fin n → place_type_measure_minkowski_constructions ι) (j : ℕ), growth_param_conditions p s' → reduction_valuation_roth.trace_and_rank_formula ℂ (reduction_valuation_roth.quotient_set_of_family fun k => aeval y (s k)) = j → ∃ c > (0 : ℝ), ∀ b δ : ℕ, asymptotic_growth_condition (span_of_images p s' * span_of_images p s ^ b) r δ → c * b ^ j ≤ δ
def perturbation_valuation_bound_complex_height_admissible_measure : Prop := universal_property_quantifier_complex_height_admissible_measure fun ι _ p r => ∀ (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι) (a : Fin (r + 1) → κ → ℂ), (∃ k, s k ∉ p) →
  ∃ ζ : Fin (r + 1) → κ → ℂ, (∀ i k, IsOfFinOrder (ζ i k)) ∧ ∃ n, span_of_images p s ^ (n + 1) ≤ (span_of_images p fun i => ∑ k, (a i k + ζ i k) • s k) * span_of_images p s ^ n
def graded_algebra_growth_property : Prop := universal_property_quantifier_complex_height_admissible_measure fun ι _ p r => (∀ (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι), growth_param_conditions p s → ∃ δ, asymptotic_growth_condition (span_of_images p s) r δ) ∧ ∀ (L L' : index_type_sum_product p) δ, L.FG → L'.FG →
  asymptotic_growth_condition L r δ → (∀ a > 0, asymptotic_growth_condition (L ^ a) r (a ^ r * δ)) ∧ (Sub L L' → Sub L' L → asymptotic_growth_condition L' r δ) ∧ ∀ δ', asymptotic_growth_condition L' r δ' → Sub L L' → δ ≤ δ'
def algebraic_closure_and_counting : Prop := universal_property_quantifier_complex_height_admissible_measure fun ι _ p r => ∀ (q : Fin (r + 1) → place_type_measure_minkowski_constructions ι) δ, growth_param_conditions p q → asymptotic_growth_condition (span_of_images p q) r δ →
  (∀ g ∉ p, ∃ w : place_type_measure_minkowski_constructions (Fin r), w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → ∃ σ : Fin δ → (Fin r → ℂ) → ι → ℂ, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = zero_set_of_polynomials p q t' ∧ ∀ j, eval (σ j t') g ≠ 0) ∧ ∀ ν c, reduction_structure_residue_map_module_structure ν c → ∃! m, measure_factorization p q ν δ m
def ring_homomorphism_invariance_complex_height_admissible_measure : Prop := universal_property_quantifier_complex_height_admissible_measure fun ι _ p r => ∀ τ, tree_node_tree_pullback_submodule (map_ideal_by_equiv τ p) r ∧ (∀ g : place_type_measure_minkowski_constructions ι, map (τ : ℂ →+* ℂ) g ∈ map_ideal_by_equiv τ p ↔ g ∈ p) ∧ ideal_zero_set_complex_height_admissible_measure (map_ideal_by_equiv τ p) = (τ ∘ ·) '' ideal_zero_set_complex_height_admissible_measure p ∧
  ∀ (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι) δ, (growth_param_conditions p s → growth_param_conditions (map_ideal_by_equiv τ p) (predicate_closed_under_iterate τ s)) ∧ (asymptotic_growth_condition (span_of_images p s) r δ → asymptotic_growth_condition (span_of_images (map_ideal_by_equiv τ p) (predicate_closed_under_iterate τ s)) r δ)
def iterated_comap_periodicity : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → place_type_measure_minkowski_constructions ι) (p I : Ideal (place_type_measure_minkowski_constructions ι)), p.IsPrime → I.IsPrime →
  (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ F))^[a + b * j] p = I) → ∀ g ∉ I, zero_density {n | g ∈ (Ideal.comap (bind₁ F))^[n] p}

def number_theoretic_transfer : Prop := ∀ (A : mass_structure) (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (place_type_measure_minkowski_constructions ι)) (b : κ → place_type_measure_minkowski_constructions ι) (s : κ' → place_type_measure_minkowski_constructions ι), p.IsPrime → (∃ k, b k ∉ p) →
  Sub (span_of_images p b) (span_of_images p s) → ∃ c, ∀ᶠ y in gen p, A.h (ev b y) ≤ A.h (ev s y) + c
def dynamical_system_approximation : Prop := ∀ d (C : homogeneous_dynamical_system d), 2 ≤ d → (∀ A : mass_structure, ∃ c, ∀ x ∈ ideal_zero_set_complex_height_admissible_measure C.J, x ≠ 0 → (∀ l, |A.h ((ev C.F)^[l] x) - d ^ l * normalized_iterate_limit A C x| ≤ c) ∧
    (normalized_iterate_limit A C x = 0 ↔ C.extended_structure_with_deg_bound x)) ∧ (∃ c, ∀ x ∈ ideal_zero_set_complex_height_admissible_measure C.J, x ≠ 0 → ∀ l, |Real.log ‖(ev C.F)^[l] x‖ - d ^ l * A_is_normal C.F d x| ≤ c) ∧
  ∀ (ι : Type) (p : Ideal (place_type_measure_minkowski_constructions ι)) (s : C.κ → place_type_measure_minkowski_constructions ι), p.IsPrime → Set.MapsTo (ev s) (ideal_zero_set_complex_height_admissible_measure p) (ideal_zero_set_complex_height_admissible_measure C.J) → Finite ι →
    Sub (span_of_images p s ^ d) (span_of_images p fun k => bind₁ s (C.F k))
def determinant_sum_bound_transcendence_bounded_freeness : Prop := ∀ r, ∃ c > (0 : ℝ), ∀ (A : mass_structure) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (place_type_measure_minkowski_constructions ι)) (s : κ → place_type_measure_minkowski_constructions ι) (l : Fin 2 → place_type_measure_minkowski_constructions ι) (u v : ℕ) (η H : ℝ),
  tree_node_tree_pullback_submodule p r → growth_param_conditions p s → l 0 ∉ p → 0 < u → 0 < v → Sub (span_of_images p l ^ v) (span_of_images p s ^ u) → (∃ᶠ x in gen p, A.h (ev s x) ≤ η ∧ A.h (ev l x) ≤ H) →
    ∀ δ > 0, ∀ᶠ y in gen p, A.h (ev l y) ≤ 3 * H + c * u / v * (η + A.h (ev s y)) + δ
def block_matrix_determinant_bound_complex_height_admissible_measure : Prop := ∀ (ρ k : ℕ) (M₁ M₂ M₃ M₄ : Matrix (Fin ρ) (Fin ρ) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 → (Matrix.fromBlocks M₁ M₂ M₃ M₄).rank ≤ ρ + k →
  ‖M₁.det * M₄.det‖ * ε ^ k ≤ 4 ^ ρ * (2 * ρ).factorial * ∏ i, max (ε * ‖fun j => M₁ i j‖) ‖fun j => M₂ i j‖ * max ‖fun j => M₃ i j‖ ‖fun j => M₄ i j‖
def approximation_property_valuation_height_framework : Prop := ∀ (ι : Type) (p : Ideal (place_type_measure_minkowski_constructions ι)) (ρ k J : ℕ) (β : Fin ρ → place_type_measure_minkowski_constructions ι) (ψ : test_data ι) (x y : Fin ρ → ι → ℂ) (τ : galois_descent_twist),
  (∀ i, x i ∈ ideal_zero_set_complex_height_admissible_measure p ∧ y i ∈ ideal_zero_set_complex_height_admissible_measure p ∧ ev (Sum.elim ψ.a ψ.b) (x i) ≠ 0 ∧ ev (Sum.elim ψ.a ψ.b) (y i) ≠ 0) →
  Module.finrank ℂ ↥(span_of_images p (Sum.elim ψ.a ψ.b) ^ J * span_of_images p β) ≤ ρ + k → let D := fun x : Fin ρ → ι → ℂ => (Matrix.of fun i => ev β (x i)).det
  D x ≠ 0 → D y ≠ 0 → let ideal_subset_vanishing_set := fun x : Fin ρ → ι → ℂ => ∑ i, Real.log ‖τ ∘ ev β (x i)‖ - Real.log ‖τ (D x)‖
    J * ∑ i, (ψ.at τ (τ ∘ x i) - ψ.at τ (τ ∘ y i)) ≤ k * J * ψ.t + ideal_subset_vanishing_set x + ideal_subset_vanishing_set y + ρ * (8 * ψ.n + 2 + 2 * Real.log (2 * ρ))
def multichannel_integral_bound : Prop := universal_property_quantifier_complex_height_admissible_measure fun ι _ p r => ∀ (A : mass_structure) (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι) n (ψ : Fin n → test_data ι) (u v : Fin n → ℕ) (ε : Fin n → ℝ) (B δ : ℝ), growth_param_conditions p s → 0 < δ →
  (∀ i, 0 < u i ∧ 0 < v i ∧ ε i ∈ Set.Ioc (0 : ℝ) 1 ∧ Sub (span_of_images p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (span_of_images p s ^ u i)) →
  ∃ (ρ : ℕ) (β : Fin ρ → place_type_measure_minkowski_constructions ι) (g : place_type_measure_minkowski_constructions ι), g ∉ p ∧ (∀ a : Fin ρ → ℂ, ∑ i, a i • β i ∈ p → a = 0) ∧ ∀ (χ : Fin n → galois_descent_twist → ℝ) (S : Fin 2 → Set (ι → ℂ)),
    (∀ i, Measurable (χ i)) → (∀ τ, ∑ i, |χ i τ| * u i / (v i * ε i) ≤ 1) → (∀ k, (∀ x ∈ S k, x ∈ ideal_zero_set_complex_height_admissible_measure p ∧ eval x g ≠ 0 ∧ A.h (ev s x) ≤ B) ∧
      ∀ a : Fin ρ → ℂ, (∀ x ∈ S k, eval x (∑ i, a i • β i) = 0) → a = 0) → ∃ x ∈ S 0, ∃ y ∈ S 1,
      ∑ i, ∫ τ, (χ i τ * ((ψ i).at τ (τ ∘ x) - (ψ i).at τ (τ ∘ y)) - |χ i τ| * (2 ^ r * ε i * (ψ i).t)) ∂A.P ≤ A.h (ev s x) + A.h (ev s y) + δ
def property_closed_under_supremum : Prop := universal_property_quantifier_complex_height_admissible_measure fun ι _ p r => ∀ (A : mass_structure) (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι) η η' m m' (ψ : ℕ → test_data ι) (u v : ℕ → ℕ), growth_param_conditions p s →
  lower_bound_eventually A p s η m → lower_bound_eventually A p s η' m' → (∀ i, 0 < u i ∧ 0 < v i ∧ Sub (span_of_images p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (span_of_images p s ^ u i)) →
    ∃ D : galois_descent_twist → ℝ, Integrable D A.P ∧ 0 ≤ D ∧ ∫ τ, D τ ∂A.P ≤ η + η' ∧ ∀ᵐ τ ∂A.P, ∀ i, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |∫ z, (ψ i).at τ z ∂m τ - ∫ z, (ψ i).at τ z ∂m' τ| ≤ 2 ^ r * ε * (ψ i).t + u i / v i * D τ / ε
def inductive_height_bound_property : Prop := universal_property_quantifier_complex_height_admissible_measure fun ι _ p r => ∀ (A : mass_structure) (κ : Type) [Fintype κ] (s : κ → place_type_measure_minkowski_constructions ι) (q : Fin (r + 1) → place_type_measure_minkowski_constructions ι) δ ν c (α β : ℝ) (m : character_to_measure_map ι), growth_param_conditions p q →
  asymptotic_growth_condition (span_of_images p q) r δ → reduction_structure_residue_map_module_structure ν c → 0 ≤ β → (∃ k, s k ∉ p) → (∀ τ, measure_factorization (map_ideal_by_equiv τ p) (predicate_closed_under_iterate τ q) ν δ (m τ)) →
    (∀ᶠ y in gen p, A.h (ev s y) ≤ α + β * A.h (ev q y)) → lower_bound_eventually A p s (α + β * c) m
def lower_tail_sup {ι : Type} [Fintype ι] (a : Option ι → GaussianInt) (b : ℕ) (t : NNRat) (z : ι → ℂ) : ℝ :=
  let f := ‖(a none : ℂ) + ∑ i, (a (some i) : ℂ) * z i‖; Real.log (max f (b + 1)) - Real.log (max (Real.exp (-t) * f) (b + 1))
def measure_determination_and_compactness : Prop := ∀ (ι : Type) [Fintype ι], (∀ m m' : ProbabilityMeasure (ι → ℂ), 
    (∀ a b t, ∫ z, lower_tail_sup a b t z ∂(m : Measure (ι → ℂ)) = ∫ z, lower_tail_sup a b t z ∂(m' : Measure (ι → ℂ))) → m = m') ∧
  ∀ (m : ℕ → ProbabilityMeasure (ι → ℂ)) (Λ : (Option ι → GaussianInt) → ℕ → NNRat → ℝ),
    (∀ a b t, Tendsto (fun n => ∫ z, lower_tail_sup a b t z ∂(m n : Measure (ι → ℂ))) atTop (𝓝 (Λ a b t))) →
    (∀ a, Tendsto (Λ a · 1) atTop (𝓝 0)) → ∃ m', Tendsto m atTop (𝓝 m')
def lattice_point_counting_bound_complex_height_admissible_measure : Prop := ∀ r n (D : Set (Fin r → ℂ)), IsCompact D → ∃ c : ℝ, ∀ (γ : (Fin r → ℂ) → Fin n → ℂ) (L : NNReal) (Q : ℕ), 1 ≤ L → 0 < Q → LipschitzOnWith L γ D →
  (∀ z ∈ D, ‖γ z‖ = 1) → ({a : Fin (r + 1) → Fin n → Fin Q × Fin Q | ∃ z ∈ D, ‖fun i => ∑ k, (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) * γ z k‖ < 1 / 4}.ncard : ℝ)
    * Q ^ 2 ≤ c * L ^ (2 * r) * Q ^ (2 * n * (r + 1))

end analytic_box_measure_dynamics.A
