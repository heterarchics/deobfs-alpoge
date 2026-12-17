import Proofs.height_bound_nullstellensatz
set_option autoImplicit false

namespace parametrization_bound_main_framework.P
end parametrization_bound_main_framework.P
namespace effective_nullstellensatz_2.P
open parametrization_bound_main_framework parametrization_bound_main_framework.P
variable [height_bound_class]
open MvPolynomial IntermediateField reduction_valuation_roth E291425 Matrix transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure
open Fintype (card)
noncomputable section
def weighted_homogeneous_sum_height_bounds {A : Type} [CommRing A] {M e : ℕ} (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) : A :=
  ∑ μ, c μ * if ∑ l, (μ l : ℕ) = e then ∏ l, x l ^ (μ l : ℕ) else 0
variable {M κ δ k j G : ℕ} {U : ℝ} {D : diagonal_structure M κ δ} (R : main_construction_height_bound_dynamical_systems D k j G U)
def succ_from_bound {A : Type} [CommRing A] {m : ℕ} (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o : Option (Fin R.s) × (Fin m → Fin (M + 1))) : A :=
  o.1.elim 1 (v ∘ .inl) ^ ((R.s + 1) * δ ^ ν) * ∏ i, (fun x l => weighted_homogeneous_sum_height_bounds (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) (o.2 i) ^ w
def index_reindexing_map (m : ℕ) : Fin R.q ⊕ Fin m × Fin κ → Fin R.s ⊕ Fin m × Fin (M + 1) := Sum.map R.S fun p => (p.1, R.e p.2.succ)
structure generic_point_structure (m g₁ g : ℕ) where
  L : Type
  [subfield_gen : Field L]
  [cl : IsAlgClosed L]
  [main_product_construction : CharZero L]
  v : Fin R.s ⊕ Fin m × Fin (M + 1) → L
  n : ℕ
  derivation_structure_standard_etale_charts : Fin (n + 1) → Derivation ℚ L L
  S : Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ
  main_result_3_2 : dual_transcendence_basis_transcendence_bounded_freeness ℚ derivation_structure_standard_etale_charts (v ∘ index_reindexing_map R m ∘ S)
  fg_implies_finite_span : B.smooth_nonvanishing_theta_structure g (v ∘ index_reindexing_map R m ∘ S) v
  spec : ∀ z : Fin m → affine_space_over_algebraic_closure_polynomial_degree_height_tower M, (∀ i, D.I ≤ witt_ideal dual_algebraic_closure_Q (z i) ∧ z i (R.e 0) = 1 ∧ eval (z i) R.Δ ≠ 0) →
    zero_preserving_map v (Sum.elim (fun i => (R.b i : dual_algebraic_closure_Q)) z.uncurry)
  E : ℕ
  (r w : Fin 2 → ℕ)
  le : E + r 0 + r 1 ≤ g₁
  pos : 0 < r 0
  tower_bound_170 : ∀ a, w a ≤ (M + 1) * (R.t + δ + 3)
  c : ∀ a, Fin (r a) → (Fin (M + 1) → Fin (E + 1 + a + 1)) → MvPolynomial (Fin R.s) ℚ
  P : ∀ a, Fin (r a) → Fin m → L
  hP : ∀ a l i, P a l i = weighted_homogeneous_sum_height_bounds (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l))
  i₀ : Fin m
  if_then_pick : Fin (r 1) → Fin (M + 1) × Fin (r 0)
  generic_point_eq : ∀ l, P 1 l i₀ = v (.inr (i₀, (if_then_pick l).1)) * P 0 (if_then_pick l).2 i₀
  d : Fin (M + 1) × Fin (r 0) → Option (Fin (r 1)) → MvPolynomial (Fin R.s) ℚ
  hd : ∀ u, aeval (v ∘ .inl) (d u none) ≠ 0 ∧ aeval (v ∘ .inl) (d u none) * (v (.inr (i₀, u.1)) * P 0 u.2 i₀) =
    ∑ l, aeval (v ∘ .inl) (d u (some l)) * P 1 l i₀
  em : ∀ a, Fin (r a) → Fin m
  ind : ∀ a, (of fun i l => P a l (em a i)).det ≠ 0
  C : ∀ a, (Fin m → Fin (r a)) → (Fin m → Fin (r a)) → MvPolynomial (Fin R.s) ℚ
  det : ∀ a, (of fun J J' => aeval (v ∘ .inl) (C a J J')).det ≠ 0
  p : Option (Σ a, Fin m → Fin (r a)) → MvPolynomial (Fin R.s ⊕ Fin m × Fin (M + 1)) ℚ
  ne : ∀ o, aeval v (p o) ≠ 0
  prop : ∀ a J J', aeval v (p (some ⟨a, J⟩)) * ∑ T, aeval (v ∘ .inl) (C a J' T) * ∏ i, P a (T i) i =
    aeval v (p (some ⟨a, J'⟩)) * ∑ T, aeval (v ∘ .inl) (C a J T) * ∏ i, P a (T i) i
  deg : (∀ a l μ, (c a l μ).totalDegree ≤ g) ∧ (∀ u o, (d u o).totalDegree ≤ g) ∧ (∀ a J J', (C a J J').totalDegree ≤ g) ∧
    ∀ o, (p o).totalDegree ≤ g
  reg : ∀ a J, is_regular_at_valuation_homogeneous_polynomials_3 derivation_structure_standard_etale_charts (aeval v (p (some ⟨a, J⟩)) / aeval v (p none)) (δ ^ m) (value_group_of_family · (succ_from_bound R (w a) m v))
attribute [instance] generic_point_structure.subfield_gen generic_point_structure.cl generic_point_structure.main_product_construction
def gt_implies_trivial_gt (e l : ℕ) (x : Fin l → affine_space_over_algebraic_closure_polynomial_degree_height_tower M) : Prop := ∃ (c : Fin l → dual_algebraic_closure_Q) (z : Fin l → Fin (M + 1) → carrier_type), (∀ i, c i ≠ 0 ∧
  (x i = c i • fun l => (z i l : dual_algebraic_closure_Q)) ∧ (fun l => (z i l : dual_algebraic_closure_Q)) ∈ D.P e ∧ z i (R.e 0) = 1 ∧ eval (fun l => (z i l : dual_algebraic_closure_Q)) R.Δ ≠ 0) ∧
    ¬ has_small_degree_annihilator e (Sum.elim R.b z.uncurry ∘ index_reindexing_map R l)
def universal_quantifier_wrapper_height_bounds (P : ∀ {M κ δ k j G : ℕ} {U : ℝ} {D : diagonal_structure M κ δ}, main_construction_height_bound_dynamical_systems D k j G U → Prop) : Prop :=
  ∀ M κ δ k j G U (D : diagonal_structure M κ δ) (R : main_construction_height_bound_dynamical_systems D k j G U), M + δ ≤ k → k ≤ j → P R
def main_property_g (g : ℕ) : Prop := ∃ (A : auxiliary_data_transcendence_bounded_freeness R.I) (w : Fin 2 → ℕ), A.e + A.r 0 + A.r 1 ≤ g ∧ (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧
  (∀ a l α, ∃ p : MvPolynomial (Fin R.s) ℚ, p.totalDegree ≤ g ∧ (A.P a l).coeff α = aeval R.β p) ∧ (∀ l, ∃ i l', A.P 1 l = X i * A.P 0 l') ∧
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) R.Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L]
    [CharZero L] n derivation_structure_standard_etale_charts (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), dual_transcendence_basis_transcendence_bounded_freeness ℚ derivation_structure_standard_etale_charts y → period_lift_condition R.I κ x →
    (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      is_regular_at_valuation_homogeneous_polynomials_3 derivation_structure_standard_etale_charts (η * (C.map (algebraMap R.Ω L) *ᵥ to_function (A.P a) x) J) (δ ^ ν) (value_group_of_family · (succ_from_bound R (w a) ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
def property_holds_for_degree : Prop := universal_quantifier_wrapper_height_bounds fun {_ _ _ _ j _ _ _} R => main_property_g R (T 50 j)
def property_extension : Prop := universal_quantifier_wrapper_height_bounds fun {_ _ _ _ j _ _ _} R => ∀ m, T 50 j ≤ m → main_property_g R (T 50 j) → Nonempty (generic_point_structure R m (T 50 j) (T (9 * m + 120) m))
def inductive_step_property_height_bounds : Prop := universal_quantifier_wrapper_height_bounds fun {M _ _ k _ G _ D} R => ∀ e ≤ G, gt_implies_trivial_gt R e 0 Fin.elim0 ∧ ∀ l x, gt_implies_trivial_gt R e l x →
  ∃ H, D.exists_nonvanishing_homogeneous (T 14 (e + k + (l + 1) * M)) H ∧ ∀ z ∈ D.P e, eval z H ≠ 0 → gt_implies_trivial_gt R e (l + 1) (Fin.snoc x z)
def main_theorem_statement_height_bounds : Prop := ∀ (L κ B₀ A₁ A₂ ι 𝒜 τ : Type) (ρ : 𝒜 → Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype B₀] [Fintype A₁]
  [Fintype A₂] [Finite ι] [Fintype 𝒜] [Fintype τ] [∀ a, Fintype (ρ a)] (n g e : ℕ) D (w : B₀ ⊕ κ → L) (S : Fin (n + 1) → B₀ ⊕ κ)
  (π₁ : A₁ → MvPolynomial B₀ ℚ) (π₂ : A₂ → MvPolynomial (B₀ ⊕ κ) ℚ) (F : Option ι → MvPolynomial ((B₀ ⊕ κ) ⊕ A₁ ⊕ A₂) ℤ)
  (p : ∀ a, ρ a → A₂) (q : A₂) (s : 𝒜 → τ → MvPolynomial (B₀ ⊕ κ) ℤ) (b : B₀ → carrier_type), Module.finrank ℚ carrier_type + height_chain_conjectures.log_discriminant_height_chain_conjectures carrier_type ≤ height_bound_class.ω → dual_transcendence_basis_transcendence_bounded_freeness ℚ D (w ∘ S) → B.smooth_nonvanishing_theta_structure g (w ∘ S) w →
  card A₁ + card A₂ + e + ∑ a, (card (ρ a) + card τ) ≤ g → 0 < e → (∀ a, (π₁ a).totalDegree ≤ g) → (∀ a, (π₂ a).totalDegree ≤ g) →
  (∀ a, bounded_height_number_field_conditions g (F a)) → (∀ a i, bounded_height_number_field_conditions g (s a i)) →
  (∀ a, aeval (Sum.elim w (Sum.elim (fun a => aeval (w ∘ .inl) (π₁ a)) fun a => aeval w (π₂ a))) (F a) = 0 ↔ a ≠ none) → aeval w (π₂ q) ≠ 0 →
  (∀ a i, is_regular_at_valuation_homogeneous_polynomials_3 D (aeval w (π₂ (p a i)) / aeval w (π₂ q)) e (value_group_of_family · fun k => aeval w (s a k))) →
  ∃ (c : A₁ → dual_algebraic_closure_Q) (φ : (κ → carrier_type) → A₂ → dual_algebraic_closure_Q), ∀ (x : κ → carrier_type) (u : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → dual_algebraic_closure_Q),
    u = Sum.elim (fun l => ((Sum.elim b x l : carrier_type) : dual_algebraic_closure_Q)) (Sum.elim c (φ x)) → zero_preserving_map w (u ∘ .inl) → (∀ a, aeval u (F (some a)) = 0) ∧
      ∀ H : ℝ, 1 ≤ H → ¬ has_small_degree_annihilator (W (T 9 g)) (Sum.elim b x ∘ S) → (∀ l, weighted_sum_sieve_parameters_and_approximation ![1, u (.inl l)] ≤ H) → aeval u (F none) ≠ 0 ∧ ∀ a,
        (∀ O : ValuationSubring carrier_type, (∀ l, b l ∈ O) → ∃ ξ : MvPolynomial (B₀ ⊕ κ) ℤ,
          value_group_of_family O (fun k => aeval (Sum.elim b x) (s a k)) = O.valuation (aeval (Sum.elim b x) ξ) ^ e) →
        e * weighted_sum_sieve_parameters_and_approximation (φ x ∘ p a) ≤ weighted_sum_sieve_parameters_and_approximation (fun k => aeval (u ∘ .inl) (s a k)) + e * ((card B₀ + 1) * H + (W (T 9 g) : ℕ) * height_bound_class.ω)
def chain_to_matrix_bound : Prop := property_holds_for_degree → property_extension → inductive_step_property_height_bounds → main_theorem_statement_height_bounds → matrix_bound_from_data

end
end effective_nullstellensatz_2.P
