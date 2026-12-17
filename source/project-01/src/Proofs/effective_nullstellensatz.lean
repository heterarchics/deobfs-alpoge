import Proofs.effective_nullstellensatz_bound
import Proofs.good_valuation_transfer
import Proofs.effective_nullstellensatz_conjectures

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module derivation_frame_existence derivation_frame_existence.primcodable_structure ideal_saturation_main_theorems.E ideal_saturation_main_theorems.B IntermediateField
open Filter hiding map

namespace ideal_saturation_main_theorems.C

section evaluation_continuity_factorization
variable {N p : ℕ} {L J ι : Type} [Field L] [Fintype J] [Fintype ι]

def prime_ideal_property (k : ℕ) (G : J → exponential_map_posdef N L) : Prop := (∃ x, valuation_ring_structure G x) ∧ ∀ a b : exponential_map_posdef N L, a.totalDegree ≤ k → b.totalDegree ≤ k →
  (∀ x, valuation_ring_structure G x → eval x (a * b) = 0) → (∀ x, valuation_ring_structure G x → eval x a = 0) ∨ ∀ x, valuation_ring_structure G x → eval x b = 0

def lift_concat (n m e : ℕ) (G : J → exponential_map_posdef N L) (h : Fin N × (Fin (N - (n + 1)) → J) → exponential_map_posdef N L)
    (u u' : Fin N × (Fin (N - (n + 1)) → J)) (κ : Fin (N - (n + 1)) → Fin N) : exponential_map_posdef N L :=
  X u'.1 ^ (e + m * (n + 1)) * h u * det_update_col_def G u'.2 κ ^ m -
      X u.1 ^ (e + m * (n + 1)) * h u' * det_update_col_def G u.2 κ ^ m

def linear_independence_condition_effective_nullstellensatz_framework (n d m e : ℕ) (G : J → exponential_map_posdef N L) : Prop := ∃ h : Fin (n + 1) → Fin N × (Fin (N - (n + 1)) → J) → exponential_map_posdef N L,
  (∀ i u, (h i u).IsHomogeneous (e + m * ((N - (n + 1)) * (d - 1))) ∧
    ∀ u' κ x, valuation_ring_structure G x → eval x (lift_concat n m e G (h i) u u' κ) = 0) ∧ ∃ (x : Fin N → L) (u : _) (w : Fin n → Fin N → L),
    valuation_ring_structure G x ∧ (∀ a j, ∑ i, eval x (pderiv i (G j)) * w a i = 0) ∧ ∀ c : Fin (n + 1) → L, ∑ i, c i * eval x (h i u) = 0 →
      (∀ a, ∑ i, c i * ∑ j, eval x (pderiv j (h i u)) * w a j = 0) → c = 0

def valuation_membership_condition_effective_nullstellensatz_framework (Z : Set L) (c e : ℕ) (G : J → exponential_map_posdef N L) : Prop := (∀ j, closure_under_ops_analytic_closure_operations Z e (G j)) ∧ ∀ l, divisibility_condition_construction_data Z e (extended_generator_family c G) (X l ^ e)

def stab_sup_pi {q m : ℕ} (τ : Fin p → L) (π : (Fin m → Fin p) → L) (Ξ : Fin p × Fin q → L) (t : Fin p → Fin p → L) :
    Option (Fin p) × (Fin m → Fin p) ⊕ Fin p × Fin q → L :=
  Sum.elim (fun u => inv_or_one (u.1.elim 1 τ * rel_prod_x π (t ∘ u.2))) fun u => inv_or_one (Ξ u)

def is_quasi_polarizable_by (k : ℕ) {q c m : ℕ} (y : ι → L) (τ : Fin p → L) (π : (Fin m → Fin p) → L) (z : Fin q → L)
    (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) : Prop :=
  auxiliary_structure_for_height_bound k (fun _ : Unit => (0 : L)) (fun h => stab_sup_pi τ π (Ξ h) (t h)) (fun _ _ => 0) ∧
    auxiliary_structure_for_height_bound k y (fun h => Sum.elim (stab_sup_pi τ π (Ξ h) (t h)) fun u : Fin p × Fin q ⊕ Fin p × Fin q =>
      cond_one_or_id ![Ξ h (u.elim id id)] (u.elim (fun u => z u.2) fun u => (z u.2)⁻¹))
      fun h => Sum.elim (fun _ => 0) fun u => (Ξ h (u.elim id id))⁻¹

def existence_of_structured_data_effective_nullstellensatz_framework (E k : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ q ≤ k, ∃ c ≤ k, ∃ m ≤ k, ∃ (z : Fin q → L)
  (v : Fin q → Fin p → L) (Ξ : Fin c → Fin p × Fin q → L) (t : Fin c → Fin p → Fin p → L) (π : (Fin m → Fin p) → L),
    primcodable_structure.independent_pair_structure E τ ∧ π ≠ 0 ∧ (∀ I, scaled_val_at_bound k y (π I)) ∧ (∀ a, τ a ≠ 0 ∧ scaled_val_at_bound k y (τ a)) ∧
    (∀ l, z l ≠ 0 ∧ scaled_val_at_bound k y (z l) ∧ primcodable_structure.local_solution_data_group_action_analytic_solution k τ (z l) (v l)) ∧ (∀ h, (∀ u, scaled_val_at_bound k y (Ξ h u)) ∧ ∀ a b, scaled_val_at_bound k y (t h a b) ∧
      ∑ j, t h j a * ∑ l, Ξ h (j, l) * (v l b / z l) = if b = a then 1 else 0) ∧ is_quasi_polarizable_by k y τ π z Ξ t

def nonvanishing_wronskian_condition (n k : ℕ) (G : J → exponential_map_posdef N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ e ≤ k, ∃ (χ : exponential_map_posdef (n + 1) L)
  (a : Option (Fin (n + 1)) → exponential_map_posdef N L) (f : Fin N → exponential_map_posdef (n + 1) L), χ ≠ 0 ∧ closure_under_ops_analytic_closure_operations {s | primcodable_structure.Val k τ s} k χ ∧
    (∀ o, (a o).IsHomogeneous e ∧ closure_under_ops_analytic_closure_operations {s | polynomial_data_structure k y s} k (a o)) ∧ (∀ i, closure_under_ops_analytic_closure_operations {s | polynomial_data_structure k y s} k (f i)) ∧
    (∀ x t, valuation_ring_structure G x → eval x (a none) ≠ 0 → (∀ o, eval x (a (some o)) = eval x (a none) * t o) →
      eval t χ = 0 ∧ ∀ i j, x i * eval t (f j) = x j * eval t (f i)) ∧
    ∃ x t i, valuation_ring_structure G x ∧ eval x (a none) ≠ 0 ∧ (∀ o, eval x (a (some o)) = eval x (a none) * t o) ∧ eval t (f i) ≠ 0

def bounded_degree_extension_effective_nullstellensatz_framework (n c : ℕ) (B : ℝ) [NumberField L] (I : Ideal (exponential_map_posdef N L)) : Prop := ∃ (L' R : Type) (_ : Field L')
  (_ : NumberField L') (_ : Algebra L L') (_ : Field R) (_ : Algebra L' R) (x : Fin N → R) (t : Fin (n + 1) → R)
  (χ : exponential_map_posdef (n + 1) L), finrank ℚ L' ≤ c ∧ bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap L L'))) x ∧
    adjoin L' (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap L L') χ) = 0 ∧ χ.totalDegree ≤ c ∧
      ∀ α, Height.logHeight₁ (χ.coeff α) ≤ B

end evaluation_continuity_factorization

def main_implication_effective_nullstellensatz_framework_2 (D : enriched_data) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, nonvanishing_with_ideal_membership (D.N - (D.n + 1)) D.d e D.G) → prime_ideal_property k D.G → linear_independence_condition_effective_nullstellensatz_framework D.n D.d D.a D.e D.G →
  valuation_membership_condition_effective_nullstellensatz_framework (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, existence_of_structured_data_effective_nullstellensatz_framework E k D.y τ ∧ nonvanishing_wronskian_condition D.n k D.G D.y τ

def frame_valuation_implication (Q : ∀ (N n _d : ℕ) (k R J : Type) [Field k] [Field R] [Algebra k R] [Fintype J] (_ : J → exponential_map_posdef N k)
    (_ : Fin N → R) (_ : Fin n → Derivation k R R), Prop) : Prop := ∀ (N n d : ℕ) (k R J : Type) [Field k] [CharZero k]
  [IsAlgClosed k] [Field R] [Algebra k R] [Fintype J] (G : J → exponential_map_posdef N k) (x : Fin N → R) (y : Fin n → R) D,
    homogeneous_effective_property n d 0 0 G → specializes_from_closed_point G x → derivation_approximation_framework.tangent_space_structure y D → Q N n d k R J G x D

def commuting_rho_condition {N n : ℕ} {k R J : Type} [Field k] [Field R] [Algebra k R] (d : ℕ) (G : J → exponential_map_posdef N k) (x : Fin N → R)
    (D : Fin n → Derivation k R R) (ρ : (Fin (N - (n + 1)) → J) → R) : Prop :=
  (∀ ι ι' κ, ρ ι * aeval x (det_update_col_def G ι' κ) = ρ ι' * aeval x (det_update_col_def G ι κ)) ∧ (∃ ι, ρ ι ≠ 0) ∧ ∀ (m : ℕ) (g : R),
    derivation_approximation_framework.full_data_transcendence_bounded_freeness D m (fun _ => 1) g ↔ ∀ (O : ValuationSubring R) l ι, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      g * (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) ^ m ∈ O

def subadditive_monotone_functional : Prop := frame_valuation_implication fun _ _ d _ _ _ _ _ _ _ G x D => ∃ ρ, commuting_rho_condition d G x D ρ

def galois_descent_statement : Prop := frame_valuation_implication fun _ n d k R _ _ _ _ _ G _ _ => ∀ m e, 0 < m → linear_independence_condition_effective_nullstellensatz_framework n d m e G → GT.transcendence_basis_derivation_property k R

def generation_and_divisibility : Prop := frame_valuation_implication fun N n d k R _ _ _ _ _ G x _ => entropy_axioms_full n d 0 0 (saturation_2 (gen G)) → ∀ (e s : ℕ) (σ : R),
  (∀ l, X l ^ e ∈ gen (extended_generator_family (N - (n + 1)) G)) → (∀ (O : ValuationSubring R) l, Over k O → (∀ j, x j / x l ∈ O) →
    σ / x l ^ s ∈ O) → ∀ l, ∃ h : exponential_map_posdef N k, h.IsHomogeneous (e + s) ∧ aeval x h = x l ^ e * σ

def inductive_step_statement_effective_nullstellensatz_framework : Prop := prime_ideal_containment_set fun σ m => 0 < m ∧ frame_valuation_implication fun N n d k R _ _ _ _ _ G _ _ => n ≤ σ →
  entropy_axioms_full n d 0 0 (saturation_2 (gen G)) → GT.transcendence_basis_derivation_property k R → ∀ e, (∀ l, X l ^ e ∈ gen (extended_generator_family (N - (n + 1)) G)) → linear_independence_condition_effective_nullstellensatz_framework n d m e G

def prime_generation_criterion : Prop := induction_scheme_alg_closed fun _ _ _ _ _ _ G => ∀ c, strong_effective_nullstellensatz_c c G → ((saturation_2 (gen G)).IsPrime ↔ ∀ k, prime_ideal_property k G)

def derivation_valuation_decomposition : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring K, Over ℚ O → integral_condition_over_base ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∃ (q c : ℕ) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K),
      (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ)) ∧
      (∀ h (D : Derivation ℚ K K) a, D (τ a) = ∑ j, t h j a * ∑ l, Ξ h (j, l) * (D (z l) / z l)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → ∃ h, (∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (t h ∘ I) ∈ O) ∧
        ∀ u, Ξ h u ∈ O ∧ ((∀ i, y i ∈ O) → O.valuation (z u.2) = 1 ∨ O.valuation (Ξ h u) < 1)

def eventual_property_via_valuation : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → integral_condition_over_base ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, existence_of_structured_data_effective_nullstellensatz_framework E k y τ

def ring_homomorphism_transfer_property : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), existence_of_structured_data_effective_nullstellensatz_framework E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ existence_of_structured_data_effective_nullstellensatz_framework E k y τ

def bounded_absolute_value_estimate : Prop := prime_ideal_containment_set fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K] (y : Fin T → K)
  (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin h → Fin p × Fin q → K)
  (t : Fin h → Fin p → Fin p → K) (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (r_log_bound : Fin m → Fin q → K)
  (o : Option (Fin p)) (Λ : ℝ), k + p + q + h + m ≤ σ → (∀ l, z l ≠ 0) → is_quasi_polarizable_by k y τ π z Ξ t →
  (∀ s i a, v i a = ∑ j, t s j a * ∑ l, Ξ s (j, l) * r_log_bound i l) → 1 ≤ Λ → (∀ i l, w (r_log_bound i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * rel_prod_x π v) ≤ c * Λ ^ m) ∧ (IsNonarchimedean w →
      w (c * (o.elim 1 τ * rel_prod_x π v)) ≤ Λ ^ m ∧ (w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ b, w b < 1 → w b * Λ ≤ 1) →
        (∀ i l, w (z l) = 1 → w (r_log_bound i l) ≤ 1) → w (o.elim 1 τ * rel_prod_x π v) ≤ 1))

def computable_height_bound_number_field : Prop := ∃ E : ℕ → ℕ, Computable E ∧ prime_ideal_containment_set fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + p + finrank ℚ K ≤ σ → 0 < M → existence_of_structured_data_effective_nullstellensatz_framework (E σ) k y τ → (exists_nonvanishing_homogeneous M fun O => ∀ i, y i ∈ O) →
    ∀ a, Height.logHeight₁ (τ a) ≤ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)

def eventual_homogeneous_form_property : Prop := ∀ (N n d p : ℕ) (ι K R J : Type) [Fintype ι] [Field K] [CharZero K] [Field R] [Fintype J]
  [Algebra (AlgebraicClosure K) R] (φ : AlgebraicClosure K →+* ℂ) (y : ι → K) (τ : Fin p → K)
  (G : J → exponential_map_posdef N (AlgebraicClosure K)) (x : Fin N → R), adjoin ℚ (Set.range y) = ⊤ → (∀ j, (G j).IsHomogeneous d) →
  specializes_from_closed_point G x → Algebra.trdeg (AlgebraicClosure K) R = n → generates_over_adjoin_tower n R (algebraMap K (AlgebraicClosure K) ∘ τ) →
    ∀ᶠ k in atTop, nonvanishing_wronskian_condition n k (span_2 φ G) (φ ∘ algebraMap K _ ∘ y) (φ ∘ algebraMap K _ ∘ τ)

def height_bound_from_form_property : Prop := prime_ideal_containment_set fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → exponential_map_posdef N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p + finrank ℚ K ≤ σ → 1 ≤ B → existence_good_point_of_degree_n n d G →
  nonvanishing_wronskian_condition n k (span_2 φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) → bounded_degree_extension_effective_nullstellensatz_framework n c (c * B) (saturation_2 (gen G))

def ideal_generation_and_covering : Prop := (∀ (N c e : ℕ) (K L J : Type) [Field K] [Field L] [Fintype J] (φ : K →+* L) (G : J → exponential_map_posdef N K),
    (∀ Z, valuation_membership_condition_effective_nullstellensatz_framework Z c e G → valuation_membership_condition_effective_nullstellensatz_framework (φ '' Z) c e (span_2 φ G)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
      valuation_membership_condition_effective_nullstellensatz_framework Z c e (span_2 φ G) → exists_lift_with_bounded_coeff c O G) ∧ prime_ideal_containment_set fun σ e => ∀ (N c d q M : ℕ) (K : Type) [Field K] [NumberField K]
  (G : Fin q → exponential_map_posdef N K), N + c + d + q ≤ σ → 0 < M → (∀ j, (G j).IsHomogeneous d) → (exists_nonvanishing_homogeneous M fun O => exists_lift_with_bounded_coeff c O G) →
    ∃ e' ≤ e, ∃ y : Fin e → K, valuation_membership_condition_effective_nullstellensatz_framework (zero_adjoined_range y) c e' G ∧ exists_nonvanishing_homogeneous M fun O => ∀ i, y i ∈ O

def height_bound_from_generators : Prop := prime_ideal_containment_set fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → exponential_map_posdef N K),
  N + d + s + finrank ℚ K ≤ σ → 0 < M → entropy_axioms_full n d 0 0 (saturation_2 (gen G)) → existence_good_point_of_degree_n n d G →
  (exists_nonvanishing_homogeneous M fun O => exists_lift_with_bounded_coeff (N - (n + 1)) O G) →
    bounded_degree_extension_effective_nullstellensatz_framework n c (c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (saturation_2 (gen G))

def ideal_transformation_bound : Prop := prime_ideal_containment_set fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (exponential_map_posdef N K)), N + d ≤ σ → bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I → ∃ D ≤ c,
    ∃ (g : GL (Fin N) K) (t : ℕ) (G : Fin (c + 1) → exponential_map_posdef N K), 0 < t ∧ (t : ℝ) ≤ mollified_bound c (finrank ℚ K) |(discr K : ℝ)| ∧
      saturation_2 (gen G) = move g I ∧ entropy_axioms_full n D 0 0 (move g I) ∧ existence_good_point_of_degree_n n D G ∧
        exists_nonvanishing_homogeneous (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => exists_lift_with_bounded_coeff (N - (n + 1)) O G

def uniform_parametrized_property (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := prime_ideal_containment_set fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d + finrank ℚ K ≤ σ → Q c N n d K S

def ideal_height_bound_via_spectrum : Prop := uniform_parametrized_property fun c N n d K _ _ S => ∀ I : Ideal (exponential_map_posdef N K), bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
  bounded_degree_extension_effective_nullstellensatz_framework n c (c * derivation_frame_existence.computable_ideal_enumeration.computable_cond S) I

def finite_ideal_covering : Prop := uniform_parametrized_property fun c N n d K _ _ S => ∃ T : Finset (Ideal (exponential_map_posdef N K)),
  (T.card : ℝ) ≤ Real.exp (c * derivation_frame_existence.computable_ideal_enumeration.computable_cond S) ∧ ∀ I, bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
    ∃ J ∈ T, bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S J ∧ bounded_degree_ideal_equigenericity.equigeneric_ideals (AlgebraicClosure K) I J

def bounded_automorphism_count : Prop := uniform_parametrized_property fun c N n d K _ _ S => ∀ (I : Ideal (exponential_map_posdef N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I →
  bounded_degree_ideal_equigenericity.good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def finite_intermediate_field_bound : Prop := prime_ideal_containment_set fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), finrank ℚ K ≤ σ → 0 < M → ∃ T : Finset (IntermediateField K Ω), (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ c ∧
    ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, definable_by_approx_fixed {(M : K)⁻¹} y) → L ∈ T

def intermediate_field_family_bound : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)) (c : ℕ)
  (𝓛 : Finset (IntermediateField K Ω)), (∀ L : IntermediateField K Ω, Module.rank K L ≤ c → (∀ y ∈ L, definable_by_approx_fixed T y) → L ∈ 𝓛) →
  ENat.card (R ≃ₐ[Ω] R) ≤ c → (∀ W ∈ 𝓕, derivation_approximation_framework.field_extension_finitely_generated K W ∧ derivation_approximation_framework.algebraic_elements_in_bottom K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    galois_ramification_condition O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.encard ≤ (𝓛.card * c ^ c : ℕ)

end ideal_saturation_main_theorems.C
