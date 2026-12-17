import Proofs.mv_polynomial_l1_norm
import Proofs.height_one_valuation_isometry
import Proofs.uniform_height_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open MvPolynomial NumberField IsDedekindDomain
def mv_polynomial_l1_norm_polynomial_l1_norm_height {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def size_constraints (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ X ^ b

def poly_of_mv_poly_bounded_algebraic_height_bounds_5 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, size_constraints X b (q.coeff k)

def model_good_conditions (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : recursive_system_structure Empty s Φ B) : Prop :=
  size_constraints X b 𝓜.dl ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b 𝓜.W ∧ (∀ f, poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (𝓜.el f) ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (𝓜.mp f)) ∧
    ∀ β, size_constraints X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]
def mobius_transforms : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def mobius_derivatives : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure branch_data (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  normalize_coupling : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
def branch_data.bounded_error_term (b : branch_data d) : Prop := b.shift = true → (b.normalize_coupling : ℕ) = 0

def branch_data.sieve_main_bound (b : branch_data d) : L :=
  (∑ j ∈ Finset.range d.factorial,
      ζ ^ (j * (b.normalize_coupling : ℕ)) * mobius_transforms b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def branch_data.tensor_table_evaluate (b : branch_data d) : L := b.sieve_main_bound ζ x ^ d.factorial

def branch_data.vector_resolvent (b : branch_data d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.normalize_coupling : ℕ)) * mobius_derivatives b.coord (x ((b.perm ^ j) b.start))) •
      g ((b.perm ^ j) b.start)

def jacobian_matrix_outside_set (H : Fin s → branch_data d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).sieve_main_bound ζ x) • (H a).vector_resolvent ζ x g).det

structure good_hypothesis : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  lift_nonzero : ∀ b : branch_data d, b.vector_resolvent ζ x g ≠ 0 → b.sieve_main_bound ζ x ≠ 0

def galois_compatibility_condition_number_field_height_closure [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols
section valuation_transfer_main
variable {L : Type} [Field L] [NumberField L]
def valuation_indicator_number_field_height_closure {d s : ℕ} (ζ : L) (x : Fin d → L) (w : height_one_spectrum_number_field_height_closure L) (H : Fin s → branch_data d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).sieve_main_bound ζ x) = 1 then 0 else 1

def is_generator_of_galois_group (w : height_one_spectrum_number_field_height_closure L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  isometry_condition_number_field_height_closure w γ ∧ ∀ h, isometry_condition_number_field_height_closure w h → h ∈ Subgroup.zpowers γ

def truncated_valuation_sum (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end valuation_transfer_main
def finite_place_bounds : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → good_hypothesis ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → height_one_spectrum_number_field_height_closure L) (H : Nat.Primes → Fin s → branch_data d) (τ : L →+* ℂ)
      (existence_bounded_near_invariant_shifted : Fin s → branch_data d),
      (∀ q : Nat.Primes, prime_in_valuation_ideal (w q) q ∧ jacobian_matrix_outside_set ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
        (∀ a, (H q a).bounded_error_term) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, is_generator_of_galois_group (w q) γ ∧ galois_compatibility_condition_number_field_height_closure ζ (fun i => σ i x₀) γ π ∧
          ∀ a, (H q a).perm = π)) ∧
      jacobian_matrix_outside_set ζ (fun i => σ i x₀) g existence_bounded_near_invariant_shifted ≠ 0 ∧ (∀ a, (existence_bounded_near_invariant_shifted a).perm = 1 ∧ (existence_bounded_near_invariant_shifted a).bounded_error_term) ∧
      s * (diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-valuation_ratio (w q) q (jacobian_matrix_outside_set ζ (fun i => σ i x₀) g (H q)) -
          valuation_indicator_number_field_height_closure ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (jacobian_matrix_outside_set ζ (fun i => σ i x₀) g existence_bounded_near_invariant_shifted)‖

def fixed_point_under_galois_action : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : branch_data d),
    IsPrimitiveRoot ζ d.factorial → b.bounded_error_term → galois_compatibility_condition_number_field_height_closure ζ x γ b.perm → γ (b.tensor_table_evaluate ζ x) = b.tensor_table_evaluate ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (branch_data d)

abbrev frame_index_type_algebraic_height_bounds_5 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ branch_data d ⊕ branch_data d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure frame_splitting_condition {s : ℕ} {Φ B : Type} (𝓜 : recursive_system_structure Empty s Φ B) (b : ℕ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  abc_inequality_proved : 𝓜.representable Empty.elim
  ne : mv_polynomial_eval_hom_number_field_height_closure Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (mv_polynomial_eval_hom_number_field_height_closure Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (mv_polynomial_eval_hom_number_field_height_closure Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (mv_polynomial_eval_hom_number_field_height_closure Empty.elim fun i => (t i : L))).Splits
  root : poly_eval_at_theta Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def height_bound_via_prime_sums (d : ℕ) (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : recursive_system_structure Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S) (X b m : ℕ)
    (J : ℝ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L)
    (w : Nat.Primes → height_one_spectrum_number_field_height_closure L) (β : Nat.Primes → S) (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → model_good_conditions X b 𝓜 → geometric_bound_sequence b m * Real.log X ≤ J →
    frame_splitting_condition 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, prime_in_valuation_ideal (w q) q ∧
      (b < (q : ℕ) → ∀ i, fixed_by_isometries (w q) (𝓜.tensor_table_evaluate Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (valuation_ratio (w q) q (𝓜.tensor_table_evaluate Empty.elim t ϑ (𝓜.lattice_elem_from_scalars (β q))) -
        𝓜.valuation_indicator_recursive_system_solution Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.tensor_table_evaluate Empty.elim t ϑ (𝓜.lattice_elem_from_scalars βi))‖ →
    number_field_height_closure.small_height_root_exists (sum_lo_sq_times b) m J t

def charpoly_coefficient_map {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ size_constraints X κ H ∧ aeval t H = 0

structure galois_descent_data_galois_descent_heights (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧
    ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scale_nonzero_bound : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  monic_height_bound : ∀ i, (eqn i).Monic ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def galois_descent_data_galois_descent_heights.restrict_evaluation_to_finset {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def minimal_bound_exists_2 (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def step_down_property (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : galois_descent_data_galois_descent_heights X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X b S.restrict_evaluation_to_finset → Nonempty (galois_descent_data_galois_descent_heights X (G b) s (r + 1) a)

def height_bound_trivial_case (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    galois_descent_data_galois_descent_heights X b 0 d (charpoly_coefficient_map d x₀) → diophantine_approximation_height_bounds.ht x₀ < G b * Real.log X

def height_bound_general_case (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (S : galois_descent_data_galois_descent_heights X b s r (charpoly_coefficient_map d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ diophantine_approximation_height_bounds.ht x₀ →
    ∀ i, Height.logHeight₁ (S.restrict_evaluation_to_finset i) ≤ G b * diophantine_approximation_height_bounds.ht x₀

def alternative_or_galois_construction (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (S₀ : galois_descent_data_galois_descent_heights X b s r (charpoly_coefficient_map d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X (G b) S₀.restrict_evaluation_to_finset ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d)
      (S : Finset (Frame d s)) (𝓜 : recursive_system_structure Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S),
      model_good_conditions X (G b) 𝓜 ∧ frame_splitting_condition 𝓜 (G b) S₀.restrict_evaluation_to_finset L ϑ ∧ good_hypothesis ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → branch_data d, jacobian_matrix_outside_set ζ (fun i => σ i x₀) g H ≠ 0 →
        ∃ (β : S) (π : Equiv.Perm (Fin s)),
          (∀ a, 𝓜.tensor_table_evaluate Empty.elim S₀.restrict_evaluation_to_finset ϑ (𝓜.fr β a) = (H (π a)).tensor_table_evaluate ζ fun i => σ i x₀) ∧
          (𝓜.tensor_table_evaluate Empty.elim S₀.restrict_evaluation_to_finset ϑ (𝓜.lattice_elem_from_scalars β) * jacobian_matrix_outside_set ζ (fun i => σ i x₀) g H) ^ 2 = 1

def monotonicity_in_parameters_number_field_height_closure : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : galois_descent_data_galois_descent_heights X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : galois_descent_data_galois_descent_heights X' b' s r a, S'.restrict_evaluation_to_finset = S.restrict_evaluation_to_finset) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' →
    exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X κ t → exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X' κ' t

def recursive_degree_bound_number_field_height_closure (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => geometric_bound_sequence (G b) (2 * recursive_degree_bound_number_field_height_closure G geometric_bound_sequence s (G^[4] b)) +
      4 * recursive_degree_bound_number_field_height_closure G geometric_bound_sequence s (G^[4] b) + 2 * G (G b)

def final_degree_bound_number_field_height_closure (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  recursive_degree_bound_number_field_height_closure G geometric_bound_sequence d (d + 2 * n + 5)

def diophantine_approximation_dichotomy : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    step_down_property G → height_bound_trivial_case G → height_bound_general_case G → alternative_or_galois_construction G → height_bound_via_prime_sums d G geometric_bound_sequence →
    finite_place_bounds → fixed_point_under_galois_action → monotonicity_in_parameters_number_field_height_closure →
    ∀ n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (final_degree_bound_number_field_height_closure G geometric_bound_sequence d n)

end multivariate_polynomial_homogeneous.number_field_height_closure
