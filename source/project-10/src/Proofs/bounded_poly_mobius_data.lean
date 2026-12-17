module
public import Proofs.galois_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework bounded_height_framework.height_bound_implications.Core MvPolynomial NumberField IsDedekindDomain

def mv_polynomial_coefficient_sum_abs {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def choice_admissibility (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ mv_polynomial_coefficient_sum_abs P ≤ X ^ b

def poly_of_mv_poly_bounded_algebraic_height_bounds_5 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, choice_admissibility X b (q.coeff k)

def model_bounded_data (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : auxiliary_structure_system_frame Empty s Φ B) : Prop :=
  choice_admissibility X b 𝓜.dl ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b 𝓜.W ∧ (∀ f, poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (𝓜.el f) ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (𝓜.mp f)) ∧ ∀ β, choice_admissibility X b (𝓜.P β)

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

def branch_data.branch_shift_constraint (b : branch_data d) : Prop := b.shift = true → (b.normalize_coupling : ℕ) = 0

def branch_data.pair_def (b : branch_data d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.normalize_coupling : ℕ)) * mobius_transforms b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def branch_data.val (b : branch_data d) : L := b.pair_def ζ x ^ d.factorial

def branch_data.braid_vector (b : branch_data d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.normalize_coupling : ℕ)) * mobius_derivatives b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)

def matrix_determinant_algebraic_height_bounds_5 (H : Fin s → branch_data d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).pair_def ζ x) • (H a).braid_vector ζ x g).det

structure good_hypothesis : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  lift_nonzero : ∀ b : branch_data d, b.braid_vector ζ x g ≠ 0 → b.pair_def ζ x ≠ 0

def galois_action_condition_algebraic_height_bounds_5 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop := γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section valuation_transfer_main
variable {L : Type} [Field L] [NumberField L]

def valuation_indicator_algebraic_height_bounds_5 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : well_typed_assignment L) (H : Fin s → branch_data d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).pair_def ζ x) = 1 then 0 else 1

def maximal_galois_element (w : well_typed_assignment L) (γ : L ≃ₐ[ℚ] L) : Prop := valuation_approximately_fixed w γ ∧ ∀ h, valuation_approximately_fixed w h → h ∈ Subgroup.zpowers γ

def truncated_valuation_sum (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end valuation_transfer_main

def finite_place_bounds : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → good_hypothesis ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → well_typed_assignment L) (H : Nat.Primes → Fin s → branch_data d) (τ : L →+* ℂ) (existence_bounded_near_invariant_shifted : Fin s → branch_data d),
      (∀ q : Nat.Primes, Over (w q) q ∧ matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧ (∀ a, (H q a).branch_shift_constraint) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, maximal_galois_element (w q) γ ∧ galois_action_condition_algebraic_height_bounds_5 ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H q a).perm = π)) ∧
      matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g existence_bounded_near_invariant_shifted ≠ 0 ∧ (∀ a, (existence_bounded_near_invariant_shifted a).perm = 1 ∧ (existence_bounded_near_invariant_shifted a).branch_shift_constraint) ∧
      s * (diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-normalized_valuation_ratio_core_diophantine_approximation (w q) q (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g (H q)) -
          valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g existence_bounded_near_invariant_shifted)‖

def galois_invariance_of_value : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (b : branch_data d),
    IsPrimitiveRoot ζ d.factorial → b.branch_shift_constraint → galois_action_condition_algebraic_height_bounds_5 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (branch_data d)

abbrev frame_index_type_algebraic_height_bounds_5 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ branch_data d ⊕ branch_data d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure good_polynomial_condition_algebraic_height_bounds_5 {s : ℕ} {Φ B : Type} (𝓜 : auxiliary_structure_system_frame Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type) [Field L]
    [NumberField L] (ϑ : L) : Prop where
  main_gen_properties : 𝓜.representable Empty.elim
  ne : mv_eval_with_integer_and_ring_vars Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (mv_eval_with_integer_and_ring_vars Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (mv_eval_with_integer_and_ring_vars Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (mv_eval_with_integer_and_ring_vars Empty.elim fun i => (t i : L))).Splits
  root : eval_mod_p Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def auxiliary_height_bound_multivariable (d : ℕ) (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : auxiliary_structure_system_frame Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S) (X b m : ℕ) (J : ℝ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → well_typed_assignment L) (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → model_bounded_data X b 𝓜 → geometric_bound_sequence b m * Real.log X ≤ J → good_polynomial_condition_algebraic_height_bounds_5 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝓜.val Empty.elim t ϑ (𝓜.lattice_elem_from_scalars (β q))) -
        𝓜.sqrt_expression_nr Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.lattice_elem_from_scalars βi))‖ →
    uniform_shift_bound_section_bundle_quotient (sum_lo_sq_times b) m J t

def existence_of_bounds_algebraic_height_bounds_5 : Prop :=
  core_height_bound_statement → ∀ d, ∃ (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ), ∀ G : ℕ → ℕ, (∀ b, sum_lo_sq_times b ≤ G b) → auxiliary_height_bound_multivariable d G geometric_bound_sequence

def charpoly_coefficient_map {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def height_bound_exists_diophantine_approximation_framework_2 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ choice_admissibility X κ H ∧ aeval t H = 0

structure galois_descent_data_galois_descent_heights (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scale_nonzero_bound : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  monic_height_bound : ∀ i, (eqn i).Monic ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def galois_descent_data_galois_descent_heights.variable_split_embedding {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def minimal_growth_property (P : (ℕ → ℕ) → Prop) : Prop := ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def step_down_property (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : galois_descent_data_galois_descent_heights X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    height_bound_exists_diophantine_approximation_framework_2 X b S.variable_split_embedding → Nonempty (galois_descent_data_galois_descent_heights X (G b) s (r + 1) a)

def height_bound_property_algebraic_height_bounds_5_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F), Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    galois_descent_data_galois_descent_heights X b 0 d (charpoly_coefficient_map d x₀) → diophantine_approximation_height_bounds.ht x₀ < G b * Real.log X

def log_height_bound_property_algebraic_height_bounds_5 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : galois_descent_data_galois_descent_heights X b s r (charpoly_coefficient_map d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ diophantine_approximation_height_bounds.ht x₀ →
    ∀ i, Height.logHeight₁ (S.variable_split_embedding i) ≤ G b * diophantine_approximation_height_bounds.ht x₀

def galois_descent_property_algebraic_height_bounds_5 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S₀ : galois_descent_data_galois_descent_heights X b s r (charpoly_coefficient_map d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    height_bound_exists_diophantine_approximation_framework_2 X (G b) S₀.variable_split_embedding ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s)) (𝓜 : auxiliary_structure_system_frame Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S),
      model_bounded_data X (G b) 𝓜 ∧ good_polynomial_condition_algebraic_height_bounds_5 𝓜 (G b) S₀.variable_split_embedding L ϑ ∧ good_hypothesis ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → branch_data d, matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.variable_split_embedding ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.variable_split_embedding ϑ (𝓜.lattice_elem_from_scalars β) * matrix_determinant_algebraic_height_bounds_5 ζ (fun i => σ i x₀) g H) ^ 2 = 1

def monotonicity_property_algebraic_height_bounds_5 : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : galois_descent_data_galois_descent_heights X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : galois_descent_data_galois_descent_heights X' b' s r a, S'.variable_split_embedding = S.variable_split_embedding) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' → height_bound_exists_diophantine_approximation_framework_2 X κ t → height_bound_exists_diophantine_approximation_framework_2 X' κ' t

def iterated_growth_function_algebraic_height_bounds_5 (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => geometric_bound_sequence (G b) (2 * iterated_growth_function_algebraic_height_bounds_5 G geometric_bound_sequence s (G^[4] b)) + 4 * iterated_growth_function_algebraic_height_bounds_5 G geometric_bound_sequence s (G^[4] b) +
      2 * G (G b)

def degree_n_shifted_growth (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := iterated_growth_function_algebraic_height_bounds_5 G geometric_bound_sequence d (d + 2 * n + 5)

def diophantine_approximation_dichotomy : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    step_down_property G → height_bound_property_algebraic_height_bounds_5_2 G → log_height_bound_property_algebraic_height_bounds_5 G → galois_descent_property_algebraic_height_bounds_5 G → auxiliary_height_bound_multivariable d G geometric_bound_sequence → finite_place_bounds → galois_invariance_of_value → monotonicity_property_algebraic_height_bounds_5 →
    ∀ n : ℕ, diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (degree_n_shifted_growth G geometric_bound_sequence d n)

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
