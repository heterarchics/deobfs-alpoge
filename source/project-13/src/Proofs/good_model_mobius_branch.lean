import Proofs.witt_vector_filtration_eval
import Proofs.valuation_rigidity_diophantine

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework bounded_height_framework.height_bound_implications.Core MvPolynomial NumberField IsDedekindDomain

def mv_polynomial_coefficient_sum_abs {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def choice_admissibility (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ mv_polynomial_coefficient_sum_abs P ≤ X ^ b

def poly_of_mv_poly_bounded_algebraic_height_bounds_5 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, choice_admissibility X b (q.coeff k)

def good_model_conditions (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : auxiliary_structure_system_frame Empty s Φ B) : Prop :=
  choice_admissibility X b 𝓜.dl ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b 𝓜.W ∧ (∀ f, poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (𝓜.el f) ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (𝓜.mp f)) ∧ ∀ β,
      choice_admissibility X b (𝓜.P β)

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

def branch_data.pair_def (b : branch_data d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.normalize_coupling : ℕ)) * mobius_transforms b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def branch_data.val (b : branch_data d) : L := b.pair_def ζ x ^ d.factorial

def branch_data.gradient_eval (b : branch_data d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.normalize_coupling : ℕ)) * mobius_derivatives b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)

def jacobian_matrix_outside_set (H : Fin s → branch_data d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).pair_def ζ x) • (H a).gradient_eval ζ x g).det

structure good_hypothesis : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  lift_nonzero : ∀ b : branch_data d, b.gradient_eval ζ x g ≠ 0 → b.pair_def ζ x ≠ 0

def galois_compatibility_condition_number_field_height_closure [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section valuation_transfer_main
variable {L : Type} [Field L] [NumberField L]

def valuation_indicator_algebraic_height_bounds_5 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : pair_type_of_A_F L) (H : Fin s → branch_data d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).pair_def ζ x) = 1 then 0 else 1

def minimal_galois_element (w : pair_type_of_A_F L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  galois_valuation_fixed_point_core_diophantine_approximation w γ ∧ ∀ h, galois_valuation_fixed_point_core_diophantine_approximation w h → h ∈ Subgroup.zpowers γ

end valuation_transfer_main

def finite_place_bounds : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → good_hypothesis ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → pair_type_of_A_F L) (H : Nat.Primes → Fin s → branch_data d) (τ : L →+* ℂ)
        (approximation_existence_lattice_approximation_construction : Fin s → branch_data d),
      (∀ q : Nat.Primes, Over (w q) q ∧ jacobian_matrix_outside_set ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).bounded_error_term) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, minimal_galois_element (w q) γ ∧ galois_compatibility_condition_number_field_height_closure ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      jacobian_matrix_outside_set ζ (fun i => σ i x₀) g approximation_existence_lattice_approximation_construction ≠ 0 ∧ (∀ a, (approximation_existence_lattice_approximation_construction a).perm = 1 ∧ (approximation_existence_lattice_approximation_construction a).bounded_error_term) ∧
      s * (diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-normalized_valuation_ratio_core_diophantine_approximation (w q) q (jacobian_matrix_outside_set ζ (fun i => σ i x₀) g (H q)) -
          valuation_indicator_algebraic_height_bounds_5 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (jacobian_matrix_outside_set ζ (fun i => σ i x₀) g approximation_existence_lattice_approximation_construction)‖

def galois_fixed_point_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : branch_data d),
    IsPrimitiveRoot ζ d.factorial → b.bounded_error_term → galois_compatibility_condition_number_field_height_closure ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (branch_data d)

abbrev frame_index_type_algebraic_height_bounds_5 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ branch_data d ⊕ branch_data d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure specialization_structure_algebraic_height_bounds_5 {s : ℕ} {Φ B : Type} (𝓜 : auxiliary_structure_system_frame Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  relative_form_holds : 𝓜.representable Empty.elim
  ne : mv_eval_with_integer_and_ring_vars Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (mv_eval_with_integer_and_ring_vars Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (mv_eval_with_integer_and_ring_vars Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (mv_eval_with_integer_and_ring_vars Empty.elim fun i => (t i : L))).Splits
  root : eval_mod_p_integer_lift Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def height_bound_from_inequality (d : ℕ) (sum_lo_sq_times : ℕ → ℕ) (geometric_bound_sequence : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : auxiliary_structure_system_frame Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → pair_type_of_A_F L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → good_model_conditions X b 𝓜 → geometric_bound_sequence b m * Real.log X ≤ J →
        specialization_structure_algebraic_height_bounds_5 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        valuation_rigid_element_core_diophantine_approximation (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝓜.val Empty.elim t ϑ (𝓜.lattice_elem_from_scalars (β q))) -
        𝓜.sqrt_expression_nr Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.lattice_elem_from_scalars βi))‖ →
    uniform_shift_bound_section_bundle_quotient (sum_lo_sq_times b) m J t

def charpoly_coeff_vector {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def height_bound_exists_diophantine_approximation_framework_2 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ choice_admissibility X κ H ∧ aeval t H = 0

structure galois_descent_data_galois_descent_heights (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scale_nonzero_bound : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  monic_height_bound : ∀ i, (eqn i).Monic ∧ poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def galois_descent_data_galois_descent_heights.restrict_evaluation_to_finset {X b s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def height_bound_property_algebraic_height_bounds_5_4 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : galois_descent_data_galois_descent_heights X b s r (charpoly_coeff_vector d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ diophantine_approximation_height_bounds.ht x₀ →
    ∀ i, Height.logHeight₁ (S.restrict_evaluation_to_finset i) ≤ G b * diophantine_approximation_height_bounds.ht x₀

def alternative_case_structure (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S₀ : galois_descent_data_galois_descent_heights X b s r (charpoly_coeff_vector d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    height_bound_exists_diophantine_approximation_framework_2 X (G b) S₀.restrict_evaluation_to_finset ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : auxiliary_structure_system_frame Empty s (frame_index_type_algebraic_height_bounds_5 d s S) S),
      good_model_conditions X (G b) 𝓜 ∧ specialization_structure_algebraic_height_bounds_5 𝓜 (G b) S₀.restrict_evaluation_to_finset L ϑ ∧ good_hypothesis ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → branch_data d, jacobian_matrix_outside_set ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.restrict_evaluation_to_finset ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.restrict_evaluation_to_finset ϑ (𝓜.lattice_elem_from_scalars β) * jacobian_matrix_outside_set ζ (fun i => σ i x₀) g H) ^ 2 = 1

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

end

end

section

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

theorem nat_pow_monotone_algebraic_height_bounds_5 {X X' b b' : ℕ} (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_idempotent_eq b')

theorem choice_admissibility.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : choice_admissibility X b P) (hX : 1 ≤ X)
    (h_idempotent_eq : X ≤ X') (hb : b ≤ b') : choice_admissibility X' b' P :=
  ⟨h.1.trans hb, h.2.trans (nat_pow_monotone_algebraic_height_bounds_5 hX h_idempotent_eq hb)⟩

theorem poly_of_mv_poly_bounded_algebraic_height_bounds_5.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b q) (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hb : b ≤ b') : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_idempotent_eq hb⟩

def galois_descent_data_galois_descent_heights.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) (hX : 1 ≤ X)
    (h_idempotent_eq : X ≤ X')
    (hb : b ≤ b') : galois_descent_data_galois_descent_heights X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (nat_pow_monotone_algebraic_height_bounds_5 hX h_idempotent_eq hb),
    fun i j => (S.inv.2.2.2 i j).trans (nat_pow_monotone_algebraic_height_bounds_5 hX h_idempotent_eq hb)⟩
  scale := S.scale
  scale_nonzero_bound := ⟨S.scale_nonzero_bound.1, S.scale_nonzero_bound.2.trans (nat_pow_monotone_algebraic_height_bounds_5 hX h_idempotent_eq hb)⟩
  eqn := S.eqn
  monic_height_bound := fun i => ⟨(S.monic_height_bound i).1, (S.monic_height_bound i).2.1.mono hX h_idempotent_eq hb, (S.monic_height_bound i).2.2⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

end

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial IntermediateField

abbrev mv_poly_over_int (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev fraction_ring_of_mv_poly_algebraic_height_bounds_5 (s : ℕ) := FractionRing (mv_poly_over_int s)
abbrev algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 (s : ℕ) := AlgebraicClosure (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)
abbrev intermediate_field_algebraic_height_bounds_5 (s : ℕ) := IntermediateField (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)

def variable_in_intermediate_field {s : ℕ} (K : intermediate_field_algebraic_height_bounds_5 s) (i : Fin s) : K :=
  algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (MvPolynomial.X i))

structure dual_basis_derivations_algebraic_height_bounds_5 {s : ℕ} (K : intermediate_field_algebraic_height_bounds_5 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (variable_in_intermediate_field K j) = if i = j then 1 else 0

def dual_basis_derivations_algebraic_height_bounds_5.det {s : ℕ} {K : intermediate_field_algebraic_height_bounds_5 s} (𝒟 : dual_basis_derivations_algebraic_height_bounds_5 K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial

variable {σ : Type}

theorem nat_abs_sum_of_support_subset {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    mv_polynomial_coefficient_sum_abs P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem subadditivity_of_complexity (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P + Q) ≤ mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs Q := by
  classical
  rw [nat_abs_sum_of_support_subset (support_add (p := P) (q := Q)),
    nat_abs_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem mv_polynomial_l1_norm_neg (P : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (-P) = mv_polynomial_coefficient_sum_abs P := by
  simp [mv_polynomial_coefficient_sum_abs, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem mv_polynomial_l1_norm_monomial (m : σ →₀ ℕ) (c : ℤ) : mv_polynomial_coefficient_sum_abs (monomial m c) = c.natAbs := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem nat_abs_sum_zero : mv_polynomial_coefficient_sum_abs (0 : MvPolynomial σ ℤ) = 0 := by simp [mv_polynomial_coefficient_sum_abs]

theorem max_coeff_one_polynomial_l1_norm_height : mv_polynomial_coefficient_sum_abs (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, mv_polynomial_l1_norm_monomial]; rfl

theorem mv_polynomial_l1_norm_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mv_polynomial_coefficient_sum_abs (f j) := by
  classical
  refine Finset.induction_on s (by simp [nat_abs_sum_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (subadditivity_of_complexity _ _).trans (Nat.add_le_add_left ih _)

theorem content_submultiplicative (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P * Q) ≤ mv_polynomial_coefficient_sum_abs P * mv_polynomial_coefficient_sum_abs Q := by
  calc mv_polynomial_coefficient_sum_abs (P * Q)
      = mv_polynomial_coefficient_sum_abs (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, mv_polynomial_coefficient_sum_abs (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        mv_polynomial_l1_norm_finset_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (mv_polynomial_l1_norm_finset_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => mv_polynomial_l1_norm_monomial _ _))
    _ = mv_polynomial_coefficient_sum_abs P * mv_polynomial_coefficient_sum_abs Q := by
        unfold mv_polynomial_coefficient_sum_abs
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem nat_abs_sum_pow_le_algebraic_height_bounds_5 (P : MvPolynomial σ ℤ) (k : ℕ) : mv_polynomial_coefficient_sum_abs (P ^ k) ≤ mv_polynomial_coefficient_sum_abs P ^ k := by
  induction k with
  | zero => simp [max_coeff_one_polynomial_l1_norm_height]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (content_submultiplicative _ _).trans (Nat.mul_le_mul_right _ ih)

theorem max_coeff_prod_le_prod_polynomial_l1_norm_height {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mv_polynomial_coefficient_sum_abs (f j) := by
  classical
  refine Finset.induction_on s (by simp [max_coeff_one_polynomial_l1_norm_height]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (content_submultiplicative _ _).trans (Nat.mul_le_mul_left _ ih)

theorem total_degree_bound_for_monomial_eval {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, choice_admissibility X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      mv_polynomial_coefficient_sum_abs (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have H_product_rule : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have total_coeff_degree : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [H_product_rule, total_coeff_degree]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (content_submultiplicative _ _).trans ?_
    rw [C_apply, mv_polynomial_l1_norm_monomial]
    refine Nat.mul_le_mul_left _ ((max_coeff_prod_le_prod_polynomial_l1_norm_height _ _).trans ?_)
    calc ∏ i ∈ m.support, mv_polynomial_coefficient_sum_abs (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (nat_abs_sum_pow_le_algebraic_height_bounds_5 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.shift_invariance_bounds

def power_one_option {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def cone_module_product_expansion : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      negation_vector (u f) ≤ negation_vector (a f) ∧ negation_vector (A f) ≤ negation_vector (a f) ∧ negation_vector (B f) ≤ negation_vector b ∧ negation_vector (lam f) ≤ negation_vector (a f) ∧
                       negation_vector (mu f) ≤ negation_vector b + negation_vector (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, negation_vector (u f)
abbrev independent_pair_structure (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def dist_bound_with_log_scale (σ ν : Type) (T : Finset φ) : MvPolynomial (independent_pair_structure σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

end

end
