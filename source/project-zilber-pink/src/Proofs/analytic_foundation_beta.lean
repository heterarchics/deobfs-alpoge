import Mathlib
import Proofs.j_invariant_hecke_relation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation

open UpperHalfPlane Metric

noncomputable section

def exp_decay_factor (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def bounded_coefficient_condition_bounded_growth_radical : Set ℂ := {u | 0 < u.im}

def R : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ 1 ≤ u.im}

def upper_half_part (z : ℂ) : ℂ := j_invariant_abc_analytic_foundation (UpperHalfPlane.ofComplex z)

def componentwise_lift {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun k => upper_half_part (z k)

def embed_right_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (l : ℕ) (f : ℂ → F) (ζ : ℂ) : F :=
  ((l.factorial : ℂ)⁻¹) • iteratedDeriv l f ζ

structure analytic_data_structure (n : ℕ) where
  e : Fin n → ℕ
  φ : Fin n → ℂ → ℂ
  B : ℝ
  y0_in_domain_X : ℝ
  diff : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1)
  bound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B
  residual_pos : 0 < y0_in_domain_X
  h_residual_bound_2 : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, y0_in_domain_X ≤ (φ k q).im

def analytic_data_structure.β {n : ℕ} (P : analytic_data_structure n) (u : ℂ) : Fin n → ℂ :=
  fun k => (P.e k : ℂ) * u + P.φ k (exp_decay_factor u)

def variety_of_polynomial_system {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ F ∈ G, MvPolynomial.eval x F = 0}

structure step_function_structure_matrix_step_filtration_foundations (n : ℕ) where
  G : Finset (MvPolynomial (Fin n) ℂ)
  S : Finset (Fin n)
  c : Fin n → ℂ
  matrix_step_poly : Fin n → Fin n → Polynomial (Polynomial ℂ)
  const : ∀ k, k ∉ S → ∀ x ∈ variety_of_polynomial_system G, x k = c k
  matrix_entry_nonzero : ∀ i ∈ S, ∀ k ∈ S, matrix_step_poly i k ≠ 0
  eval_poly_system_zero : ∀ i ∈ S, ∀ k ∈ S, ∀ x ∈ variety_of_polynomial_system G, Polynomial.evalEval (x i) (x k) (matrix_step_poly i k) = 0
  fibre : ∀ i ∈ S, ∀ a : ℂ, {x | x ∈ variety_of_polynomial_system G ∧ x i = a}.Finite

def step_function_structure_matrix_step_filtration_foundations.V {n : ℕ} (C : step_function_structure_matrix_step_filtration_foundations n) : Set (Fin n → ℂ) := variety_of_polynomial_system C.G

def Over {n : ℕ} (P : analytic_data_structure n) (C : step_function_structure_matrix_step_filtration_foundations n) : Prop :=
  (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, componentwise_lift (P.β u) ∈ C.V) ∧
    (∀ k, k ∉ C.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, P.β u k = z) ∧
      ∀ k ∈ C.S, ¬ ∃ z : ℂ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, P.β u k = z

def alg_indep {n : ℕ} (f : ℂ → Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ Q : MvPolynomial S ℂ, (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (fun k : S => f u k) Q = 0) → Q = 0

def Indep {n : ℕ} (P : analytic_data_structure n) (S : Finset (Fin n)) : Prop := alg_indep P.β S

def mobius_fixed_point (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : Prop :=
  0 < g.det ∧ (g 0 0 : ℂ) * z + (g 0 1 : ℂ) = w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def combinatorial_data_structure {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) : Prop :=
  ∃ (t : ℂ → ℂ) (ch : (a : ι) → ℂ → κ a → ℂ),
    (∀ u ∈ U, ‖t u‖ ≤ r) ∧
      (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
        (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
          (∀ a, ‖ch a 0‖ = 1) ∧
            ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def auxiliary_structure_for_height_bound {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ N ∧ U ⊆ ⋃ j, W j ∧
    ∀ j, combinatorial_data_structure c r η (W j) ∨ (W j).Subsingleton

def approx_char_monotone : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ), r ≤ r' → η ≤ η' → U' ⊆ U → combinatorial_data_structure c r η U → combinatorial_data_structure c r' η' U'

def coverable_monotone_abc_analytic_foundation : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ) (N N' : ℝ), r ≤ r' → η ≤ η' → U' ⊆ U → N ≤ N' →
      auxiliary_structure_for_height_bound c r η U N → auxiliary_structure_for_height_bound c r' η' U' N'

def coverable_union_abc_analytic_foundation : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (U U' : Set ℂ) (N N' : ℝ), auxiliary_structure_for_height_bound c r η U N → auxiliary_structure_for_height_bound c r η U' N' →
      auxiliary_structure_for_height_bound c r η (U ∪ U') (N + N')

def coverable_iUnion_abc_analytic_foundation : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (m : ℕ) (U : Fin m → Set ℂ) (N : Fin m → ℝ), (∀ j, auxiliary_structure_for_height_bound c r η (U j) (N j)) →
      auxiliary_structure_for_height_bound c r η (⋃ j, U j) (∑ j, N j)

def gamma_order_equiv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def multiplicative_action_instance {n : ℕ} (γ : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => gamma_order_equiv (γ k) (z k)

def projection_pair_data {n : ℕ} (N : ℕ) (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  j_related_by_hecke N (x i) (x k) ∧ (i = k → 2 ≤ N)

def bounded_separated_set {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ complex_affine_variety p ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ projection_pair_data N x i k ∧ projection_pair_data N' x i' k'}

def generic_coordinates {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (T : Finset (Fin n))
    (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ i ∈ T, ∀ c : ℂ, j_invariant_of_algebraic_tau c → ∃ x ∈ affine_variety p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ i ∈ T, ∀ k ∈ T, ∀ N : ℕ, i ≠ k →
      ∃ x ∈ affine_variety p, ¬ j_related_by_hecke N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def counting_bound_abc_analytic_foundation : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    p.IsPrime → ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → generic_coordinates {i, k, i', k'} p → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
          (bounded_separated_set p i k i' k' X).Finite ∧ ((bounded_separated_set p i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

def shifted_family : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ j_invariant_of_algebraic_tau x → j_related_by_hecke N x y →
          (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
        ∀ x : ℂ, x ∈ F → j_invariant_of_algebraic_tau x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ j_related_by_hecke N x x

theorem q_param_norm_formula (u : ℂ) : ‖exp_decay_factor u‖ = Real.exp (-2 * Real.pi * u.im) := by
  unfold exp_decay_factor
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem q_param_periodicity (u : ℂ) : exp_decay_factor (u + 1) = exp_decay_factor u := by
  unfold exp_decay_factor
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

theorem q_param_equals_periodic_qparam (u : ℂ) : exp_decay_factor u = Function.Periodic.qParam 1 u := by
  unfold exp_decay_factor Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem imaginary_unit_in_R : Complex.I ∈ R := by
  simp [R]

theorem R_subset : R ⊆ bounded_coefficient_condition_bounded_growth_radical := fun u hu => by
  have h : 1 ≤ u.im := hu.2.2
  show 0 < u.im
  linarith

theorem j_invariant_coeq (τ : ℍ) : upper_half_part (τ : ℂ) = j_invariant_abc_analytic_foundation τ := by
  unfold upper_half_part
  rw [UpperHalfPlane.ofComplex_apply]

theorem sup_norm_le_iff {ι : Type} [Fintype ι] (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ k, ‖v k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem analytic_data_structure.beta_shift_by_one {n : ℕ} (P : analytic_data_structure n) (u : ℂ) (k : Fin n) :
    P.β (u + 1) k = P.β u k + P.e k := by
  simp only [analytic_data_structure.β, q_param_periodicity]
  ring

def analytic_data_structure.trivial_instance_abc_analytic_foundation (n : ℕ) : analytic_data_structure n where
  e := fun _ => 0
  φ := fun _ _ => Complex.I
  B := 1
  y0_in_domain_X := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  residual_pos := one_pos
  h_residual_bound_2 := fun _ _ _ => by simp

instance (n : ℕ) : Inhabited (analytic_data_structure n) := ⟨analytic_data_structure.trivial_instance_abc_analytic_foundation n⟩

theorem relation_one_z_z (z : ℂ) : mobius_fixed_point 1 z z := by
  refine ⟨by simp, ?_⟩
  simp

theorem projection_pair_data.lam_ge_1 {n : ℕ} {N : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : projection_pair_data N x i k) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h.1 (no_hecke_zero _ _)
  · exact h0

theorem singleton_base {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) {U : Set ℂ} (hU : U.Subsingleton) : auxiliary_structure_for_height_bound c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => Or.inr hU⟩

theorem empty_base_abc_analytic_foundation {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) : auxiliary_structure_for_height_bound c r η ∅ 0 :=
  ⟨0, Fin.elim0, by simp, Set.empty_subset _, fun j => Fin.elim0 j⟩

theorem ideal_zero_locus_map_to_complex {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (x : Fin n → K) (hx : x ∈ affine_variety p) : (fun k => algebraMap K ℂ (x k)) ∈ complex_affine_variety p := by
  intro F hF
  have h := hx F hF
  have : MvPolynomial.aeval (fun k => algebraMap K ℂ (x k)) F = algebraMap K ℂ (MvPolynomial.eval x F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  rw [this, h, map_zero]

end

end abc_analytic_foundation
