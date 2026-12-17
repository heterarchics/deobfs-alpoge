import Proofs.bounded_poly_conjugation_size
import Proofs.parametrization_bound_framework
import Proofs.diophantine_transcendence_data
import Proofs.multivariable_height_bound
set_option autoImplicit false

namespace height_bound_dynamical_systems
open MvPolynomial IntermediateField reduction_valuation_roth E291425 Matrix transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure NumberField parametrization_bound_main_framework
open Fintype (card)
open Module (finrank)
noncomputable section
theorem _root_.parametrization_bound_main_framework.quasi_norm_structure.iterate_bound_dichotomy {M δ : ℕ} {g : affine_space_over_algebraic_closure_polynomial_degree_height_tower M → affine_space_over_algebraic_closure_polynomial_degree_height_tower M} {z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M} (d : 2 ≤ δ) (h : affine_space_over_algebraic_closure_polynomial_degree_height_tower M → ℝ) (a : ∃ c : ℝ, ∀ n, h (g^[n] z) ≤ δ ^ n + c) :
    ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := homogeneous_limit_heights.cost_structure.orbit_action d (a.imp fun c a n => by have := a n; push_cast; linarith)
abbrev hypothesis_a : Prop := parametrization_bound_main_framework.hypothesis_a
abbrev hypothesis_b_height_bound_dynamical_systems : Prop := parametrization_bound_main_framework.hypothesis_b_height_bound_dynamical_systems
class height_bound_class where
  K : number_field_data
  ω : ℝ
  one : 1 ≤ ω
abbrev carrier_type [π : height_bound_class] : Type := π.K.F
def height_property_from_product_bound : Prop := ∀ (E₀ κ : Type) [Field E₀] [NumberField E₀] (j : E₀ →+* dual_algebraic_closure_Q) (K : number_field_data) (x : κ → K.F) (g : ℕ) (H : ℝ), finrank ℚ E₀ ≤ g →
  height_chain_conjectures.log_discriminant_height_chain_conjectures E₀ ≤ g → 0 ≤ H → (∀ l, height_chain_conjectures.log_house ![1, x l] ≤ H) → ∃ E : number_field_data, (∀ a, j a ∈ E.F) ∧ (∀ l, (x l : dual_algebraic_closure_Q) ∈ E.F) ∧
    finrank ℚ E.F ≤ g * finrank ℚ K.F ∧ height_chain_conjectures.log_discriminant_height_chain_conjectures E.F ≤ finrank ℚ E.F * ((T 3 (finrank ℚ K.F) : ℕ) * (H + 1) + g)
def auxiliary_log_derivative_bound : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H Δ : ℝ) (N : ℕ), n + card Λ + card B ≤ g → finrank ℚ E ≤ g →
  height_chain_conjectures.log_discriminant_height_chain_conjectures E ≤ finrank ℚ E * Δ → 0 < N → N ≤ g → (∀ l, IsIntegral ℤ (N * mu l) ∧ ∀ v : InfinitePlace E, v (mu l) ≤ N) → (∀ β i, bounded_height_number_field_conditions g (u β i)) → 0 ≤ H →
  (∀ i, height_chain_conjectures.log_house ![1, y i] ≤ H) → ¬ has_small_degree_annihilator (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, height_correction_sum (fun p => Real.log (hermitian_norm p)) j v α β ≤ finrank ℚ E * (H + Δ + (T 30 g : ℕ))
def gaussian_theta_transformations : Prop := ∃ e : ℕ → ℕ, (∀ g, e g ≤ T 9 g) ∧ bounded_height_framework_2.V.height_bound_framework_2.height_bound_multivariable e e
def number_theoretic_transfer : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  dual_transcendence_basis_transcendence_bounded_freeness ℚ D (w ∘ S) → B.smooth_nonvanishing_theta_structure g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, bounded_height_number_field_conditions g (F a)) → bounded_height_number_field_conditions g q →
  (∀ a, (∀ i, bounded_height_number_field_conditions g (p a i)) ∧ ∀ i, bounded_height_number_field_conditions g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, is_regular_at_valuation_homogeneous_polynomials_3 D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (value_group_of_family · fun k => aeval w (s a k))) →
  ∃ mu : Λ → dual_algebraic_closure_Q, (∀ x : κ → dual_algebraic_closure_Q, zero_preserving_map w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (K : number_field_data) (x : κ → K.F) (H : ℝ), finrank ℚ K.F ≤ g → 1 ≤ H → zero_preserving_map w x → ¬ has_small_degree_annihilator (W g) (x ∘ S) → (∀ l, height_chain_conjectures.log_house ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : dual_algebraic_closure_Q)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring K.F, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ : MvPolynomial κ ℤ, value_group_of_family O (fun k => aeval x (s a k)) = O.valuation (aeval x ξ) ^ e) → e * weighted_sum_sieve_parameters_and_approximation (fun i => aeval (Sum.elim (fun l => (x l : dual_algebraic_closure_Q)) mu) (p a i)) ≤
          height_chain_conjectures.log_house (fun k => aeval x (s a k)) + e * ((β.card + (T 4 (finrank ℚ K.F) : ℕ)) * H + (W g : ℕ))

def main_theorem_transcendence_bounded_freeness_2 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : S.smooth_nonvanishing_theta_structure ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → tangent_space_structure Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : auxiliary_data_transcendence_bounded_freeness Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), dual_transcendence_basis_transcendence_bounded_freeness ℚ D y →
    period_lift_condition Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      is_regular_at_valuation_homogeneous_polynomials_3 D (η * (C.map (algebraMap Ω L) *ᵥ to_function (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (value_group_of_family O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, value_group_of_family O ((primrec_fst_of_tuple Φ.F)^[ν] (x i)) ^ w a
variable [height_bound_class]
def quasi_norm_structure {M : ℕ} (g : affine_space_over_algebraic_closure_polynomial_degree_height_tower M → affine_space_over_algebraic_closure_polynomial_degree_height_tower M) (δ l : ℕ) (z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M) : Prop := ∃ c : ℝ, ∀ n, l * weighted_sum_sieve_parameters_and_approximation (g^[n] z) ≤ height_bound_class.ω * δ ^ n + c
namespace quasi_norm_structure
variable {M M' δ l l' : ℕ} {g : affine_space_over_algebraic_closure_polynomial_degree_height_tower M → affine_space_over_algebraic_closure_polynomial_degree_height_tower M} {g' : affine_space_over_algebraic_closure_polynomial_degree_height_tower M' → affine_space_over_algebraic_closure_polynomial_degree_height_tower M'} {z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M}
theorem zero_2 : quasi_norm_structure g δ 0 z := ⟨0, fun n => by simpa using mul_nonneg (zero_le_one.trans height_bound_class.one) (by positivity)⟩
theorem mono (q : l' ≤ l) : quasi_norm_structure g δ l z → quasi_norm_structure g δ l' z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (abs_log_height_nonneg _)).trans (a n)⟩
theorem subexponential_growth_iterate (m : ℕ) : quasi_norm_structure g δ l z → quasi_norm_structure g^[m] (δ ^ m) l z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
theorem next (d : 0 < δ) : quasi_norm_structure g δ (δ * l) z → quasi_norm_structure g δ l (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ, Nat.cast_mul] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 d)]
  linarith⟩
theorem map {Z : affine_space_over_algebraic_closure_polynomial_degree_height_tower M → affine_space_over_algebraic_closure_polynomial_degree_height_tower M' → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {C : ℝ} (b : ∀ v w, Z v w → weighted_sum_sieve_parameters_and_approximation w ≤ weighted_sum_sieve_parameters_and_approximation v + C) {w : affine_space_over_algebraic_closure_polynomial_degree_height_tower M'}
    (m : Z z w) : quasi_norm_structure g δ l z → quasi_norm_structure g' δ l w := fun ⟨c, a⟩ => ⟨c + l * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  linarith [mul_le_mul_of_nonneg_left (b _ _ this) l.cast_nonneg, a n]⟩
theorem orbit_action (d : 2 ≤ δ) (h : affine_space_over_algebraic_closure_polynomial_degree_height_tower M → ℝ) {C : ℝ} (b : ∀ v, h v ≤ weighted_sum_sieve_parameters_and_approximation v + C) :
    quasi_norm_structure g δ 1 z → ∃ n, h z ≤ 2 * height_bound_class.ω ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 * height_bound_class.ω := fun ⟨c, a⟩ => by
  have p : 0 < height_bound_class.ω := one_pos.trans_le height_bound_class.one
  refine (parametrization_bound_main_framework.quasi_norm_structure.iterate_bound_dichotomy (g := g) d (fun v => h v / height_bound_class.ω) ⟨(c + C) / height_bound_class.ω, fun n => ?_⟩).imp fun n t => t.imp (div_le_iff₀ p).1 fun t => ?_
  · have := a n
    rw [add_div' _ _ _ p.ne']
    exact div_le_div_of_nonneg_right (by push_cast at this; linarith [b (g^[n] z)]) p.le
  rwa [← add_div, ← mul_div_assoc, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p] at t
end quasi_norm_structure
structure diagonal_structure (M κ δ : ℕ) where
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (tangent_space_structure M dual_algebraic_closure_Q)
  prime : I.IsPrime
  hom : Hom I
  dim : Algebra.trdeg dual_algebraic_closure_Q (tangent_space_structure M dual_algebraic_closure_Q ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q
  map_field_element : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, I ≤ witt_ideal dual_algebraic_closure_Q x → primrec_fst_of_tuple F x = 0 → x = 0
namespace diagonal_structure
variable {M κ δ : ℕ} (D : diagonal_structure M κ δ)
def P (l : ℕ) : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower M) := {x | x ≠ 0 ∧ D.I ≤ witt_ideal dual_algebraic_closure_Q x ∧ (∀ j, ∃ q : carrier_type, x j = q) ∧ quasi_norm_structure (primrec_fst_of_tuple D.F) δ l x}
theorem P_monotone_decreasing {l l' : ℕ} (h : l' ≤ l) : D.P l ⊆ D.P l' := fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.mono h⟩
theorem P_scalar_invariant {l : ℕ} {x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M} {c : dual_algebraic_closure_Q} (h : c ≠ 0) : quasi_norm_structure (primrec_fst_of_tuple D.F) δ l x → quasi_norm_structure (primrec_fst_of_tuple D.F) δ l (c • x) :=
  quasi_norm_structure.map (Z := fun v w => ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, a, b⟩ => ⟨c ^ δ, pow_ne_zero _ a, b ▸ GoodValuationFamily.vec_mat_smul_left D.map_field_element c v⟩)
    (fun v _ ⟨c, a, b⟩ => by rw [b, height_smul_invariant_reduction_valuation_roth _ a, add_zero]) ⟨c, h, rfl⟩
def exists_nonvanishing_homogeneous (G : ℕ) (H : tangent_space_structure M dual_algebraic_closure_Q) : Prop := H ∉ D.I ∧ ∃ e ≤ G, H.IsHomogeneous e
def dense_predicate (G : ℕ) (Y : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower M)) : Prop := ∀ H, D.exists_nonvanishing_homogeneous G H → ∃ x ∈ Y, eval x H ≠ 0
structure density_condition_good_points_density (k G : ℕ) : Prop where
  le : M + δ ≤ k
  cut : ∀ x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, (∀ P ∈ D.I, P.totalDegree ≤ k → eval x P = 0) → D.I ≤ witt_ideal dual_algebraic_closure_Q x
  stab_u : ∀ x ∈ D.P 0, ∃ c : dual_algebraic_closure_Q, c • primrec_fst_of_tuple D.F x ∈ D.P 0
  dense : D.dense_predicate G (D.P G)
  deg : finrank ℚ carrier_type ≤ k
theorem density_condition_good_points_density.next {D : diagonal_structure M κ δ} {k G l : ℕ} (o : D.density_condition_good_points_density k G) {x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M} (h : x ∈ D.P (δ * l)) : ∃ c : dual_algebraic_closure_Q, c • primrec_fst_of_tuple D.F x ∈ D.P l :=
  (o.stab_u x (D.P_monotone_decreasing (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.P_scalar_invariant (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def matrix_weighted_bound_property : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra dual_algebraic_closure_Q L] (x : Fin (M + 1) → L) (φ : L →ₐ[dual_algebraic_closure_Q] L)
  (V : Submodule dual_algebraic_closure_Q L), witt_ideal dual_algebraic_closure_Q x = D.I → adjoin dual_algebraic_closure_Q (Set.range x) = ⊤ → φ ∘ x = primrec_fst_of_tuple D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over dual_algebraic_closure_Q O → O.valuation a ≤ value_group_of_family O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span dual_algebraic_closure_Q (Set.range x)
def main_arithmetic_geometry_results (g : Matrix (Fin (M + 1)) (Fin (M + 1)) dual_algebraic_closure_Q) (U : ℝ) : Prop := ∀ x ∈ D.P 1, weighted_sum_sieve_parameters_and_approximation (g *ᵥ x) ≤ U
def root_coefficient_relations (D' : diagonal_structure M κ δ) : Prop := ∃ (u : Matrix (Fin (M + 1)) (Fin (M + 1)) dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q), (∀ i j, ∃ q : carrier_type, u i j = q) ∧ u.det ≠ 0 ∧ c ≠ 0 ∧
  ∀ x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, (D'.I ≤ witt_ideal dual_algebraic_closure_Q (u *ᵥ x) ↔ D.I ≤ witt_ideal dual_algebraic_closure_Q x) ∧ (D.I ≤ witt_ideal dual_algebraic_closure_Q x → primrec_fst_of_tuple D'.F (u *ᵥ x) = c • u *ᵥ primrec_fst_of_tuple D.F x)
end diagonal_structure
def induction_scheme_height_bound_dynamical_systems (P : ∀ {M κ δ : ℕ}, diagonal_structure M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : diagonal_structure M κ δ) k G, D.density_condition_good_points_density k G → P D k G
def integral_dependence_property_height_bound_dynamical_systems : Prop := induction_scheme_height_bound_dynamical_systems fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def diagram_det_extension_property : Prop := induction_scheme_height_bound_dynamical_systems fun {M κ δ} D k G => ∀ g (U : ℝ), D.matrix_weighted_bound_property → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.main_arithmetic_geometry_results g U →
  ∃ D' : diagonal_structure M κ δ, D.root_coefficient_relations D' ∧ D'.density_condition_good_points_density k G ∧ D'.matrix_weighted_bound_property ∧ D'.main_arithmetic_geometry_results 1 ((T 4 k : ℕ) * U)
def sharp_bound_property : Prop := induction_scheme_height_bound_dynamical_systems fun D k G => (∃ U, D.main_arithmetic_geometry_results 1 U) ∧ ∀ u : ℕ, T 12 (k + u) ≤ G → ¬ D.main_arithmetic_geometry_results 1 u

structure main_construction_height_bound_dynamical_systems {M κ δ : ℕ} (D : diagonal_structure M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → carrier_type
  low : ∀ i, height_chain_conjectures.log_house ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ has_small_degree_annihilator G (b ∘ S)
  Ω : Type
  [subfield_gen : Field Ω]
  [main_product_construction : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
  fg_implies_finite_span : B.smooth_nonvanishing_theta_structure j (β ∘ S) β
  I : Ideal (tangent_space_structure M Ω)
  hom : Hom I
  holds_commutation_under_algebra_map : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (tangent_space_structure M Ω ⧸ I) = (κ + 1 : ℕ)
  f : Fin (M + 1) → (Fin (M + 1) → Fin (δ + 1)) → Fin s
  c : Fin (M + 1) → Fin (M + 1) → (Fin (M + 1) → Fin (t + 1)) → Fin s
  maps : ∀ P ∈ I, bind₁ (fun i => C.main_result_6_2 (β ∘ f i)) P ∈ I
  integral_dependence_property_proof : ∀ i, X i ^ (t + δ) - ∑ l, C.main_result_6_2 (β ∘ c i l) * C.main_result_6_2 (β ∘ f l) ∈ I
  sp : ∃ a : dual_algebraic_closure_Q, a ≠ 0 ∧ ∀ i, C.main_result_6_2 (fun μ => (b (f i μ) : dual_algebraic_closure_Q)) - MvPolynomial.C a * D.F i ∈ D.I ∧
    X i ^ (t + δ) - ∑ l, C.main_result_6_2 (fun μ => (b (c i l μ) : dual_algebraic_closure_Q)) * C.main_result_6_2 (fun μ => (b (f l μ) : dual_algebraic_closure_Q)) ∈ D.I
  e : Fin (κ + 1) ↪ Fin (M + 1)
  ind : ∀ P : tangent_space_structure κ dual_algebraic_closure_Q, rename e P ∈ D.I → P = 0
  Δ : tangent_space_structure M dual_algebraic_closure_Q
  off : D.exists_nonvanishing_homogeneous k Δ
  matrix_factorization_consequence : ∀ m, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), period_lift_condition I κ x ∧
    (∀ i, x i (e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (e p.2.succ)) ∧
    (∀ i l, bounded_dependence_with_constant j (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (e p.succ)) (x i l)) ∧
    ∀ z : Fin m → affine_space_over_algebraic_closure_polynomial_degree_height_tower M, (∀ i, D.I ≤ witt_ideal dual_algebraic_closure_Q (z i) ∧ z i (e 0) = 1 ∧ eval (z i) Δ ≠ 0) →
      zero_preserving_map (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim (fun i => (b i : dual_algebraic_closure_Q)) z.uncurry)
attribute [instance] main_construction_height_bound_dynamical_systems.subfield_gen main_construction_height_bound_dynamical_systems.main_product_construction
def base_iteration_existence : Prop := induction_scheme_height_bound_dynamical_systems fun D k G => T 40 k ≤ G → ∀ (U : ℝ) (G₀ : ℕ → ℕ), 1 ≤ U → D.main_arithmetic_geometry_results 1 U → Monotone G₀ → (∀ x, T 60 x ≤ G₀ x) →
  ∃ j, T 40 k ≤ j ∧ j ≤ G₀^[T 42 k] k ∧ Nonempty (main_construction_height_bound_dynamical_systems D (T 40 k) j (G₀ j) U)
structure bounded_matrix_structure {M κ δ : ℕ} (D : diagonal_structure M κ δ) (j m G : ℕ) (Θ : ℝ) where
  A : auxiliary_data_transcendence_bounded_freeness D.I
  le : A.e + A.r 0 + A.r 1 ≤ j
  C : ∀ a, Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) dual_algebraic_closure_Q
  det : ∀ a, (C a).det ≠ 0
  full_data_transcendence_bounded_freeness : ∀ l, (Fin l → affine_space_over_algebraic_closure_polynomial_degree_height_tower M) → Prop
  nil : full_data_transcendence_bounded_freeness 0 Fin.elim0
  smul : ∀ l x (c : Fin l → dual_algebraic_closure_Q), (∀ i, c i ≠ 0) → full_data_transcendence_bounded_freeness l x → full_data_transcendence_bounded_freeness l fun i => c i • x i
  snoc : ∀ l < m, ∀ x, full_data_transcendence_bounded_freeness l x → ∃ H, D.exists_nonvanishing_homogeneous G H ∧ ∀ z ∈ D.P G, eval z H ≠ 0 → full_data_transcendence_bounded_freeness (l + 1) (Fin.snoc x z)
  ht : ∀ x, full_data_transcendence_bounded_freeness m x → ∀ a, weighted_sum_sieve_parameters_and_approximation (C a *ᵥ to_function (A.P a) x) ≤ Θ
def matrix_bound_from_data : Prop := induction_scheme_height_bound_dynamical_systems fun D k G => ∀ (k' j m G₀ : ℕ) (U : ℝ), k ≤ k' → k' ≤ j → T 50 j ≤ m → W (W m) ≤ G₀ → W (W (W m)) ≤ G → 1 ≤ U → D.main_arithmetic_geometry_results 1 U →
  main_construction_height_bound_dynamical_systems D k' j G₀ U → Nonempty (bounded_matrix_structure D (T 50 j) m (W (W (W m))) ((T 7 k' : ℕ) * U + (W (W m) : ℕ)))
def small_height_approximation {M κ δ : ℕ} (D : diagonal_structure M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : auxiliary_data_transcendence_bounded_freeness D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) dual_algebraic_closure_Q)
  (Y : Finset (affine_space_over_algebraic_closure_polynomial_degree_height_tower M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.dense_predicate (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ witt_ideal dual_algebraic_closure_Q x ∧
    ∀ a, ∀ z ∈ ({x, primrec_fst_of_tuple D.F x} : Set (affine_space_over_algebraic_closure_polynomial_degree_height_tower M)), weighted_sum_sieve_parameters_and_approximation (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def compatible_complex_real_algebra_structure : Prop := induction_scheme_height_bound_dynamical_systems fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → bounded_matrix_structure D j m G' Θ →
  small_height_approximation D j ((T 20 j : ℕ) * (Θ / m + 1))
def emptiness_of_extension : Prop := induction_scheme_height_bound_dynamical_systems fun D k _ => ∀ j (ε : ℝ), k ≤ j → height_bound_class.ω ≤ ε → D.matrix_weighted_bound_property → small_height_approximation D j ε → ∃ g, g.det ≠ 0 ∧ D.main_arithmetic_geometry_results g ((T 40 j : ℕ) * ε)
def bounded_subspace_existence : Prop := ∀ M κ δ (D : diagonal_structure M κ δ) k, D.density_condition_good_points_density k (W (tag_of k)) → D.matrix_weighted_bound_property → ∃ D', D.root_coefficient_relations D' ∧ D'.density_condition_good_points_density k (W (tag_of k)) ∧ D'.main_arithmetic_geometry_results 1 ((tag_of k : ℕ) * height_bound_class.ω)
def group_generation_from_axioms : Prop := diagram_det_extension_property → sharp_bound_property → base_iteration_existence → matrix_bound_from_data → compatible_complex_real_algebra_structure → emptiness_of_extension → bounded_subspace_existence
def transcendence_basis_polynomial_construction : Prop := induction_scheme_height_bound_dynamical_systems fun {M _ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.main_arithmetic_geometry_results 1 U → ∀ β ≤ k, ∃ (r : ℕ) (g : Y.cell_lifting_data carrier_type M δ β r) (a : dual_algebraic_closure_Q), a ≠ 0 ∧
  g.size ≤ (T 50 k : ℕ) * U ∧ ∀ x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, (g.is_pull_family x ↔ ∀ P ∈ D.I, P.IsHomogeneous β → eval x P = 0) ∧
    (D.I ≤ witt_ideal dual_algebraic_closure_Q x → g.H_det_one x = a • primrec_fst_of_tuple D.F x)
end
def final_contradiction : Prop := (∀ [height_bound_class], bounded_subspace_existence ∧ sharp_bound_property ∧ transcendence_basis_polynomial_construction) → callahan_height_conjecture
def nonvanishing_eval_bound : Prop := ∀ N δ e, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.H_det_one^[n] x) G ≠ 0) →
  ∀ H : MvPolynomial (Fin (N + 1)) K, H ≠ 0 → H.IsHomogeneous e → ∃ n ≤ W (N + δ + e), eval (f.H_det_one^[n] x) H ≠ 0
def transfer_to_number_field : Prop := callahan_height_conjecture → nonvanishing_eval_bound → orbit_height_bound

end height_bound_dynamical_systems
