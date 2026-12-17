import Proofs.positive_real_measurability
import Proofs.computable_genus_bounds
import Proofs.schmidt_bass_height_bound
import Proofs.arith_geom_context
import Proofs.frame_approximation_bounds
import Proofs.complexity_height_bounds
import Proofs.vojta_inequality_bounds
import Proofs.symbol_genus_slope_bounds

noncomputable section

set_option linter.unusedVariables false

namespace bounded_height_framework.scheme_height_bounds

open algebraic_independence_bounding

section
open Module NumberField MvPolynomial

def bounded_height_derivative_approximation : Prop := ∃ c : ℕ × ℕ × ℕ × positive_real → ℕ, admissible_growth c ∧
  ∀ (ι : Type) [Fintype ι] (A : Finset (MvPolynomial ι ℤ)) (d : ℕ) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, mv_poly_size p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, mv_poly_size p ≤ c (Fintype.card ι, d, a, mk_positive_real ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (x : ι → E),
    finrank ℚ E ≤ d → (∀ l, x l ≠ 0) → ∃ (s : ℕ) (u : Fin s → ι → E),
      (∀ a, ∀ p ∈ A, aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
      (∀ n ≤ d, ∀ T : Fin n → ι, (∃ p ∈ Z n, aeval (x ∘ T) p = 0) ∨ LinearIndependent E fun t a => u a (T t)) ∧
      (∀ (φ : E →+* E) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
      (∀ (v : InfinitePlace E) a l, v (u a l / x l) ≤ Real.exp (ε * ∑ l, Height.logHeight₁ (x l))) ∧
      ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace E,
        w ((q : ℕ) : E) < 1 → ∀ l, ∃ c : E, w c ≤ 1 ∧ (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

end

section
open Module NumberField smooth_proper_integral_curve

def bounded_degree_bivariate_factorization : Prop := ∃ (c : ℕ × ℕ → ℕ) (c' : ℕ × ℕ → ℝ), admissible_growth c ∧ admissible_growth c' ∧ ∀ g d : ℕ, 2 ≤ g → ∃ (n : ℕ) (A : ℝ),
  n = c (g, d) ∧ A = c' (g, d) ∧ ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) S, finrank ℚ F ≤ d →
    C.genus_2 = g → C.good_outside_finset S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
      quadratic_extension_data n z G ∧ sum_log_height_coefficients G ≤ bound S A A A

end

namespace main_approximation_theorem
section
open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

def bounded_integral_basis : Prop := ∃ c : ℕ → ℝ, admissible_growth c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (safe_pair_index F + 1))

def approximation_with_finite_place_constraints : Prop := ∃ c : ℕ → ℝ, admissible_growth c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (safe_pair_index F + 1))

def multi_target_approximation_height_bound : Prop := ∃ c : ℕ → ℝ, admissible_growth c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ 0 ≤ C ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + index_shift_fn l) + safe_pair_index F + 1)

def degree_bounded_field_extension : Prop := ∃ c : ℕ × ℕ → ℕ, admissible_growth c ∧
  ∀ d s : ℕ, ∃ D : ℕ, D = c (d, s) ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E dual_algebraic_closure_Q), finrank ℚ E ≤ D ∧ is_rational_over F ≤ is_rational_over E ∧
    (∀ i, is_rational_over E (b i)) ∧ ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)

def nonvanishing_polynomial_replacement : Prop := ∃ c : ℕ → ℕ, admissible_growth c ∧
  ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  (∀ q' ∈ Y, mv_poly_size q' ≤ c (mv_poly_size q)) ∧
  ∀ b : Fin n → dual_algebraic_closure_Q, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ braid_vector b q' ≠ 0

def finite_place_support_bound : Prop := ∃ c : ℕ × ℕ → ℝ, admissible_growth c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q,
  injective_nonzero_galois_stable F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, index_shift_fn l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, weighted_homogeneous_support_condition v l → distinct_unit_valuations v b

def auxiliary_point_height_bound : Prop := ∃ c : ℕ × ℕ → ℝ, admissible_growth c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → dual_algebraic_closure_Q) (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q) (η : ℝ), 0 ≤ η → injective_nonzero_galois_stable F b → galois_compatible_bounded_structure F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + safe_pair_index F + 1)

def bounded_height_derivative_approximation_injective : Prop := ∃ c : ℕ × ℕ × ℕ × positive_real → ℕ, admissible_growth c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, mv_poly_size p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, mv_poly_size p ≤ c (d, s, a, mk_positive_real ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), field_setup b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, height_bound_algebraic_independence v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → hyperbolic_graph_data w b u p

def bounded_height_derivative_approximation_algebraic : Prop := ∃ c : ℕ × ℕ × ℕ × positive_real → ℕ, admissible_growth c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, mv_poly_size p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, mv_poly_size p ≤ c (d, s, a, mk_positive_real ε)) ∧ universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b → ∃ (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q), field_setup b u A Z ∧
      galois_compatible_bounded_structure F b u (ε * (ht b + 1))

def bounded_degree_approximation_existence_main_approximation_theorem : Prop := ∃ c : ℕ × ℕ × positive_real → ℕ, admissible_growth c ∧
  ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  (∀ p ∈ P, ∀ j, mv_poly_size (p.2 j) ≤ c (d, s, mk_positive_real ε)) ∧
  universally_over_number_fields fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → dual_algebraic_closure_Q, injective_nonzero_galois_stable F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q), has_rational_expansion p.2 b u ∧ galois_compatible_bounded_structure F b u (ε * (ht b + 1))

end

section
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

def complex_polynomial_integral_bound_main_approximation_theorem : Prop := ∃ c' : ℕ × ℝ → positive_real, admissible_growth c' ∧
  ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), A = (c' (N, α)).val ∧ ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)

def frame_polynomial_height_bound : Prop := ∃ c : ℕ × ℕ → ℝ, admissible_growth c ∧
  ∀ N m : ℕ, 0 < m → ∃ A : ℝ, A = c (N, m) ∧ 0 ≤ A ∧ induction_on_degree fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame dual_algebraic_closure_Q K)
  (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (σ : dual_algebraic_closure_Q →+* ℂ), frame_branch_points_bound C Y b N → ∀ φ ∈ X.R m 0, trace_integral_bound C X σ m φ →
    ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, Q.upper_tail_sup 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A

def extension_field_height_bound : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, admissible_growth c ∧
  ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, A = c (N₀, m, N) ∧ induction_on_degree fun _ K _ _ _ _ _ _ C => universally_over_number_fields fun E _ _ _ =>
  universally_over_number_fields fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  is_rational_over E ≤ is_rational_over E' → frame_branch_points_bound C Y b N₀ → (∀ j, f j ∈ X.R m 0) → good_reduction_structure_main_approximation_theorem C X m f γ γ' → ∃ l : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (∀ j, (Q j).upper_tail_sup 0 Y.x) →
      Real.exp (l v) * local_weight_scheme_height_bounds v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (atom_2 γ γ' / finrank ℚ E - A) ≤ T.sum_phi l

def genus_two_solution_existence : Prop := ∃ c' : ℕ × ℕ → ℝ, admissible_growth c' ∧
  ∀ d J : ℕ, ∃ A : ℝ, A = c' (d, J) ∧ 0 ≤ A ∧ induction_on_degree fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : minkowski_data F) (X : Frame dual_algebraic_closure_Q K) (s r N g n₀ n₁ : ℕ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → has_int_sieve_bilinear_intersection_axioms_2 g J), frame_branch_points_bound C X b N →
  galois_compatible_bounded_structure F b u η → genus_2 dual_algebraic_closure_Q K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (e w j)) →
  stewart_theorem_identity F X b (weight_set n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ good_generators_with_m_condition C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    noncontracting_embedding g n₀ n₁ c q (A * (B + ∑ l ∈ S, index_shift_fn l + safe_pair_index F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, weighted_homogeneous_support_condition v l → ∀ k,
      step_case v X b n₀ n₁ (map_4 e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        section_data v X n₀ n₁ (map_4 e (c k)) (up q) (κ l).ν (κ l).m 0

def nonarchimedean_valuation_bound_main_approximation_theorem : Prop := ∃ c' : ℕ × ℕ × ℕ → ℝ, admissible_growth c' ∧
  ∀ d N₀ J : ℕ, ∃ A : ℝ, A = c' (d, N₀, J) ∧ 0 ≤ A ∧ induction_on_degree fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : minkowski_data F) (X : Frame dual_algebraic_closure_Q K) (s r g n₀ n₁ : ℕ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), frame_branch_points_bound C X b N₀ → galois_compatible_bounded_structure F b u η → genus_2 dual_algebraic_closure_Q K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (e w j)) →
  stewart_theorem_identity F X b (weight_set n₀ n₁) e N₀ B → (∀ l, integral_approximation_valuation_approximation_2 C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    noncontracting_embedding g n₀ n₁ c q (A * (B + ht b + safe_pair_index F + 1)) ∧ ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * sup_det_log_bound v b u r ≤ t * (R l * index_shift_fn l + (2 * g - 2) * (P.restricted_degree l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : dual_algebraic_closure_Q) = 1 ∧ ∃ k, exists_kappa_theta_inequality v X b n₀ n₁ (map_4 e (c k)) (up q) J u
          (t * (R l * index_shift_fn l + (2 * g - 2) * (P.restricted_degree l - Real.log (l N₀.factorial))))

def linear_independence_height_upper_bound : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ), admissible_growth c ∧ admissible_growth c' ∧
  ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, A = c (g, d, N₀, J) ∧ 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, A' = c' (g, d, N₀, J, m) ∧
   induction_on_degree fun F K _ _ _ _ _ _ C =>
  universally_over_number_fields fun E _ _ _ => ∀ (Y : Frame dual_algebraic_closure_Q K) (n₀ n₁ s r : ℕ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), is_rational_over F ≤ is_rational_over E → finrank ℚ F ≤ d →
  genus_2 dual_algebraic_closure_Q K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → MainHypothesis C g n₀ n₁ N₀ Y b e A₀ →
  galois_compatible_bounded_structure F b u η → main_height_bound_property_scheme_height_bounds g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, integral_approximation_valuation_approximation_2 C Y g l J (R l)) →
  Submodule.span dual_algebraic_closure_Q (.range f) = Y.R m 0 → good_reduction_structure_main_approximation_theorem C Y m f γ γ' → atom_2 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * index_shift_fn l) + (2 * g - 2) * safe_pair_index F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + safe_pair_index F + 1))

end
end main_approximation_theorem

section
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem IsDedekindDomain
open scoped Classical

def existence_good_frame_and_approximation : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × positive_real → ℝ), admissible_growth c ∧ admissible_growth c₀ ∧ admissible_growth c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : integral_data F K n), genus_2 dual_algebraic_closure_Q K = g →
    ∃ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      MainHypothesis C g n₀ n₁ N₀ X b e A₀ ∧ diophantine_approximation_main_3 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' a : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (u : Fin r → Fin s → dual_algebraic_closure_Q), (∀ j, mv_poly_size (p j) ≤ a) →
        has_rational_expansion p b u → ∀ ε > 0,
        main_height_bound_property_scheme_height_bounds g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + c' (g, n, J, m, a, mk_positive_real ε))

def existence_frame_with_height_bound : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × positive_real → ℝ), admissible_growth c ∧ admissible_growth c₀ ∧ admissible_growth c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → 
  ∃ A : ℝ, A = c' (g, n, J, d, m, mk_positive_real ε) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
    (C : integral_data F K n), finrank ℚ F ≤ d → genus_2 dual_algebraic_closure_Q K = g → ∃ (Y : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V : ℝ),
      frame_branch_points_bound C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ diophantine_approximation_main_3 Y b g ((N₀ + 1) ^ 2) V ∧ universally_over_number_fields fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          is_rational_over F ≤ is_rational_over E → (∀ l, integral_approximation_valuation_approximation_2 C Y g l J (R l)) →
          LinearIndependent dual_algebraic_closure_Q f → Submodule.span dual_algebraic_closure_Q (.range f) = Y.R m 0 → good_reduction_structure_main_approximation_theorem C Y m f γ γ' →
            atom_2 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * index_shift_fn l) + (2 * g - 2 + ε) * safe_pair_index F) / finrank ℚ F + ε * C.H) + A)

def counting_function_upper_bound_scheme_height_bounds : Prop := ∃ c : ℕ × ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧
  ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, A = c (g, d, m, mk_positive_real ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : smooth_proper_integral_curve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, scheme_height_bound_property C (l.valuation F).valuationSubring s ∧ genus_slope_function g s ≤ r l) →
    frame_degree C m - frame_degree C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

def parametric_height_bound_scheme (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], smooth_proper_integral_curve F → ℝ → ℝ → Prop) : Prop :=
  ∃ c : ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧ ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, A = c (g, d, mk_positive_real ε) ∧
    ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def counting_function_pair_bound : Prop := parametric_height_bound_scheme fun g _ _ _ C _ e =>
  height_sum_bound_scheme_height_bounds C ((2 * g + 1) / (g - 1) * (frame_degree C 2 - frame_degree C 1) + e) ∧
    4 * (g - 1) * frame_degree C 1 ≤ g * (frame_degree C 2 - frame_degree C 1) + e

def specialized_bound_existence : Prop := ∃ c : ℕ → ℕ, admissible_growth c ∧ ∀ g, matrix_step_function_data_structure.field_setup.main_property_statement g 7 17 (c g)

end

namespace diophantine_approximation_main_3
open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

def frame_element_power_bound : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, admissible_growth c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ bounded_frame_property N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ), ∀ φ ∈ X.R w 0,
  tree_truncation_data v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → bounded_dependence_structure v b (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → bounded_dependence_structure v b (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ i)) (w * i) 1 A)

def complex_embedding_frame_bound : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, admissible_growth c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ bounded_frame_property N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  tree_truncation_data (fun a => ‖χ (algebraMap dual_algebraic_closure_Q K a)‖) X b N w φ → eventually_proj_converges (fun a => ‖χ (algebraMap dual_algebraic_closure_Q K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap dual_algebraic_closure_Q K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def complex_integral_min_ratio_bound_diophantine_approximation_main_8 : Prop := ∃ c' : positive_real → ℝ, admissible_growth c' ∧
  ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c' (mk_positive_real δ) ∧ ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def diophantine_approximation_bound_diophantine_approximation_main_8 : Prop := ∃ c : ℕ × ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧
  ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c (N₀, N, w, mk_positive_real δ) ∧ bounded_frame_property N₀ N w fun K _ _ X _ b => ∀ (σ : dual_algebraic_closure_Q →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, tree_truncation_data (fun a => ‖σ a‖) X b N w φ → eventually_proj_converges (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → lindelof_integral σ w ((q : dual_algebraic_closure_Q) • φ) X.x ≤ 1

def place_height_bound : Prop := ∃ c : ℕ → ℝ, admissible_growth c ∧
  ∀ N₀ : ℕ, ∃ A : ℝ, A = c N₀ ∧ universally_over_number_fields fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ eventually_proj_converges v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def extension_matrix_bound : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧
  ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ, A = c (N₀, N, w, r, mk_positive_real ε) ∧
  induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (f : Fin r → K),
  frame_branch_points_bound C X b N₀ → LinearIndependent dual_algebraic_closure_Q f → Submodule.span dual_algebraic_closure_Q (.range f) = X.R w 0 → ∃ Z : Finset dual_algebraic_closure_Q,
    universally_over_number_fields fun E _ _ _ => is_rational_over F ≤ is_rational_over E → (∀ a ∈ Z, is_rational_over E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), matrix_valuation_structure {y | C.is_fixed E y} X w f γ γ' ∧
        T.sum_phi (fun v => -Real.log (sup_weighted_function_def v X b N w f)) ≤ atom_2 γ γ' + finrank ℚ E * (ε * ht b + A)

def frame_volume_bound : Prop := ∃ c : ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧
  ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c (N₀, g, mk_positive_real ε) ∧ frame_invariant_predicate fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : integral_data F K n)
  (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V : ℝ), (∀ y, P.is_fixed F y ↔ y ∈ Set.range j) → frame_branch_points_bound P X b N₀ →
    scheme_height_bounds.diophantine_approximation_main_3 X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ height_one_set C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end diophantine_approximation_main_3

namespace main_arithmetic_geometry_results
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem

def combined_volume_place_bound : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × positive_real → ℝ), admissible_growth c ∧ admissible_growth c₀ ∧ admissible_growth c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c' (g, n, mk_positive_real ε) ∧
   ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : integral_data F K n), genus_2 dual_algebraic_closure_Q K = g →
  ∃ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V₁ V₂ : ℝ) (Z : Finset dual_algebraic_closure_Q), frame_branch_points_bound C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ bounded_by_Q X b (33 * N₀ ^ 2) 1 V₁ ∧ bounded_by_Q X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ universally_over_number_fields fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, is_rational_over E a) → (∀ v ∈ S, thin_condition g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def nonarchimedean_log_shift : Prop := ∃ c : ℕ × ℕ → ℕ, admissible_growth c ∧
  ∀ g N₀ : ℕ, ∃ M : ℕ, M = c (g, N₀) ∧ M ≠ 0 ∧ induction_on_degree fun _ K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s : ℕ)
  (b : Fin s → dual_algebraic_closure_Q) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (y : ℝ), frame_branch_points_bound C X b N₀ → IsNonarchimedean v → basis_change_with_det_bound g v X y →
    thin_condition g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def scaled_volume_membership_bound_main_arithmetic_geometry_results : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × positive_real → ℝ, admissible_growth c ∧
  ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ, A = c (N₀, N, w, g, mk_positive_real ε) ∧
  diophantine_approximation_main_3.frame_invariant_predicate fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : integral_data F K n) (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q)
    (V : ℝ), genus_2 dual_algebraic_closure_Q K = g → (∀ y, P.is_fixed F y ↔ y ∈ Set.range j) → frame_branch_points_bound P X b N₀ → bounded_by_Q X b N w V →
      finrank ℚ F * (V + A) ∈ height_one_set C w ∧ ∀ h ∈ height_one_set C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end main_arithmetic_geometry_results

namespace matrix_step_function_data_structure
open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

def existence_of_frame_data : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ × ℕ × ℕ → ℝ), admissible_growth c ∧ admissible_growth c₀ ∧
  ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), N = c (g, n, n₀, n₁) ∧ A = c₀ (g, n, n₀, n₁) ∧ 0 ≤ A ∧
  induction_on_degree n fun F K _ _ _ _ _ C => genus_2 dual_algebraic_closure_Q K = g → ∃ (L : ℕ) (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q)
    (e : ∀ w, Fin (dim g w) → K), frame_branch_basis_condition g n₀ n₁ N L C.z X b e ∧ MainHypothesis C g n₀ n₁ N X b e A

namespace field_setup

def indexed_bundle_construction : Prop := ∃ c : ℕ × ℝ × positive_real → ℝ, admissible_growth c ∧
  ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  main_property_statement g n₀ n₁ A → 2 ≤ m → 0 < ε → ∀ a : ℕ, (∀ j, mv_poly_size (p j) ≤ a) →
  ∃ A₂ : ℝ, A₂ = c (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, mk_positive_real ε) ∧ induction_on_degree n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame dual_algebraic_closure_Q K)
    (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → dual_algebraic_closure_Q) (f₁ : Fin g → K) Z V,
      frame_branch_basis_condition g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → good_frame_existence_condition X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → has_rational_expansion p b u →
        main_height_bound_property_scheme_height_bounds g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end field_setup
end matrix_step_function_data_structure

end bounded_height_framework.scheme_height_bounds

namespace bounded_height_framework.algebraic_independence_bounding
open scheme_height_bounds main_approximation_theorem reduced_basis_valuation

def trivial_instances : Prop := main_hypotheses_bundle_main_approximation_theorem → multi_target_approximation_height_bound
def degree_bounded_extension_from_main_hypotheses : Prop := main_hypotheses_bundle_main_approximation_theorem → degree_bounded_field_extension
def bounded_degree_factorial_divisor : Prop := nonvanishing_polynomial_replacement
def finite_place_support_from_double_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → degree_bounded_field_extension → finite_place_support_bound
def triple_to_quadruple_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → main_theorem_hypotheses_bundle_main_approximation_theorem_2 → finite_place_support_bound → auxiliary_point_height_bound
def computable_function_property_implication : Prop := ∀ G : ℕ → ℕ, Computable G → boundary_divisor_structure.schmidt_bass_condition G → bounded_height_derivative_approximation
def derivative_approx_to_injective_approx_implication : Prop := bounded_height_derivative_approximation → bounded_height_derivative_approximation_injective
def field_ext_to_algebraic_approx_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → degree_bounded_field_extension → bounded_height_derivative_approximation_injective → bounded_height_derivative_approximation_algebraic
def schwarz_lemma_step : Prop := bounded_height_derivative_approximation_algebraic → nonvanishing_polynomial_replacement → main_approximation_theorem.represents → bounded_degree_approximation_existence_main_approximation_theorem
def polynomial_integral_bounds : Prop := Val.entropy_admissibility → main_approximation_theorem.bundled_prop_structure_with_evaluation_and_reduction → existence_of_recurrence_for_frame_elements → frame_polynomial_height_bound
def long_chain_to_extension_height_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → frame_extension_data_bundle → local_determinant_bound → frame_polynomial_height_bound → extension_field_height_bound
def eight_hypothesis_to_perturbation_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → Val.entropy_admissibility → main_approximation_theorem.bundled_prop_structure_with_evaluation_and_reduction → height_bound_property_main_approximation_theorem_3 → perturbation_property_basic → perturbation_property_matrix_approximation → multi_target_approximation_height_bound → genus_two_solution_existence
def implication_chain_f_transcendence_main_implications_3 : Prop := main_hypotheses_bundle_main_approximation_theorem → main_theorem_hypotheses_bundle_main_approximation_theorem_2 → finite_place_support_bound → genus_two_solution_existence → nonarchimedean_valuation_bound_main_approximation_theorem
def implication_chain_g_transcendence_main_implications_3 : Prop := main_hypotheses_bundle_main_approximation_theorem → main_theorem_hypotheses_bundle_main_approximation_theorem_2 → main_approximation_theorem.bundled_prop_structure_with_evaluation_and_reduction → main_inductive_statement_main_approximation_theorem → partial_sum_bound_prop → auxiliary_point_height_bound → extension_field_height_bound →
  nonarchimedean_valuation_bound_main_approximation_theorem → linear_independence_height_upper_bound
def implication_chain_h_transcendence_main_implications : Prop := main_hypotheses_bundle_main_approximation_theorem → main_approximation_theorem.bundled_prop_structure_with_evaluation_and_reduction → bounded_degree_approximation_existence_main_approximation_theorem → linear_independence_height_upper_bound → existence_good_frame_and_approximation → existence_frame_with_height_bound
def implication_chain_i_transcendence_main_implications : Prop := diophantine_approximation_main_3.cone_hypotheses → diophantine_approximation_main_3.diophantine_approximation_bound_diophantine_approximation_main_8
def implication_chain_j_transcendence_main_implications : Prop := diophantine_approximation_main_3.cone_hypotheses → diophantine_approximation_main_3.diophantine_approximation_bound_diophantine_approximation_main_8 → diophantine_approximation_main_3.extension_matrix_bound
def implication_chain_k_transcendence_main_implications : Prop := diophantine_approximation_main_3.cone_hypotheses → diophantine_approximation_main_3.extension_matrix_bound → diophantine_approximation_main_3.frame_volume_bound
def implication_chain_l_transcendence_main_implications : Prop := diophantine_approximation_main_3.cone_hypotheses → diophantine_approximation_main_3.bounded_symbol_existence_property → height_set_well_defined → diophantine_approximation_main_3.frame_volume_bound → bounded_degree_bivariate_factorization →
  existence_frame_with_height_bound → counting_function_upper_bound_scheme_height_bounds
def implication_chain_m_transcendence_main_implications : Prop := diophantine_approximation_main_3.cone_hypotheses → main_arithmetic_geometry_results.nonarchimedean_log_shift
def five_hypothesis_implication_chain_n : Prop := diophantine_approximation_main_3.cone_hypotheses → ultraproduct_transfer_framework.entropy_admissibility → frame_polynomial_height_bound → diophantine_approximation_main_3.extension_matrix_bound → main_arithmetic_geometry_results.scaled_volume_membership_bound_main_arithmetic_geometry_results
def eight_hypothesis_implication_chain_o : Prop := diophantine_approximation_main_3.cone_hypotheses → height_set_well_defined → main_arithmetic_geometry_results.minimal_prime_valuation_bound → bounded_degree_bivariate_factorization → main_arithmetic_geometry_results.combined_volume_place_bound → main_arithmetic_geometry_results.nonarchimedean_log_shift → main_arithmetic_geometry_results.scaled_volume_membership_bound_main_arithmetic_geometry_results →
  counting_function_pair_bound
def two_hypothesis_implication_chain_p : Prop := Loc.hypotheses → specialized_bound_existence
def four_hypothesis_implication_chain_q : Prop := specialized_bound_existence → matrix_step_function_data_structure.finite_intermediate_fields → matrix_step_function_data_structure.existence_of_frame_data → matrix_step_function_data_structure.field_setup.indexed_bundle_construction → existence_good_frame_and_approximation
def four_hypothesis_conjunction_triple : Prop := finiteness_and_characterization_property → global_height_conjecture → counting_function_upper_bound_scheme_height_bounds → counting_function_pair_bound → reduction_axioms ∧ computable_linear_bound_exists ∧ computable_prime_sum_bound_exists

end bounded_height_framework.algebraic_independence_bounding
