module
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_specialization
open diophantine_approximation_height_bounds NumberField Height Real Module MvPolynomial

def eval_ratio_polynomial (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure implicit_function_data_main_multivariable_approximation (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  finsupp_from_box : ℕ
  pseudo_rank_sum : ℕ
  adjoin_subalgebra : Fin finsupp_from_box → Fin (P.M + 1)
  s : Fin finsupp_from_box → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin finsupp_from_box → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with adjoin_subalgebra t = b, eval_ratio_polynomial P b (r t * s t) = den
  c : Fin finsupp_from_box → Fin N → Fin pseudo_rank_sum → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin finsupp_from_box → Fin pseudo_rank_sum → Fin m → Fin P.n → P.K
  expand : ∀ t i, eval_ratio_polynomial P (adjoin_subalgebra t) (s t) * (f i / P.x (adjoin_subalgebra t) ^ k) =
    ∑ a, eval_ratio_polynomial P (adjoin_subalgebra t) (c t i a) * ∏ l, P.determinant_ratio (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    eval_ratio_polynomial P (adjoin_subalgebra t) (s t * P.g j ^ n) * u t a l i = eval_ratio_polynomial P (adjoin_subalgebra t) p ∧
    eval_ratio_polynomial P (adjoin_subalgebra t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = eval_ratio_polynomial P (adjoin_subalgebra t) p'

def log_abs_norm_algebraic_height_and_house_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def bad_finite_place_condition (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure height_bound_property_height_bound_specialization {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (option_condition : FinitePlace F → Prop) (indicator_threshold_function : Fin m → InfinitePlace F → B)
    (hb_result : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (indicator_threshold_function l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (hb_result l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ option_condition w → ∀ l i, w (U (hb_result l w) i) = 1

def homogeneous_vanishing (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def eval_ratio_polynomial_multiplicative : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.decomposition_property m k (f i)) → Nonempty (implicit_function_data_main_multivariable_approximation P m k f)

def specialization_height_bound_height_bound_specialization : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → implicit_function_data_main_multivariable_approximation P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.determinant_ratio (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.determinant_ratio (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (indicator_threshold_function : Fin m → InfinitePlace F → Fin n) (hb_result : Fin m → FinitePlace F → Fin n),
        height_bound_property_height_bound_specialization k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.determinant_ratio (u a)))
          (fun a i => z.val (u a i)) (bad_finite_place_condition P fun b => z.val (P.x b)) indicator_threshold_function hb_result

def product_absolute_values_2 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (option_condition : FinitePlace F → Prop)
  (indicator_threshold_function : Fin m → InfinitePlace F → B) (hb_result : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | option_condition w}.Finite → height_bound_property_height_bound_specialization k R y x J U option_condition indicator_threshold_function hb_result →
  logHeight y ≤ k * logHeight x + ∑ l, height_sum_diophantine_approximation_framework_2_2 J U (indicator_threshold_function l) (hb_result l) + m * (∑ᶠ (w) (_ : option_condition w), log_abs_norm_algebraic_height_and_house_bound w) +
    (m + 2) * finrank ℚ F * log R

def bad_place_height_formula : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.height_from_valuations y = (∑ᶠ (w) (_ : bad_finite_place_condition P y w), log_abs_norm_algebraic_height_and_house_bound w) / finrank ℚ F ∧ 0 ≤ P.height_from_valuations y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | bad_finite_place_condition P y w}.Finite)

def approximation_bound_exists_height_bound_specialization : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), height_upper_bound_property_diophantine_approximation_framework_2 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.FinitelyGeneratedSubalgebra f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.height_bound_property m k U d ε fun L => m * (err C L / d) + C'

def main_implication_chain_height_bound_specialization : Prop := eval_ratio_polynomial_multiplicative → specialization_height_bound_height_bound_specialization → product_absolute_values_2 → bad_place_height_formula → approximation_bound_exists_height_bound_specialization

def secondary_implication_height_bound_specialization_3 : Prop := bad_place_height_formula → approximation_bound_exists_height_bound_specialization → height_bound_to_roth ∧ single_degree_to_roth

def height_lower_bound_existence_height_bound_specialization : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.decomposition_property 1 0 (f i)) ∧ ∀ U : P.FinitelyGeneratedSubalgebra f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.height_bound_property 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ normalized_varying_places_height x + err (log |(discr F : ℝ)|)

def final_implication_height_bound_specialization_2 : Prop := height_lower_bound_existence_height_bound_specialization → arith_definability_transfer

def points_condition : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → homogeneous_vanishing P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def prime_condition_height_bound_specialization : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure generating_tuple_data {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  e_zero_eq_one_antisymmetric_bilinear_lattice : e 0 = 0
  x_inl_formula : ∀ b, P.x b = ι (γ b) * z (e b)
  surjective_cover : ∀ i, ∃ b, e b = i
  algebraMap_mem_V_iff_mem_O : ∀ b c, ι c ∈ P.adjoin_subalgebra b
  empty : ∀ j, P.g j = 1
  generic_matrix_determinant_polynomials_and_computability : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.shift_deriv j (z i.succ.castSucc) = if i = j then 1 else 0

def model_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (generating_tuple_data P (rename (Fin.cast (congrArg (· + 2) h)) F))

def residue_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : generating_tuple_data P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.decomposition_property 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def glue_condition_2 : Prop := points_condition → prime_condition_height_bound_specialization → model_condition → residue_condition → conjecture_C_diophantine_approximation_framework_2

theorem main_consequence_height_bound_specialization (cover : eval_ratio_polynomial_multiplicative) (lift_growth_bounds_height_bound_implication_chain : specialization_height_bound_height_bound_specialization) (sum : product_absolute_values_2) (count : bad_place_height_formula)
    (triple_from_pair : main_implication_chain_height_bound_specialization) (multi_inequality_chain_2 : secondary_implication_height_bound_specialization_3) : height_bound_to_roth ∧ single_degree_to_roth :=
  multi_inequality_chain_2 count (triple_from_pair cover lift_growth_bounds_height_bound_implication_chain sum count)

theorem pair_glue_result (pair : height_lower_bound_existence_height_bound_specialization) (glue : final_implication_height_bound_specialization_2) : arith_definability_transfer := glue pair

theorem final_implication_height_bound_specialization_3 (points : points_condition) (prime : prime_condition_height_bound_specialization) (model : model_condition)
    (residue : residue_condition) (glue : glue_condition_2) : conjecture_C_diophantine_approximation_framework_2 := glue points prime model residue

end bounded_height_framework.V.height_bound_specialization
