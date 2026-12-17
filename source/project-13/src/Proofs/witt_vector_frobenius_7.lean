import Proofs.sieve_structured_set
import Proofs.witt_vector_teichmuller
import Proofs.over_predicate_closure
import Proofs.sweep_map_exactness
import Proofs.coevaluation_restriction_lift
import Proofs.minkowski_approximation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime]

def inverse_iterate_frobenius (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p D).symm t
def inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ :=
  Units.map (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p D).symm.toMonoidHom t

def cauchy_seq_witt_vector (p : ℕ) {L : Type} [valued_complete_lattice L] (x : ℕ → step_function_structure_entropy_decomposition_determinant L) (y : step_function_structure_entropy_decomposition_determinant L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (x D) y (c / (p : ℝ) ^ D)

abbrev witt_vector_finsupp (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ witt_vector_over_Zp p
def witt_vector_finsupp.witt_vector_is_unit_coeff (v : witt_vector_finsupp p) : Prop := ∃ l, IsUnit (v l)
def witt_vector_finsupp.sub_module_monotone_structure (n : ℕ) (v v' : witt_vector_finsupp p) : Prop := ∀ l, (p : witt_vector_over_Zp p) ^ n ∣ v l - v' l
def witt_vector_of_poly {m : ℕ} (a : finsupp_zmod_p_pow p m) : witt_vector_finsupp p := a.mapRange (fun x => (x.val : witt_vector_over_Zp p)) (by simp)
def apply_g_to_sum {m : ℕ} (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) : witt_vector_finsupp p :=
  v.sum fun l x => x • witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds l))
def witt_vector_word_sum {m : ℕ} (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : witt_vector_finsupp p :=
  (u.map fun l => WittVector.teichmuller p l.2 • witt_vector_of_poly l.1).sum
def map_second_component_frobenius {m : ℕ} (D : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  u.map fun l => (l.1, inverse_iterate_frobenius D l.2)

section Abstract
variable {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

def asymptotic_equidistribution_prop : Prop := ∀ u u' : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ l ∈ u, l.1 0 = 0) →
    (∀ l ∈ u', l.1 0 = 0) →
  (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) (witt_vector_word_sum u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (X.power_2 D (map_second_component_frobenius D u)) (X.power_2 D (map_second_component_frobenius D u')) (c / (p : ℝ) ^ D)

def witt_vector_word_cauchy : Prop := ∀ u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  witt_congruence_pair (X.power_2 D (map_second_component_frobenius D u)) (X.power_2 D' (map_second_component_frobenius D' u)) (c / (p : ℝ) ^ D)

structure witt_vector_limit_structure where
  pt : witt_vector_finsupp p → Ω.F
  word : ∀ (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) w, (∀ l ∈ u, l.1 0 = 0) → (witt_vector_word_sum u).sub_module_monotone_structure (m + 1) w →
    cauchy_seq_witt_vector p (fun D => X.power_2 D (map_second_component_frobenius D u)) (pt w)
  move : ∀ (g : transfer_structure_congruence p m) (w : witt_vector_finsupp p), w 0 = 0 → g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 → map_scalar_mult g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (apply_g_to_sum g w)
  normalized_weyl_element : ∀ a (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (w : witt_vector_finsupp p), a ≠ 0 → w 0 = 0 →
    cauchy_seq_witt_vector p (fun D => units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * w a)))

structure line_structure extends witt_vector_limit_structure X where
  line : witt_vector_finsupp p → ℕ → Ω.F
  congr : ∀ (v v' : witt_vector_finsupp p) j, v 0 = 0 → v' 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
      v.sub_module_monotone_structure (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : finsupp_zmod_p_pow p m) j, a 0 = 0 → is_initial_value a → j ≤ m + 1 → line (witt_vector_of_poly a) j = X.ζ (span_scaled_element a j)
  witt_unit_coeff : ∀ (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) j, v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
      g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 →
    map_scalar_mult g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (apply_g_to_sum g v) j
  witt_unit_coeff_prop : ∀ a (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (v : witt_vector_finsupp p) j, a ≠ 0 → v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
    cauchy_seq_witt_vector p (fun D => units_to_order_iso ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * v a)) j)
  swap : ∀ (g : transfer_structure_congruence p m) (i : ℕ) (v : witt_vector_finsupp p) j, v 0 = 0 → v i = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
    (∀ l, g.1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  line_condition : ∀ (v : witt_vector_finsupp p) j, v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
      X.Over {N | condition_at_index 1 0 N} (line v j)
  val_add_lattice : ∀ (v : witt_vector_finsupp p) j, v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
    (line v j ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) =
        pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))
end Abstract

def forall_odd_prime_implies (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ}, equivariant_zeta_structure m Ω κ →
    Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ), p ≠ 2 → Q X

def p_adic_separation_and_convergence : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, witt_congruence_pair (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, cauchy_seq_witt_vector p x y) ∧
  (∀ y y', cauchy_seq_witt_vector p x y → cauchy_seq_witt_vector p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.top_val = 1 → 0 ≤ c → witt_congruence_pair y y' c → dist y y' ≤ c

def transvection_special_linear : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A]
    [DecidableEq A]
  (Q : Matrix A A (witt_vector_over_Zp p) → Prop), (∀ a b (c : ℤ), a ≠ b →
      Q (Matrix.transvection a b (c : witt_vector_over_Zp p))) →
  (∀ a (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ), Q (Matrix.diagonal
      (Function.update 1 a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : witt_vector_over_Zp p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : witt_vector_over_Zp p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g

def matrix_linear_independence_determinant : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A]
    [Fintype σ]
  (w : Matrix σ A (witt_vector_over_Zp p)), matrix_submodule_retraction w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (witt_vector_over_Zp p)),
      g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l

def witt_vector_ghost_map_congruence : Prop := p_adic_separation_and_convergence → forall_odd_prime_implies fun X => asymptotic_equidistribution_prop X → witt_vector_word_cauchy X →
    Nonempty (witt_vector_limit_structure X)
def transfer_nonempty_to_line_bundle : Prop := p_adic_separation_and_convergence → transvection_special_linear → matrix_linear_independence_determinant →
  forall_odd_prime_implies fun X => Nonempty (witt_vector_limit_structure X) → Nonempty (line_structure X)

section Rule
variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def teichmuller_column_update_algebraic_number_theory_minkowski_3 {A σ : Type} [DecidableEq A] (l : A) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (w : Matrix σ A (witt_vector_over_Zp p)) :
    Matrix σ A (witt_vector_over_Zp p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * w α k else w α k

def tor_semi_invariance_property (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n) {A : Type} [Fintype A] [DecidableEq A]
    (Z : A → product_finite_type → ZMod (p ^ n))
    (l : A) (N : filtration_pair W.M) : Prop :=
  (∀ a, N.good_matrix_predicate (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_over_Zp p)) a (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ),
      matrix_submodule_retraction w →
    cauchy_seq_witt_vector p (fun D => units_to_order_iso (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t)) • ξ Z w a) (ξ Z (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w) a)

structure xi_structure (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a,
      uniform_random_variable (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → product_finite_type → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_over_Zp p)) a,
        uniform_random_variable (fun ω α => Z α ω) →
    uniform_random_variable (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → matrix_submodule_retraction w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → witt_vector_over_Zp p)) a
  r_equivariance_under_sl2z : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a
    (g : exists_renaming_subgroup), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → g • ξ Z w a = ξ (fun α => loc_rename g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w w' : Matrix σ A (witt_vector_over_Zp p)) a,
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → (∀ α l, (p : witt_vector_over_Zp p) ^ n ∣ w α l - w' α l) → ξ Z w a =
        ξ Z w' a
  normalized_weyl_element : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (l : A),
      uniform_random_variable (fun ω α => Z α ω) →
    ∃ N, tor_semi_invariance_property ζ ξ Z l N
  exists_independent_single_family : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → product_finite_type → ZMod (p ^ n)),
    uniform_random_variable (fun ω α => Z α ω) → uniform_random_variable (fun ω α => Z' α ω) → ∃ V : B → product_finite_type → ZMod (p ^ n),
      uniform_random_variable (fun ω α => Sum.elim Z V α ω) ∧ uniform_random_variable (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, tor_semi_invariance_property ζ ξ (Sum.elim Z V) (.inr b) N ∧
          tor_semi_invariance_property ζ ξ (Sum.elim Z' V) (.inr b) N
  shear_map : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ZMod (p ^ n)),
    α ≠ γ → uniform_random_variable (fun ω α => E α ω) → (∀ k, tag_of (fun j => a (α, j)) (k + i) ≤
        tag_of (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule

section System
variable [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : zeta_function_structure D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)

def xi_special_property (ξ : morphism_family_type W (m + 1)) : Prop :=
  xi_structure (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ ∧
      ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, tor_semi_invariance_property (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ
        (Function.update (fun k => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) l
            (teichmuller_rep_eval ι (∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m))) l N ∧
      N.up = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (to_subspace_family (∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) : finsupp_zmod_p_pow p m)) ∧ N.eval_composed_with_w_nonzero =
          S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) (i l))

def full_level_property (ξ : morphism_family_type W (m + 1)) : Prop :=
  xi_special_property S U lam m ξ ∧ good_morphism_structure (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U))

def truncation_compatibility_algebraic_number_theory_minkowski (ok : ∀ {A : Type}, (A → witt_vector_over_Zp p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : morphism_family_type W (m + 1)) (index_map_x : morphism_family_type W (o + 1)),
      full_level_property S U lam m ξ →
    full_level_property S U lam o index_map_x → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → product_finite_type → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (witt_vector_over_Zp p)), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ok (w ()) →
      index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
                   ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def two_column_witt_vector {A : Type} (w : A → witt_vector_over_Zp p) : Prop := ∃ (a b : A) (c : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), a ≠ b ∧ w a = 1 ∧
  w b = (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end System

def dense_subring_predicate_quantifier (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}, zeta_function_structure D →
    Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W) (S : zeta_function_structure D)
      (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam → Q S U lam m

def line_equivariance_under_homomorphism_algebraic_number_theory_minkowski_3 : Prop := p_adic_separation_and_convergence → dense_subring_predicate_quantifier fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (κ : ℝ) (X : equivariant_zeta_structure m Ω κ) (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2)
      (hφ : finite_strict_complete_distance.preserves_length φ)
    (Λ : line_structure X) (h : exists_renaming_subgroup) (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) (j : ℕ),
    (∀ N, fg_or_eventually N → map_field_element hφ (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) → v 0 = 0 → v.witt_vector_is_unit_coeff → j ≤ m + 1 →
        g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 →
    map_scalar_mult g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → loc_rename h (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) = teichmuller_rep_eval ι (g.1 (single_finsupp_probabilistic_independence_bounds l))) →
    h • map_field_element hφ (Λ.line v j) = map_field_element hφ (Λ.line (apply_g_to_sum g v) j)

def main_implication_chain_algebraic_number_theory_minkowski_6 : Prop := p_adic_separation_and_convergence → line_equivariance_under_homomorphism_algebraic_number_theory_minkowski_3 →
    (forall_odd_prime_implies fun X => Nonempty (line_structure X)) →
  dense_subring_predicate_quantifier fun S U lam m => ∃ ξ, xi_special_property S U lam m ξ

def xi_predicate_quantifier (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}, greedy_basis_inductive W n →
    morphism_family_type W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n)
      (κ : ℝ), 0 < n → p ≠ 2 →
    global_zeta_properties ζ κ → xi_structure ζ ξ → Q ζ ξ κ

def matrix_and_xi_implication_algebraic_number_theory_minkowski_3 : Prop := transvection_special_linear → matrix_linear_independence_determinant → xi_predicate_quantifier fun _ ξ _ =>
    approximation_existence_algebraic_number_theory_minkowski ξ
def xi_property_implies : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun ζ ξ κ => approximation_existence_algebraic_number_theory_minkowski ξ → good_morphism_structure ζ ξ κ
def bounded_ratio_implication_algebraic_number_theory_minkowski : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun ζ ξ κ => good_morphism_structure ζ ξ κ → ∀ κ₁ l,
    minkowski_functional_axioms ζ κ κ₁ l → lipschitz_condition_algebraic_number_theory_minkowski ξ l
def leaf_hypothesis : Prop := p_adic_separation_and_convergence → dense_subring_predicate_quantifier fun S U lam m => truncation_compatibility_algebraic_number_theory_minkowski S U lam m two_column_witt_vector
def trivial_section_implies_trivial : Prop := dense_subring_predicate_quantifier fun S U lam m => truncation_compatibility_algebraic_number_theory_minkowski S U lam m two_column_witt_vector →
    truncation_compatibility_algebraic_number_theory_minkowski S U lam m fun _ => True
def action_property : Prop := dense_subring_predicate_quantifier fun {p} _ _ _ _ S U lam m =>
    (∀ o, ∃ index_map_x, full_level_property S U lam o index_map_x) →
  (truncation_compatibility_algebraic_number_theory_minkowski S U lam m fun _ => True) → ∀ ξ, full_level_property S U lam m ξ →
    frobenius_convergence_condition (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U))
def limit_transfer_property_algebraic_number_theory_minkowski_3 : Prop := p_adic_separation_and_convergence → xi_predicate_quantifier fun ζ ξ κ => approximation_existence_algebraic_number_theory_minkowski ξ → good_morphism_structure ζ ξ κ →
    frobenius_convergence_condition ζ ξ κ →
  pull_inequality_condition ξ κ
def fibre_transfer_hypothesis : Prop := xi_predicate_quantifier fun ζ ξ κ => good_morphism_structure ζ ξ κ → pull_inequality_condition ξ κ → convex_combination_bound_algebraic_number_theory_minkowski ξ κ
def inc_property : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (c : Core W) (n : ℕ)
    (ζ : greedy_basis_inductive c.W' n)
  (ξ : morphism_family_type c.W' n) (κ : ℝ), (xi_structure ζ ξ → xi_structure (restrict_coeval c ζ) fun Z w a =>
      c.map_2 (ξ Z w a)) ∧
    (frobenius_convergence_condition ζ ξ κ → frobenius_convergence_condition (restrict_coeval c ζ) (fun Z w a => c.map_2 (ξ Z w a)) κ)
def existence_property_algebraic_number_theory_minkowski : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (c : Core W)
    (D : dense_data_structure c.W') (S : zeta_function_structure D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam →
    ∃ ξ, full_conditions_bundle (restrict_coeval c (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1))) ξ (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) lam
def existence_implies_main_algebraic_number_theory_minkowski : Prop := existence_property_algebraic_number_theory_minkowski → sieve_decomposition_statement

theorem main_theorem_algebraic_number_theory_minkowski_7 (lim : p_adic_separation_and_convergence) (feasible_set_def : transvection_special_linear) (frame : matrix_linear_independence_determinant)
    (congr : forall_odd_prime_implies fun X => asymptotic_equidistribution_prop X) (cauchy_schwarz_pos_def : forall_odd_prime_implies fun X => witt_vector_word_cauchy X)
    (orbit : witt_vector_ghost_map_congruence)
    (line : transfer_nonempty_to_line_bundle) (multi_poly_index_map : line_equivariance_under_homomorphism_algebraic_number_theory_minkowski_3) (rule : main_implication_chain_algebraic_number_theory_minkowski_6) (transport : matrix_and_xi_implication_algebraic_number_theory_minkowski_3)
    (f_is_additive : xi_property_implies)
    (modulus : bounded_ratio_implication_algebraic_number_theory_minkowski) (leaf : leaf_hypothesis) (equiv_from_composition : trivial_section_implies_trivial) (action : action_property)
    (def_X : limit_transfer_property_algebraic_number_theory_minkowski_3)
    (fibre : fibre_transfer_hypothesis) (inc : inc_property) : existence_property_algebraic_number_theory_minkowski := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.prime_bound; omega
  have lines : forall_odd_prime_implies fun X => Nonempty (line_structure X) := fun p _ m Ω κ X h =>
    line lim feasible_set_def frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h)
        (cauchy_schwarz_pos_def p m Ω κ X h))
  have full : ∀ o, ∃ ξ, full_level_property S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim multi_poly_index_map lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, f_is_additive lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1
        (transport feasible_set_def frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : frobenius_convergence_condition (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) (m + 1)) ξ (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) :=
    action p c.W' D S U lam m hU hI ok full
      (equiv_from_composition p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).map_2 c
  have rule' := (inc p W c _ _ ξ (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U))).1 hξ.1.1
  have act' : frobenius_convergence_condition _ (fun Z w a => c.map_2 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : approximation_existence_algebraic_number_theory_minkowski fun Z w a => c.map_2 (ξ Z w a) :=
      transport feasible_set_def frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := f_is_additive lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have curry_pair : pull_inequality_condition (fun Z w a => c.map_2 (ξ Z w a)) _ :=
      def_X lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _
      (restrict_preserves_module_map_teichmuller_2 c (S.weighted_sum_is_homomorphism ok.pf ok.le)), curry_pair,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr curry_pair, tr, act'⟩

end bounded_height_framework.algebraic_number_theory_minkowski
