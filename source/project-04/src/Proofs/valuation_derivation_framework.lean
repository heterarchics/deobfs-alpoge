import Proofs.derivation_valuation_complex

noncomputable section
namespace bounded_height_framework.valuation_derivation_framework
open Classical bounded_height_framework.derivation_valuation_complex Polynomial IntermediateField

section
variable {p : ℕ} (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def surjective_valuation_structure (u : Valuation F Γ) : Prop := (∀ g, log_cubed_bound (u g) = 0) ∧ ∀ c : K, valuation_int_part (u (algebraMap K F c)) = 0

variable {K}
structure derivation_kernel_condition (D : Derivation K F F) : Prop where
  ker : ∀ g, D g = 0 → ∃ c : K, g = algebraMap K F c
  reg : ∀ u, surjective_valuation_structure K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1
  const : ∀ g : F, (∀ u, surjective_valuation_structure K u → u g ≤ 1) → ∃ c : K, g = algebraMap K F c

def resolution_approximation_system (p : ℕ) (K : Type) [Field K] [Algebra K F] (pseudo_rank_sum : Set F) (w : Valuation F Γ) (δ : F → F)
    (u : Valuation F Γ) : Prop :=
  (∀ g ∈ pseudo_rank_sum, (w g ≤ 1 → u g ≤ 1) ∧
    ∀ c : K, c ≠ 0 → u (g - algebraMap K F c) < 1 → w g = w (algebraMap K F c)) ∧
  ∀ g (c : K), c ≠ 0 → u (g - algebraMap K F c) < 1 → ∃ c' : K, u (δ g - algebraMap K F c') < 1 ∧
    w (algebraMap K F c' - δ (algebraMap K F c)) ≤ w p * w (algebraMap K F c)

variable {D : Derivation K F F}
def approximation_data_structure_inner_product_convergence (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) : Prop := ∃ c : K, c ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.kronecker_delta_index (valuation_int_part (S.w d g) * algebraMap K F c) ≤ S.kronecker_delta_index (D g / g) ∧
  ∀ κ : K, S.kronecker_delta_index (D g / g - algebraMap K F κ) < S.kronecker_delta_index (algebraMap K F κ) →
    S.kronecker_delta_index (valuation_int_part (S.w d g) * algebraMap K F c) = S.kronecker_delta_index (algebraMap K F κ)

structure Core {base : Set F} {pseudo_rank_sum : (F → F) → Set F} (C : Complex p K F D base pseudo_rank_sum) where
  core : C.V → Prop
  up : ∀ x, (C.S x).Dir
  list_sign_sum : ∀ x, Bool → (C.S x).Dir
  height : C.V → ℕ
  side : ∀ e e', C.Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨
    (core e.1 ∧ core e'.1 ∧ approximation_data_structure_inner_product_convergence (C.S e.1) e.2 ∧ ∃ b, e.2 = list_sign_sum e.1 b)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (C.S x).w d g < (C.S x).w d h
  marks : ∀ u, surjective_valuation_structure K u → (∃ g ∈ base, valuation_int_part (u g) ≠ 0) →
    ∃ x d, resolution_approximation_system p K (pseudo_rank_sum ((C.S x).δ d)) ((C.S x).w d) ((C.S x).δ d) u

structure elliptic_curve_data_valuation_derivation_framework (D : Derivation K F F) (α : K) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F α * x + 1
end

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
  (l : PadicAlgCl p → PadicAlgCl p)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def log_approximation_properties : Prop := (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : K)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : K)‖ * max ‖a‖ ‖b‖) ∧ ‖l p - 1‖ ≤ ‖(p : K)‖

variable {p}
def stabilized_up_to_n (c a : K) : Prop := ‖a‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖a‖)
def good_sequence_properties (c a ρ : K) : Prop := (stabilized_up_to_n c a ∨ a = 0) ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖

variable {F}
structure extended_structure_with_deg_bound (D : Derivation K F F) (z : F) (c : K) where
  v : K → K → Valuation F Γ
  u : K → Valuation F Γ
  thin : ‖c‖ < 1
  real : ∀ a ρ g, valuation_int_part (v a ρ g) = 0
  norm : ∀ a ρ (t : K), log_cubed_bound (v a ρ (ι t)) = Real.log ‖t‖
  gauss_sum_quadratic : ∀ a ρ, good_sequence_properties c a ρ → ∀ P : K[X],
    v a ρ (aeval ((z - ι a) / ι ρ) P) = P.support.sup fun n => v a ρ (ι (P.coeff n))
  T_r_determine_point : ∀ a ρ b σ, good_sequence_properties c a ρ → good_sequence_properties c b σ → ‖ρ‖ = ‖σ‖ → ‖a - b‖ ≤ ‖ρ‖ → v a ρ = v b σ
  place : ∀ a, stabilized_up_to_n c a → surjective_valuation_structure K (u a) ∧ valuation_int_part (u a (z - ι a)) = 1
  split : ∀ g, g ≠ 0 → ∃ P Q : K[X], (∀ a ρ, good_sequence_properties c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
    ∀ a, stabilized_up_to_n c a → ∃ t : K, ‖t‖ < 1 ∧ u a (g * aeval z Q / aeval z P - 1 - ι t) < 1
  dense : ∀ a ρ, good_sequence_properties c a ρ → ∀ g (t : K), t ≠ 0 → ∃ P Q : K[X],
    v a ρ (g - aeval z P / aeval z Q) < v a ρ (ι t)
  realized_L_lipschitz : ∀ a ρ, good_sequence_properties c a ρ → ∀ g, v a ρ (D g * ι ρ) ≤ v a ρ g * v a ρ (D z)

structure noether_normalization_data (D : Derivation K F F) (z : F) (c : K) extends extended_structure_with_deg_bound D z c where
  δ : K → F → F
  ap : ∀ a ρ, good_sequence_properties c a ρ → approximation_sequence p (v a ρ) (δ a)
  card_le_pow_self : ∀ a (t : K), δ a (ι t) = ι (t * l t)
  compat : ∀ a b ρ, good_sequence_properties c a ρ → good_sequence_properties c b ρ → ‖a - b‖ ≤ ‖ρ‖ →
    ∃ φ : F, ∀ g, v a ρ (δ b g - δ a g - φ * D g) ≤ v a ρ p * v a ρ g
  rational_linear_map_integrality : ∀ a b g, stabilized_up_to_n c b → u b g ≤ 1 → u b (δ a g) ≤ 1
  centre : ∀ a g, stabilized_up_to_n c a → u a (δ a g) ≤ u a g ∧ ∀ t : K, t ≠ 0 → u a (g - ι t) < 1 →
    ∃ t' : K, u a (δ a g - ι t') < 1 ∧ ‖t' - t * l t‖ ≤ ‖(p : K)‖ * ‖t‖

variable {l}
def noether_normalization_data.Germ {D : Derivation K F F} {z : F} {c : K} (H : noether_normalization_data l D z c) (b : Bool)
    (w : Valuation F Γ) : Prop := (b = false → c ≠ 0) ∧ ∀ g, g ≠ 0 → ∃ r : ℝ, r < 1 ∧ ∀ ρ, good_sequence_properties c 0 ρ →
      r < ‖if b then ρ else c / ρ‖ →
      log_cubed_bound (H.v 0 ρ g) = log_cubed_bound (w g) + valuation_int_part (w g) * Real.log ‖if b then ρ else c / ρ‖

def noether_normalization_data.nondegeneracy_condition_valuation_derivation_framework {D : Derivation K F F} {z : F} {c : K} (H : noether_normalization_data l D z c) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ (D z / (ι κ * if c = 0 then 1 else z) - 1) < 1

variable (l)
structure covering_data_divisor_valuation_covering_data (D : Derivation K F F) where
  V : Type
  finite : Finite V
  root : V
  S : V → complex_structure_derivation_valuation_complex p K F D
  I : Type
  z : I → F
  c : I → K
  H : ∀ i, noether_normalization_data l D (z i) (c i)
  mk_valuation_data_entropy_decomposition_determinant : (Σ x, (S x).Dir) → I × Bool
  inj : Function.Injective mk_valuation_data_entropy_decomposition_determinant
  surjective_cover : ∀ i b, (b = false → c i ≠ 0) → ∃ e, mk_valuation_data_entropy_decomposition_determinant e = (i, b)
  germ : ∀ e, (H (mk_valuation_data_entropy_decomposition_determinant e).1).Germ (mk_valuation_data_entropy_decomposition_determinant e).2 ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (H (mk_valuation_data_entropy_decomposition_determinant e).1).δ 0
  nondegeneracy_valuation : ∀ i, (H i).nondegeneracy_condition_valuation_derivation_framework
  two : ∀ x, ∃ t : Bool → (S x).Dir, ∀ d, c (mk_valuation_data_entropy_decomposition_determinant ⟨x, d⟩).1 ≠ 0 → ∃ b, d = t b
  conn : ∀ x, Relation.ReflTransGen (fun y y' => ∃ d d', (mk_valuation_data_entropy_decomposition_determinant ⟨y, d⟩).1 = (mk_valuation_data_entropy_decomposition_determinant ⟨y', d'⟩).1) root x
  adjoin_trdeg_dependence : ∀ g : F, {i | ∃ a, stabilized_up_to_n (c i) a ∧ valuation_int_part ((H i).u a g) ≠ 0}.Finite
  all : ∀ u, surjective_valuation_structure K u → (∃ g, valuation_int_part (u g) ≠ 0) → ∃ i a, stabilized_up_to_n (c i) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1

variable {l}
structure minimal_polynomial_condition_valuation_derivation_framework (z : F) (c : K) (η : F) (Φ : MvPolynomial (Fin 3) K) : Prop where
  thin : ‖c‖ < 1
  free : Transcendental K z
  gen : K⟮z, η⟯ = ⊤
  int : ∀ m, ‖Φ.coeff m‖ ≤ 1
  zero : ‖Φ.coeff 0‖ < 1
  one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1
  root : η = MvPolynomial.aeval ![z, ι c / z, η] Φ
  least : (X - MvPolynomial.aeval ![C z, C (ι c / z), X] Φ : F[X]).natDegree = Module.finrank K⟮z⟯ F

def implies_loc (z : F) (c : K) (η : F) : Set F := {g | ∃ A B : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) ∧
  (∀ m, ‖B.coeff m‖ ≤ 1) ∧ ‖B.coeff 0‖ = 1 ∧
  g = MvPolynomial.aeval ![z, ι c / z, η] A / MvPolynomial.aeval ![z, ι c / z, η] B}

structure extended_structure_with_deg_bound.tendsto_cubic_bound {D : Derivation K F F} {z : F} {c : K} (H : extended_structure_with_deg_bound D z c) (η : F) : Prop where
  small : ∀ a ρ, good_sequence_properties c a ρ → H.v a ρ η < 1
  value : ∀ a, stabilized_up_to_n c a → ∃ t : K, ‖t‖ < 1 ∧ H.u a (η - ι t) < 1
  only : ∀ a u (t : K), stabilized_up_to_n c a → surjective_valuation_structure K u → u (z - ι a) < 1 → ‖t‖ < 1 → u (η - ι t) < 1 →
    ∀ g, u g ≤ 1 ↔ H.u a g ≤ 1
def valuation_algebraic_dependence_2 (z : F) (c : K) (η : F) : Prop := ∀ g : F, g ≠ 0 → ∃ P Q : K[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
  g * aeval z Q / aeval z P ∈ implies_loc z c η ∧ aeval z P / (g * aeval z Q) ∈ implies_loc z c η
def chain_and_tails_property (α : K) : Prop := (‖α‖ ≤ 1 ∧ ‖α ^ 3 - 27‖ = 1) ∨ 1 < ‖α‖
end

end bounded_height_framework.valuation_derivation_framework
