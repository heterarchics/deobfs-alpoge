module
public import Proofs.effective_nullstellensatz_4
public import Proofs.computable_nullstellensatz_approx

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

abbrev sparse_poly_ops := List (List ℕ × ℤ)

namespace sparse_poly_ops

def mv_to_poly_equiv (n : ℕ) (c : sparse_poly_ops) : MvPolynomial (Fin n) ℤ :=
  (c.map fun t => C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

def add (p q : sparse_poly_ops) : sparse_poly_ops := p ++ q

def int_neg_primrec (p : sparse_poly_ops) : sparse_poly_ops := p.map fun t => (t.1, -t.2)

def sub_2 (p q : sparse_poly_ops) : sparse_poly_ops := add p (int_neg_primrec q)

def sparse_poly_add_exponents (e f : List ℕ) : List ℕ :=
  (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0

def mul (p q : sparse_poly_ops) : sparse_poly_ops :=
  p.flatMap fun s => q.map fun t => (sparse_poly_add_exponents s.1 t.1, s.2 * t.2)

def const (a : ℤ) : sparse_poly_ops := [([], a)]

def pow (p : sparse_poly_ops) : ℕ → sparse_poly_ops
  | 0 => const 1
  | k + 1 => mul p (pow p k)

def block_to_move (i : ℕ) : sparse_poly_ops := [(List.replicate i 0 ++ [1], 1)]

def sparse_poly_formal_derivative (i : ℕ) (p : sparse_poly_ops) : sparse_poly_ops :=
  p.map fun t => ((List.range (max t.1.length (i + 1))).map
    (fun j => if j = i then t.1.getD j 0 - 1 else t.1.getD j 0), t.2 * (t.1.getD i 0 : ℤ))

def trunc (n : ℕ) (p : sparse_poly_ops) : sparse_poly_ops := p.map fun t => (t.1.take n, t.2)

def sparse_poly_sum_products (l : List (sparse_poly_ops × sparse_poly_ops)) : sparse_poly_ops :=
  (l.map fun x => mul x.1 x.2).foldr add []

def unit_vector_list (lam : List ℤ) : sparse_poly_ops :=
  (List.range lam.length).map fun i => (List.replicate i 0 ++ [1], lam.getD i 0)

def expand_truncated (n : ℕ) (lam : List ℤ) (p : sparse_poly_ops) : sparse_poly_ops :=
  p.flatMap fun t => mul [(t.1.take n, t.2)] (pow (unit_vector_list lam) (t.1.getD n 0))

def evaluate_at (n : ℕ) (p : sparse_poly_ops) (e : List ℕ) : ℤ :=
  ((p.filter fun t => (List.range n).all fun i => t.1.getD i 0 == e.getD i 0).map
    Prod.snd).sum

def equal_on_prefix (n : ℕ) (p q : sparse_poly_ops) : Bool :=
  (p ++ q).all fun t => evaluate_at n p t.1 == evaluate_at n q t.1

def supported_on (n : ℕ) (ok : ℕ → Bool) (p : sparse_poly_ops) : Bool :=
  p.all fun t => (List.range n).all fun i => ok i || t.1.getD i 0 == 0

def size (n : ℕ) (p : sparse_poly_ops) : ℕ :=
  (p.map fun t => ((t.1.take n).sum + t.2.natAbs)).sum

end sparse_poly_ops

structure system_state where
  linear_form_to_mv_polynomial : List ℤ
  others : List ℕ
  degree : ℕ
  leading : sparse_poly_ops
  remainder : sparse_poly_ops
  denominator : sparse_poly_ops
  simple_implication_b_2 : List sparse_poly_ops
  delta : sparse_poly_ops
  discriminant : sparse_poly_ops
  bezout_identity_for_norm_derivative : sparse_poly_ops × sparse_poly_ops
  intermediate_field_of_rat_func : sparse_poly_ops × sparse_poly_ops × sparse_poly_ops × sparse_poly_ops
  membership : List (List sparse_poly_ops)
  n_state : ℕ
  cover : List (List sparse_poly_ops × List sparse_poly_ops)

abbrev system_state_tuple :=
  List ℤ × List ℕ × ℕ × sparse_poly_ops × sparse_poly_ops × sparse_poly_ops × List sparse_poly_ops × sparse_poly_ops × sparse_poly_ops ×
    (sparse_poly_ops × sparse_poly_ops) × (sparse_poly_ops × sparse_poly_ops × sparse_poly_ops × sparse_poly_ops) × List (List sparse_poly_ops) ×
      ℕ × List (List sparse_poly_ops × List sparse_poly_ops)

def system_state.system_state_equiv_tuple : system_state ≃ system_state_tuple where
  toFun s := (s.linear_form_to_mv_polynomial, s.others, s.degree, s.leading, s.remainder, s.denominator,
    s.simple_implication_b_2, s.delta, s.discriminant, s.bezout_identity_for_norm_derivative, s.intermediate_field_of_rat_func, s.membership, s.n_state,
    s.cover)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable system_state := Primcodable.ofEquiv _ system_state.system_state_equiv_tuple

instance : Inhabited system_state :=
  ⟨⟨[], [], 0, [], [], [], [], [], [], ([], []), ([], [], [], []), [], 0, []⟩⟩

namespace system_state

variable (n : ℕ) (s : system_state)

open sparse_poly_ops

def evaluate_polynomial : sparse_poly_ops :=
  add (mul s.leading (pow (block_to_move n) s.degree)) s.remainder

def equations : List sparse_poly_ops :=
  s.evaluate_polynomial n :: (s.others.zip s.simple_implication_b_2).map fun x => sub_2 (mul s.denominator (block_to_move x.1)) x.2

def is_extra_variable (i : ℕ) : Bool := i != n && !(s.others.contains i)

def check (ρ : List sparse_poly_ops) (opaque_composition_as_main_hypothesis : List sparse_poly_ops) : Bool :=
  let m := n + 1
  let G := s.evaluate_polynomial n
  let primitive_element_with_valuation_control := s.equations n
  let is_extra_var_fn := fun i => s.is_extra_variable n i || i == n
  s.linear_form_to_mv_polynomial.length == n && s.others.Nodup && s.others.all (· < n) && 0 < s.degree &&
    s.simple_implication_b_2.length == s.others.length &&
    supported_on m (s.is_extra_variable n) s.leading && supported_on m is_extra_var_fn s.remainder &&
    s.remainder.all (fun t => t.1.getD n 0 < s.degree) &&
    supported_on m (s.is_extra_variable n) s.denominator && s.simple_implication_b_2.all (supported_on m is_extra_var_fn) &&
    supported_on m (s.is_extra_variable n) s.discriminant &&
    equal_on_prefix m (add (mul s.bezout_identity_for_norm_derivative.1 G) (mul s.bezout_identity_for_norm_derivative.2 (sparse_poly_formal_derivative n G))) s.discriminant &&
    equal_on_prefix m (mul s.leading s.intermediate_field_of_rat_func.1) s.delta &&
    equal_on_prefix m (mul s.denominator s.intermediate_field_of_rat_func.2.1) s.delta &&
    equal_on_prefix m (mul s.discriminant s.intermediate_field_of_rat_func.2.2.1) s.delta &&
    equal_on_prefix m (mul (mul (sparse_poly_formal_derivative n G) (pow s.denominator s.others.length)) s.intermediate_field_of_rat_func.2.2.2) s.delta &&
    s.membership.length == ρ.length &&
    ((ρ.map (trunc n)).zip s.membership).all (fun x => x.2.length == primitive_element_with_valuation_control.length &&
      equal_on_prefix m (mul s.delta x.1) (sparse_poly_sum_products (x.2.zip primitive_element_with_valuation_control))) &&
    s.cover.length == primitive_element_with_valuation_control.length &&
    (primitive_element_with_valuation_control.zip s.cover).all (fun x => x.2.1.length == ρ.length && x.2.2.length == opaque_composition_as_main_hypothesis.length &&
      equal_on_prefix n (mul (pow (expand_truncated n s.linear_form_to_mv_polynomial s.delta) s.n_state)
                      (pow (expand_truncated n s.linear_form_to_mv_polynomial x.1) s.n_state))
        (add (sparse_poly_sum_products (x.2.1.zip ρ)) (sparse_poly_sum_products (x.2.2.zip opaque_composition_as_main_hypothesis))))

def delta_expansion : sparse_poly_ops := expand_truncated n s.linear_form_to_mv_polynomial s.delta

def size : ℕ :=
  n + 1 + (s.linear_form_to_mv_polynomial.map Int.natAbs).sum + ((s.delta :: s.equations n).map (sparse_poly_ops.size (n + 1))).sum

end system_state

abbrev config_type_gaussian_theta_transformations := List system_state × List sparse_poly_ops × List sparse_poly_ops × ℤ

def config_valid_gaussian_theta_transformations (n : ℕ) (ρ : List sparse_poly_ops) (c : config_type_gaussian_theta_transformations) : Bool :=
  let delta_expansion_2 := c.1.map (system_state.delta_expansion n)
  c.2.2.2 != 0 && c.2.1.length == ρ.length && c.2.2.1.length == c.1.length &&
    sparse_poly_ops.equal_on_prefix n (sparse_poly_ops.add (sparse_poly_ops.sparse_poly_sum_products (c.2.1.zip ρ))
      (sparse_poly_ops.sparse_poly_sum_products (c.2.2.1.zip delta_expansion_2))) (sparse_poly_ops.const c.2.2.2) &&
    (List.range c.1.length).all fun t =>
      ((c.1.getD t default).check n ρ (delta_expansion_2.take t))

def config_bound (n : ℕ) (c : config_type_gaussian_theta_transformations) : ℕ := (c.1.map (system_state.size n)).sum + n + 1

def nullstellensatz_property : Prop :=
  ∀ (n : ℕ) (ρ : List sparse_poly_ops) (c : config_type_gaussian_theta_transformations), config_valid_gaussian_theta_transformations n ρ c = true →
    ∃ (V : Fin c.1.length → implicit_function_data_gaussian_theta_transformations (Fin (n + 1))) (lam : Fin c.1.length → Fin n → ℤ),
      (∀ t, (V t).separating_element_data ∧ (V t).bounded_size_condition (config_bound n c) ∧ ∀ l, |lam t l| ≤ config_bound n c) ∧
      (∀ t (j : Fin ρ.length), (V t).Δ * rename Fin.castSucc ((ρ.get j).mv_to_poly_equiv n) ∈
        Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin n → K),
        (∀ j : Fin ρ.length, aeval x ((ρ.get j).mv_to_poly_equiv n) = 0) →
        ∃ t, (∀ i, aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) ((V t).eqn i) = 0) ∧
          aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) (V t).Δ ≠ 0

def existence_property_gaussian_theta_transformations : Prop :=
  ∀ (n : ℕ) (ρ : List sparse_poly_ops), ∃ c : config_type_gaussian_theta_transformations, config_valid_gaussian_theta_transformations n ρ c = true

def computability_property : Prop :=
  Computable (fun x : ℕ × List sparse_poly_ops × config_type_gaussian_theta_transformations => config_valid_gaussian_theta_transformations x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × config_type_gaussian_theta_transformations => config_bound x.1 x.2)


def mv_poly_eval_ring_hom_properties : Prop :=
  (∀ (n : ℕ) (p q : sparse_poly_ops), (sparse_poly_ops.add p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n + q.mv_to_poly_equiv n) ∧
  (∀ (n : ℕ) (p q : sparse_poly_ops), (sparse_poly_ops.sub_2 p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n - q.mv_to_poly_equiv n) ∧
  (∀ (n : ℕ) (p q : sparse_poly_ops), (sparse_poly_ops.mul p q).mv_to_poly_equiv n = p.mv_to_poly_equiv n * q.mv_to_poly_equiv n) ∧
  (∀ (n : ℕ) (p : sparse_poly_ops) (k : ℕ), (sparse_poly_ops.pow p k).mv_to_poly_equiv n = p.mv_to_poly_equiv n ^ k) ∧
  (∀ (n : ℕ) (a : ℤ), (sparse_poly_ops.const a).mv_to_poly_equiv n = C a) ∧
  (∀ (n i : ℕ) (hi : i < n), (sparse_poly_ops.block_to_move i).mv_to_poly_equiv n = X ⟨i, hi⟩) ∧
  (∀ (n i : ℕ) (hi : i < n) (p : sparse_poly_ops),
    (sparse_poly_ops.sparse_poly_formal_derivative i p).mv_to_poly_equiv n = MvPolynomial.pderiv ⟨i, hi⟩ (p.mv_to_poly_equiv n)) ∧
  (∀ (n : ℕ) (lam : List ℤ) (p : sparse_poly_ops), lam.length = n →
    (sparse_poly_ops.expand_truncated n lam p).mv_to_poly_equiv n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.mv_to_poly_equiv (n + 1))) ∧
  (∀ (n : ℕ) (p : sparse_poly_ops), (sparse_poly_ops.trunc n p).mv_to_poly_equiv (n + 1) = rename Fin.castSucc (p.mv_to_poly_equiv n)) ∧
  (∀ (n : ℕ) (l : List (sparse_poly_ops × sparse_poly_ops)),
    (sparse_poly_ops.sparse_poly_sum_products l).mv_to_poly_equiv n = (l.map fun x => x.1.mv_to_poly_equiv n * x.2.mv_to_poly_equiv n).sum) ∧
  (∀ (n : ℕ) (p q : sparse_poly_ops), sparse_poly_ops.equal_on_prefix n p q = true ↔ p.mv_to_poly_equiv n = q.mv_to_poly_equiv n) ∧
  (∀ (n : ℕ) (ok : ℕ → Bool) (p : sparse_poly_ops), sparse_poly_ops.supported_on n ok p = true →
    ∀ v ∈ (p.mv_to_poly_equiv n).vars, ok v = true) ∧
  (∀ (n : ℕ) (p : sparse_poly_ops), (p.mv_to_poly_equiv n).totalDegree ≤ sparse_poly_ops.size n p ∧
    ∀ a, |(p.mv_to_poly_equiv n).coeff a| ≤ sparse_poly_ops.size n p) ∧
  (∀ (n : ℕ) (i : Fin n) (d : ℕ) (p : sparse_poly_ops), 0 < d → (∀ t ∈ p, t.1.getD i 0 < d) →
    (p.mv_to_poly_equiv n).degreeOf i < d)

def main_implication_gaussian_theta_transformations_2 : Prop := mv_poly_eval_ring_hom_properties → nullstellensatz_property

def polynomial_computability : Prop :=
  Computable₂ sparse_poly_ops.add ∧ Computable sparse_poly_ops.int_neg_primrec ∧ Computable₂ sparse_poly_ops.mul ∧
  Computable₂ sparse_poly_ops.pow ∧ Computable sparse_poly_ops.const ∧ Computable sparse_poly_ops.block_to_move ∧
  Computable₂ sparse_poly_ops.sparse_poly_formal_derivative ∧ Computable₂ sparse_poly_ops.trunc ∧ Computable sparse_poly_ops.sparse_poly_sum_products ∧
  Computable (fun x : ℕ × List ℤ × sparse_poly_ops => sparse_poly_ops.expand_truncated x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × sparse_poly_ops × sparse_poly_ops => sparse_poly_ops.equal_on_prefix x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × List ℕ × sparse_poly_ops =>
    sparse_poly_ops.supported_on x.1 (fun i => !(x.2.1.contains i)) x.2.2) ∧
  Computable₂ sparse_poly_ops.size

def computability_implication : Prop := polynomial_computability → computability_property

def effective_nullstellensatz_gaussian_theta_transformations_2 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    bounded_integer_polynomial_family ρ s →
    ∃ (V : Fin (m s) → implicit_function_data_gaussian_theta_transformations (Option ι)) (c : Fin (m s) → ι → ℤ),
      (∀ t, (V t).separating_element_data ∧ (V t).bounded_size_condition (s' s) ∧ ∀ l, |c t l| ≤ s' s) ∧
      (∀ t j, (V t).Δ * rename some (ρ j) ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x)
            ((V t).eqn i) = 0) ∧
          aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x) (V t).Δ ≠ 0

def effective_existence : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ effective_nullstellensatz_gaussian_theta_transformations_2 m s'

def final_implication_gaussian_theta_transformations : Prop :=
  nullstellensatz_property → existence_property_gaussian_theta_transformations → computability_property → effective_existence

def p_adic_bound_property (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N k n : ℕ), bounded_integer_polynomial_family ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, bounded_height_framework.negation_vector (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 8) →
      (∀ j, eval z (ρ j) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z D ∣ M →
      bounded_height_framework.negation_vector M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.computable_with_exp_bound (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
          P ∈ entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
          R ∈ entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
          P ∈ entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ ∧
          entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
            (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
            (x : entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.tree_truncation_data p ι S),
            (∀ j, aeval x (ρ j) = 0) → IsUnit ((aeval x D).coeff 0) →
            entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P =
              entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x
                (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.map_stab p _ _ (X u) * R)) →
      bounded_height_framework.negation_vector (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def p_adic_bound_existence : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ p_adic_bound_property J₀

def computable_approximation_implies_effective_existence : Prop :=
  computable_diophantine_approximation_gaussian_theta_transformations → effective_existence → p_adic_bound_existence

end bounded_height_framework.gaussian_theta_transformations
