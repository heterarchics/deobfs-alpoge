module
public import Proofs.divided_power_coefficients

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
open MvPolynomial valuation_weight_filtration.witt_verschiebung_teichmuller

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def aeval_single_var_dual_module_derivation_divided_power_2 (v : tree_node_tree_pullback_submodule dep) : computable_with_exp_bound A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem coeff_single_var_eval (v : tree_node_tree_pullback_submodule dep) (T : computable_with_exp_bound A dep) (s : ℕ) : (aeval_single_var_dual_module_derivation_divided_power_2 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [aeval_single_var_dual_module_derivation_divided_power_2, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', aeval_single_var_dual_module_derivation_divided_power_2, aeval_X, ← aeval_single_var_dual_module_derivation_divided_power_2]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def wit_polynomial (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : witt_vector_family p ι S := Pi.single l (witt_vector_iterated_verschiebung p i τ)

theorem wit_coeff_extract {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (wit_polynomial p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold wit_polynomial
  by_cases h : l' = l
  · subst h
    simp [witt_vector_iterated_verschiebung_coeff]
  · simp [h]

theorem wit_frobenius_relation {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • wit_polynomial p l i τ = wit_polynomial p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, wit_coeff_extract]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, wit_coeff_extract, wit_coeff_extract]
    simp [(Fact.out : p.Prime).ne_zero]

theorem ev_expand_commute (v : tree_node_tree_pullback_submodule dep) (m : ℕ) (T : computable_with_exp_bound A dep) :
    ev A dep (wit_polynomial p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (aeval_single_var_dual_module_derivation_divided_power_2 v T) := by
  have : ev A dep (wit_polynomial p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (aeval_single_var_dual_module_derivation_divided_power_2 v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [ev_witt_X_is_coeff, wit_coeff_extract, AlgHom.comp_apply, aeval_single_var_dual_module_derivation_divided_power_2, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem ev_multiplicative_power {S : Type} [CommRing S] [Algebra A S] {T : computable_with_exp_bound A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : witt_vector_family p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : witt_vector_family p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, eval_zero_gives_constant_coeff, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem wit_frobenius_coeff [CharP A p] {T : computable_with_exp_bound A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : witt_vector_family p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : tree_node_tree_pullback_submodule dep) (s : ℕ) :
    (ev A dep (wit_polynomial p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := ev_expand_commute (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← wit_frobenius_relation, ev_multiplicative_power h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, coeff_single_var_eval, frobenius_def]

theorem ev_wit_top_level {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : computable_with_exp_bound A dep) :
    ev A dep (wit_polynomial p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (wit_polynomial p l (dep l) τ) = ev A dep (0 : witt_vector_family p ι S) := by
    refine algHom_ext fun u => ?_
    rw [ev_witt_X_is_coeff, ev_witt_X_is_coeff, wit_coeff_extract, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, eval_zero_gives_constant_coeff]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
