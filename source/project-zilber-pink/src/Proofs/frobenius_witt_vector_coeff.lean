module
public import Proofs.divided_power_coefficients

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
open MvPolynomial valuation_weight_filtration.witt_verschiebung_teichmuller

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def imaginary_axis_tendsto_imag (v : tree_node_tree_pullback_submodule dep) : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep →ₐ[A] Polynomial A :=
  aeval fun u => if u = v then Polynomial.X else 0

theorem aeval_single_var_coeff_dual_module_derivation_divided_power (v : tree_node_tree_pullback_submodule dep) (T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) (s : ℕ) :
    (imaginary_axis_tendsto_imag v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [show imaginary_axis_tendsto_imag v (C a) = Polynomial.C a from aeval_C _ _, Polynomial.coeff_C, coeff_C]
    simp only [eq_comm (a := (0 : spanning_communicator_condition dep)), Finsupp.single_eq_zero]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    have hX : imaginary_axis_tendsto_imag v (X u : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
    rw [map_mul, hX, coeff_mul_X']
    by_cases hu : u = v
    · subst hu
      rcases s with _ | s
      · simp
      · simp [Polynomial.coeff_mul_X, hP, Finsupp.single_add]
    · simp [hu]

def frobenius_single_element (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : triplet_structure p ι S :=
  Pi.single l (witt_vector_iterated_verschiebung p i τ)

theorem frobenius_single_coeff {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (frobenius_single_element p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  rw [frobenius_single_element, Pi.single_apply]
  by_cases h : l' = l <;> simp [h, witt_vector_v_coeff]

theorem frobenius_single_frobenius_action {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • frobenius_single_element p l i τ = frobenius_single_element p l (i + 1) (τ ^ p) := by
  ext l' j
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  rcases j with _ | j
  · simp [WittVector.mul_charP_coeff_zero, frobenius_single_coeff]
  · rw [WittVector.mul_charP_coeff_succ, frobenius_single_coeff, frobenius_single_coeff]
    by_cases h : l' = l ∧ j = i <;> simp [h, (Fact.out : p.Prime).ne_zero]

theorem ev_frobenius_single_expand (v : tree_node_tree_pullback_submodule dep) (m : ℕ) (T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) :
    ev A dep (frobenius_single_element p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T =
      Polynomial.expand A m (imaginary_axis_tendsto_imag v T) := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun u => ?_
  have hX : imaginary_axis_tendsto_imag v (X u : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
  rw [ev_coeff, frobenius_single_coeff, AlgHom.comp_apply, hX]
  rcases eq_or_ne u v with rfl | h
  · simp
  · rw [if_neg h, if_neg fun ⟨a, b⟩ => h (Subtype.ext (Prod.ext a b)), map_zero]

omit [DecidableEq ι] in
theorem ev_scalar_mul_pow {S : Type} [CommRing S] [Algebra A S] {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : triplet_structure p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : triplet_structure p ι S)
    (k : ℕ) : ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, eval_zero_eq_constant_coeff, h0, map_one]
  | succ k ih => rw [succ_nsmul, h, ih, ← pow_succ]

theorem ev_frobenius_coeff_pow [CharP A p] {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : triplet_structure p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (v : tree_node_tree_pullback_submodule dep) (s : ℕ) :
    (ev A dep (frobenius_single_element p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  rw [← frobenius_single_frobenius_action, ev_scalar_mul_pow h0 h, ← pow_one (Polynomial.X : Polynomial A), ev_frobenius_single_expand,
    Polynomial.expand_one, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, aeval_single_var_coeff_dual_module_derivation_divided_power, frobenius_def]

theorem ev_frobenius_single_dep {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : main_hypotheses_bundle_automorphic_transfer_framework_2 A dep) :
    ev A dep (frobenius_single_element p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  rw [← eval_zero_eq_constant_coeff (p := p) (ι := ι) (S := S) T]
  congr 1
  refine algHom_ext fun u => ?_
  rw [ev_coeff, ev_coeff, frobenius_single_coeff, if_neg]
  · simp
  · rintro ⟨hl, hi⟩
    exact absurd (hi ▸ hl ▸ u.2) (lt_irrefl _)

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.sl2_representation_data
