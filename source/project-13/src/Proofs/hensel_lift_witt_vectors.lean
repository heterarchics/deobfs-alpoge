import Proofs.frame_evaluation_height_bound
import Proofs.valuation_rigidity_diophantine
import Proofs.degree_shift_injectivity
import Proofs.witt_vector_evaluation
import Auxiliary.witt_teichmuller_twist

section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.height_bound_assembly
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame witt_vector_truncation_agreement_core_diophantine_approximation)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial derivation_height_bounds)

def unit_solution_condition {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : auxiliary_structure_system_frame γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (eval_split_vars_hom c T 𝓜.dl) ∧ poly_eval_via_split_hom c T Θ 𝓜.W = 0 ∧ ∀ f, eval_split_vars_hom c T 𝓜.dl * v f =
        poly_eval_via_split_hom c T Θ (𝓜.el f)

def ode_fixed_point_lipschitz : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, valuation_weight_filtration.coeff_in_filter_scaled Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : tree_lift_data p ν (computable_with_exp_bound S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (level_weight p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (teichm_ller_lift p _ S)) (N i)).coeff j ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ S 1 t

def hensel_lift_polynomial : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → witt_vector_truncation_agreement_core_diophantine_approximation n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ witt_vector_truncation_agreement_core_diophantine_approximation n θ' θ

def ramification_existence_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : witt_mv_polynomial K n ζ), 0 < n → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → ∃ R' : witt_mv_polynomial K n (Option ζ),
      R' ∈ weight_eq_submodule p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : tree_lift_data p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def implies_ramification_from_main : Prop := derivation_height_bounds → ramification_existence_statement

end bounded_height_framework.V.graded_valuation_witt_vectors

end

end

section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

section weights

def witt_p_weight (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : tree_node_tree_pullback_submodule dep) : ℤ := (p : ℤ) ^ v.1.2

theorem weight_scaled_by_constant {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem p_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) :
    0 ≤ Finsupp.weight (witt_p_weight p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [witt_p_weight, nsmul_eq_mul]; positivity

theorem weight_of_nonzero_at_least_one {ι : Type} {dep : ι → ℕ} {a : grid_index_type dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (witt_p_weight p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have boolean_component_weight := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • witt_p_weight p w := fun w _ => by
    simp only [witt_p_weight, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [witt_p_weight, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 boolean_component_weight
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem times_p_eq_weight {ι : Type} {n : ℕ} (hn : 0 < n) (a : grid_index_type fun _ : ι => n) :
    degree_2 p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (witt_p_weight p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb => rw [weighted_sum_additive_in_finsupp, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [degree_2, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, monomial_weight, witt_p_weight, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem weight_bound_from_coeff {ι : Type} {n : ℕ} (hn : 0 < n) {a : grid_index_type fun _ : ι => n} {c : ℕ}
    (h : degree_2 p 1 a ≤ c) : Finsupp.weight (witt_p_weight p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := times_p_eq_weight (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (witt_p_weight p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem weight_bound_implies_coefficient_bound {ι : Type} {n : ℕ} (hn : 0 < n) {a : grid_index_type fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (witt_p_weight p) a ≤ c * (p : ℤ) ^ (n - 1)) : degree_2 p 1 a ≤ c := by
  have h1 := times_p_eq_weight (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (witt_p_weight p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem filtration_membership_from_weight {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : witt_mv_polynomial K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (witt_p_weight p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c :=
  mem_closed_sublevel_iff.2 fun a ha => weight_bound_implies_coefficient_bound hn ((valuation_weight_filtration.weight_filtration_mem_iff.1 hf a ha).trans hx)

end weights

section graded_ring_from_filtration
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def graded_ring_from_filtration : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem graded_valuation_monotone : Monotone (graded_ring_from_filtration K wz ws).F := by
  intro x y hxy f hf b
  exact valuation_weight_filtration.weight_filtration_monotone wz (sub_le_sub_right hxy _) (hf b)

theorem constant_in_filtered_subring {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (graded_ring_from_filtration K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem variable_in_filtered_subring_zero (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (graded_ring_from_filtration K wz ws).F
    (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).one
  · exact zero_mem _

end graded_ring_from_filtration

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_map_constant {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : tree_lift_data p ι B)
    (R : computable_with_exp_bound K dep) : ev K dep (tree_lift_data.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := ev_map_commute (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem eval_monomial_identity {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : grid_index_type dep) :
    ev K dep (teichm_ller_lift p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := ev_teichmuller_id (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem coeff_of_eval_derivative {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : tree_lift_data p ι B)
    (R : computable_with_exp_bound K dep) (I : grid_index_type dep) :
    (ev K dep (tree_lift_data.map (C : B →+* computable_with_exp_bound B dep) x + teichm_ller_lift p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [truncated_binomial_matrix (tree_lift_data.map C x) (teichm_ller_lift p dep B) R (s := insert I (frobenius_composition p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [ev_map_constant, eval_monomial_identity, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ left_kernel_of_one_minus_eps
    rw [ev_map_constant, eval_monomial_identity, coeff_C_mul, coeff_monomial, if_neg left_kernel_of_one_minus_eps, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem ghost_coeff_scaled_monomial {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound R dep))
    {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : tree_node_tree_pullback_submodule dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (teichm_ller_lift p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (teichm_ller_lift p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [teichm_ller_lift, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (teichm_ller_lift p dep R l).coeff j = 0 := by simp [teichm_ller_lift, hj]
    rw [hc]
    exact zero_mem _

theorem eval_monomial_in_filter {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : tree_lift_data p ι S} {γ : ℤ}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled Φ γ (n - 1) (z l))
    (a : grid_index_type fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (witt_p_weight p) a) := by
  unfold ev
  refine Φ.aeval_in_filtered_ring_bounded_weight hm hK (fun v => γ * witt_p_weight p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_scaled_by_constant]

end taylor

end bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration

end

end

section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
namespace hensel_lift_polynomial

open bounded_height_framework.height_bound_implications.Core (witt_vector_truncation_agreement_core_diophantine_approximation)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem equiv_truncate_iff {n : ℕ} {a b : WittVector p A} :
    witt_vector_truncation_agreement_core_diophantine_approximation n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem equiv_preserved_under_polynomial_eval (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : witt_vector_truncation_agreement_core_diophantine_approximation m a b) :
    witt_vector_truncation_agreement_core_diophantine_approximation m (f.eval a) (f.eval b) := by
  rw [equiv_truncate_iff] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem witt_verschiebung_additive (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]

theorem iterate_frobenius_zero_coeff [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

theorem eval_shift_expansion_witt_vector_hensel_iteration_3 (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, witt_verschiebung_additive, witt_verschiebung_additive,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def succ_construction (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem hensel_step_one [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : witt_vector_truncation_agreement_core_diophantine_approximation j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    witt_vector_truncation_agreement_core_diophantine_approximation (j + 1) (g.eval (succ_construction g j θ)) 0 ∧ witt_vector_truncation_agreement_core_diophantine_approximation j (succ_construction g j θ) θ := by
  have k_nonneg_2 : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := eval_shift_expansion_witt_vector_hensel_iteration_3 g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) k_nonneg_2
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [succ_construction, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, iterate_frobenius_zero_coeff,
            iterate_frobenius_zero_coeff,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : witt_vector_truncation_agreement_core_diophantine_approximation j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [equiv_truncate_iff] at hz ⊢
    rw [succ_construction, map_add, hz, map_zero, add_zero]

def ultrafilter_prod (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => succ_construction g (n + k) (ultrafilter_prod g n θ k)

theorem hensel_iterate_preserves_derivative [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : witt_vector_truncation_agreement_core_diophantine_approximation n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    witt_vector_truncation_agreement_core_diophantine_approximation (n + k) (g.eval (ultrafilter_prod g n θ k)) 0 ∧ witt_vector_truncation_agreement_core_diophantine_approximation n (ultrafilter_prod g n θ k) θ ∧
      ((Polynomial.derivative g).eval (ultrafilter_prod g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := hensel_step_one g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact equiv_preserved_under_polynomial_eval (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem hensel_iterate_congruence_witt_vector_hensel_iteration_3 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : witt_vector_truncation_agreement_core_diophantine_approximation n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (exists_compatible_beta : k ≤ l) : witt_vector_truncation_agreement_core_diophantine_approximation (n + k) (ultrafilter_prod g n θ l) (ultrafilter_prod g n θ k) := by
  induction l, exists_compatible_beta using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l exists_compatible_beta ih =>
    have s := (hensel_step_one g (j := n + l) (by omega) (hensel_iterate_preserves_derivative g hn h0 hu l).1
      ((hensel_iterate_preserves_derivative g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem hensel_lift_polynomial_section_marker : bounded_height_framework.V.graded_valuation_witt_vectors.hensel_lift_polynomial := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (ultrafilter_prod g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (WittVector.mk p fun i => (ultrafilter_prod g n θ (i + 1)).coeff i)
        (ultrafilter_prod g n θ (m + 1)) :=
      fun m i hi => ((hensel_iterate_congruence_witt_vector_hensel_iteration_3 g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [equiv_preserved_under_polynomial_eval g (hθ i) i (Nat.lt_succ_self i), (hensel_iterate_preserves_derivative g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (hensel_iterate_preserves_derivative g hn h0 hu (i + 1)).2.1 i hi

end hensel_lift_polynomial
end bounded_height_framework.V.graded_valuation_witt_vectors

end

end

section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial derivation_height_bounds option_extension_property_witt_vector_polynomial_idioms_3)

theorem ramification_from_main_approximation : implies_ramification_from_main := by
  intro iterated_exp_properties_hold p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', total_coeff_degree, -, homogeneous_form_eval_diophantine_approximation_main_2⟩ := (iterated_exp_properties_hold p K n).2.2.2.2 k R hn hR
  refine ⟨R', total_coeff_degree, ?_⟩
  let u : tree_lift_data p (Option ζ) (witt_mv_polynomial K n (Option ζ)) := teichm_ller_lift p (fun _ : Option ζ => n) K
  let Y : tree_lift_data p ζ (witt_mv_polynomial K n (Option ζ)) := fun w => u (some w)
  let x' : tree_lift_data p (Option ζ) (witt_mv_polynomial K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : tree_node_tree_pullback_submodule fun _ : Option ζ => n) := by
    simp [u, teichm_ller_lift, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (witt_mv_polynomial K n (Option ζ))) :=
      ((algebraMap (witt_mv_polynomial K n (Option ζ)) (FractionRing (witt_mv_polynomial K n (Option ζ)))).comp
        (algebraMap K (witt_mv_polynomial K n (Option ζ)))).toAlgebra
    let φ : witt_mv_polynomial K n (Option ζ) →ₐ[K] FractionRing (witt_mv_polynomial K n (Option ζ)) :=
      { algebraMap (witt_mv_polynomial K n (Option ζ)) (FractionRing (witt_mv_polynomial K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (witt_mv_polynomial K n (Option ζ)) (FractionRing (witt_mv_polynomial K n (Option ζ))) h
    have e0 :
        (tree_lift_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (tree_lift_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, tree_lift_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) x'
        (some w) =
        tree_lift_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) x' none *
          tree_lift_data.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) (x' none) *
          WittVector.map (φ : witt_mv_polynomial K n (Option ζ) →+* FractionRing (witt_mv_polynomial K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [ev_map_commute, homogeneous_form_eval_diophantine_approximation_main_2 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, ev_map_commute]
  intro S _ _ x y
  let z : tree_lift_data p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact truncate_n_map_ghostComp_eq (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [ev_map_commute, map_mul, map_pow, map_pow, ev_map_commute] at h1
  have e1 : ev K _ (tree_lift_data.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : witt_mv_polynomial K n (Option ζ) →ₐ[K] S => f R') (ev_congr_of_coeff_eq fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (tree_lift_data.map (ψ : witt_mv_polynomial K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : witt_mv_polynomial K n ζ →ₐ[K] S => f R) (ev_congr_of_coeff_eq fun w => hu (some w))
  have eval_rename_sum_inr_eq_aeval_map : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_coeff_at_X z _
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map] at h1
  exact h1

end bounded_height_framework.V.graded_valuation_witt_vectors

end

end
