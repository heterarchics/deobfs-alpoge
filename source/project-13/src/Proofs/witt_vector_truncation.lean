import Proofs.witt_vector_filtration_poly
import Proofs.witt_vector_inverse_bound
import Proofs.witt_vector_truncation_2
import Proofs.witt_filtration_level

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)

namespace witt_vector_truncation_divisibility

section Eval
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {n : ℕ}

theorem ev_witt_map_commutes {R R' : Type} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (φ : R →ₐ[K] R') (z : tree_lift_data p ι R) (Q : computable_with_exp_bound K fun _ : ι => n) :
    φ (ev K (fun _ : ι => n) z Q) =
      ev K (fun _ : ι => n) (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

omit [Fact p.Prime] in
theorem ev_congr_of_coeff_eq {R : Type} [CommRing R] [Algebra K R] {z z' : tree_lift_data p ι R}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : computable_with_exp_bound K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  have e : (fun v : tree_node_tree_pullback_submodule fun _ : ι => n => (z v.1.1).coeff v.1.2) =
      fun v => (z' v.1.1).coeff v.1.2 := funext fun v => h _ _ v.2
  simp only [ev, e]
end Eval

section section_ctx_3
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem witt_truncate_eq_iff {R : Type} [CommRing R] {a b : WittVector p R} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

theorem truncate_eval2_congr {R R' α : Type} [CommRing R] [CommRing R']
    (f : WittVector p R →+* WittVector p R') {z z' : α → WittVector p R'}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p R)) :
    WittVector.truncate n (eval₂ f z P) = WittVector.truncate n (eval₂ f z' P) := by
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext l
  exact h l
end section_ctx_3

section Grading
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ}

omit [Fact p.Prime] in
theorem index_additive_witt_frobenius_filtration {κ : Type} (I J : grid_index_type fun _ : κ => m + 1) :
    index p m Γ (I + J) = index p m Γ I + index p m Γ J := by
  simp only [index, map_add]

variable (p m Γ) in
def ideal_of_index_lt (L : ℕ) (S κ : Type) [CommRing S] : Ideal (computable_with_exp_bound S fun _ : κ => m + 1) where
  carrier := {f | ∀ I, index p m Γ I < L → f.coeff I = 0}
  add_mem' := by
    intro f g hf hg I hI
    simp [hf I hI, hg I hI]
  zero_mem' := by
    intro I _
    simp
  smul_mem' := by
    classical
    intro c f hf I hI
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
    have hle : index p m Γ nat_log_eval.2 ≤ index p m Γ I := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [← hij, index_additive_witt_frobenius_filtration]
      omega
    rw [hf _ (lt_of_le_of_lt hle hI), mul_zero]

omit [Fact p.Prime] in
theorem mem_ideal_of_index_lt_iff {L : ℕ} {S κ : Type} [CommRing S] {f : computable_with_exp_bound S fun _ : κ => m + 1} :
    f ∈ ideal_of_index_lt p m Γ L S κ ↔ ∀ I, index p m Γ I < L → f.coeff I = 0 :=
  Iff.rfl

def negative_support_valuation (K R : Type) [Field K] [AddCommGroup R] [Module K R] (n : ℤ) : Submodule K R :=
  if 0 ≤ n then ⊤ else ⊥

variable {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

theorem trivial_valuation_membership {x : S} {n : ℤ} : x ∈ negative_support_valuation K S n ↔ (n < 0 → x = 0) := by
  by_cases h : 0 ≤ n
  · simp [negative_support_valuation, h, not_lt.2 h]
  · simp [negative_support_valuation, h, lt_of_not_ge h]

omit [Fact p.Prime] in
theorem valuation_submodule_properties : Monotone (negative_support_valuation K S) ∧ (1 : S) ∈ negative_support_valuation K S 0 ∧
    ∀ a b, negative_support_valuation K S a * negative_support_valuation K S b ≤ negative_support_valuation K S (a + b) := by
  refine ⟨fun a b hab => ?_, by simp [negative_support_valuation], fun a b => ?_⟩
  · unfold negative_support_valuation
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · unfold negative_support_valuation
    split_ifs <;> simp_all [Submodule.bot_mul, Submodule.mul_bot]; omega

def weight_function_witt_vector_truncation_divisibility (p m Γ : ℕ) {κ : Type} (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

omit [Fact p.Prime] in
theorem weight_eq_index (I : grid_index_type fun _ : κ => m + 1) :
    Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, weight_function_witt_vector_truncation_divisibility, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rfl

variable (p m Γ K) in
def convergence_condition (γ : ℤ) (a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    negative_support_valuation K S (Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I - p ^ j * (γ - 2 * j))

theorem witt_vector_divisibility_base (γ : ℤ) : convergence_condition p m Γ K γ
    (0 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

omit [Fact p.Prime] in
theorem convergence_condition.mono {γ γ' : ℤ} (h : γ' ≤ γ) {a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)}
    (ha : convergence_condition p m Γ K γ a) : convergence_condition p m Γ K γ' a := by
  intro j hj I
  have := ha j hj I
  rw [trivial_valuation_membership] at this ⊢
  intro hn
  refine this ?_
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [Fact p.Prime] in
theorem weight_nonneg_witt_vector_truncation_divisibility (I : grid_index_type fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ) I := by
  rw [weight_eq_index]
  exact Int.natCast_nonneg _

theorem constant_witt_vector_converges (s : WittVector p S) :
    convergence_condition p m Γ K 0 (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) s) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff, coeff_C, trivial_valuation_membership]
  intro hn
  split_ifs with hI
  · subst hI
    exfalso
    have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    simp only [map_zero] at hn
    nlinarith
  · rfl

theorem witt_vector_zero_divisibility : convergence_condition p m Γ K 0 (1 : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) := by
  simpa using constant_witt_vector_converges (p := p) (m := m) (Γ := Γ) (K := K) (κ := κ) (1 : WittVector p S)

omit [Fact p.Prime] in
theorem witt_vector_constant_divisibility (a : κ) : convergence_condition p m Γ K Γ (teichm_ller_lift p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [teichm_ller_lift, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  rw [trivial_valuation_membership]
  intro hn
  split_ifs with hI
  · exfalso
    subst hI
    have hw : Finsupp.weight (weight_function_witt_vector_truncation_divisibility p m Γ)
        (Finsupp.single (⟨(a, j), Nat.lt_succ_of_le hj⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) 1) =
        weight_function_witt_vector_truncation_divisibility p m Γ (⟨(a, j), Nat.lt_succ_of_le hj⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1) := by
      rw [Finsupp.weight_apply]
      exact (Finsupp.sum_single_index (by simp)).trans (one_smul ℕ _)
    rw [hw] at hn
    simp only [weight_function_witt_vector_truncation_divisibility] at hn
    have h0 : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    have h1 : (Γ : ℤ) - 2 * j ≤ ((Γ - 2 * j : ℕ) : ℤ) := by omega
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rfl
end Grading

section section_name_29
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

theorem witt_vector_divisibility_add_mul (hSub : matrix_proportionality) :
    (∀ γ (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), convergence_condition p m Γ K γ a →
      convergence_condition p m Γ K γ b → convergence_condition p m Γ K γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)), convergence_condition p m Γ K γ a →
      convergence_condition p m Γ K γ' b → convergence_condition p m Γ K (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := valuation_submodule_properties (K := K) (S := S)
  obtain ⟨bound_add_diophantine_approximation_bounds_7, H_product_rule, -⟩ := hSub p m K S κ (negative_support_valuation K S) (weight_function_witt_vector_truncation_divisibility p m Γ) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (bound_add_diophantine_approximation_bounds_7 γ a b ha hb).1, H_product_rule⟩

theorem witt_vector_divisibility_finset_sum (hSub : matrix_proportionality) {α : Type} (s : Finset α)
    (f : α → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) (γ : ℤ)
    (h : ∀ i ∈ s, convergence_condition p m Γ K γ (f i)) : convergence_condition p m Γ K γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_vector_divisibility_base γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (witt_vector_divisibility_add_mul hSub).1 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_vector_divisibility_finset_prod (hSub : matrix_proportionality) {α : Type} (s : Finset α)
    (f : α → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) (γ : α → ℤ)
    (h : ∀ i ∈ s, convergence_condition p m Γ K (γ i) (f i)) :
    convergence_condition p m Γ K (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_vector_zero_divisibility (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (witt_vector_divisibility_add_mul hSub).2 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem witt_vector_divisibility_pow (hSub : matrix_proportionality) {γ : ℤ} {a : WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)}
    (ha : convergence_condition p m Γ K γ a) (n : ℕ) : convergence_condition p m Γ K (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using witt_vector_zero_divisibility (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | succ n ih =>
    rw [pow_succ]
    have := (witt_vector_divisibility_add_mul hSub).2 _ _ _ _ ih ha
    convert this using 1
    push_cast
    ring

theorem witt_vector_divisibility_multivariable (hSub : matrix_proportionality) {α : Type}
    (z : α → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1)) (hz : ∀ l, convergence_condition p m Γ K Γ (z l))
    (P : MvPolynomial α (WittVector p S)) (D : ℕ) (hP : ∀ e ∈ P.support, D ≤ e.degree) :
    convergence_condition p m Γ K (D * Γ) (eval₂ (WittVector.map C) z P) := by
  classical
  rw [eval₂_eq]
  refine witt_vector_divisibility_finset_sum hSub _ _ _ fun e he => ?_
  have log_height_bound := (witt_vector_divisibility_add_mul hSub).2 _ _ _ _ (constant_witt_vector_converges (P.coeff e))
    (witt_vector_divisibility_finset_prod hSub e.support (fun i => z i ^ e i) _ fun i _ =>
        witt_vector_divisibility_pow hSub (hz i) (e i))
  refine log_height_bound.mono ?_
  have total_coeff_degree : (D : ℤ) ≤ ∑ i ∈ e.support, (e i : ℤ) := by
    have := hP e he
    rw [Finsupp.degree_apply] at this
    exact_mod_cast this
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right total_coeff_degree (Int.natCast_nonneg Γ)

theorem witt_vector_matrix_row_divisibility (hSub : matrix_proportionality) {σ ν : Type} [Fintype κ]
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (l : σ ⊕ ν) :
    convergence_condition p m Γ K Γ (witt_vector_map_definition p m v l) := by
  refine witt_vector_divisibility_finset_sum hSub _ _ _ fun a _ => ?_
  simpa using (witt_vector_divisibility_add_mul hSub).2 _ _ _ _ (constant_witt_vector_converges (v l a)) (witt_vector_constant_divisibility a)
end section_name_29

end witt_vector_truncation_divisibility

open witt_vector_truncation_divisibility in
theorem witt_vector_divisibility_main_witt_vector_valuation_filtration_3_3 : witt_vector_truncation_divisibility := by
  intro _ hSub p _ m Γ θ k d K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v w I hΓ hk _ _ hg hI
  classical
  obtain ⟨r, hr⟩ : ∃ r : σ ⊕ ν → WittVector p (computable_with_exp_bound S fun _ : κ => m + 1), ∀ l, r l =
      eval₂ (WittVector.map C) (witt_vector_map_definition p m v) (aeval (substituted_polynomial_map p ρ x) (g l) - X l) :=
    ⟨_, fun _ => rfl⟩
  have hgy : ∀ l, eval₂ (WittVector.map C) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v) (g l) =
      witt_vector_map_definition p m v l + r l := by
    intro l
    have e := eval₂Hom_bind₁ (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1))
      (witt_vector_map_definition p m v) (substituted_polynomial_map p ρ x) (g l)
    simp only [coe_eval₂Hom, ← aeval_eq_bind₁] at e
    rw [hr, eval₂_sub, eval₂_X, e]
    show _ = _ + (eval₂ _ (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v) (g l) - _)
    abel
  have r_in_j : ∀ l, ∀ j < m + 1, (r l).coeff j ∈ ideal_of_index_lt p m Γ ((θ + 1) * p ^ m) S κ := by
    intro l j hj
    rw [mem_ideal_of_index_lt_iff]
    intro I' hI'
    have hH := witt_vector_divisibility_multivariable (m := m) (Γ := Γ) (K := K) hSub (witt_vector_map_definition p m v)
      (fun l => witt_vector_matrix_row_divisibility hSub v l) (aeval (substituted_polynomial_map p ρ x) (g l) - X l)
      ((θ + k + 1) * p ^ m + 1) (fun e he => (hg l).2.2.2 e he)
    have hm := hH j (Nat.lt_succ_iff.1 hj) I'
    rw [trivial_valuation_membership, weight_eq_index] at hm
    rw [hr]
    refine hm ?_
    have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have build_W_prime_M_F_from_E : k ≤ k * p ^ m := Nat.le_mul_of_pos_right _ hP
    have h2 : ((θ + k + 1) * p ^ m + 1) * 2 ≤ ((θ + k + 1) * p ^ m + 1) * Γ :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 := Nat.zero_le (θ * p ^ m)
    have h_det_norm_lower_bound : (θ + 1) * p ^ m + 2 * m ≤ ((θ + k + 1) * p ^ m + 1) * Γ := by nlinarith
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have h_cell_property : (((θ + 1) * p ^ m : ℕ) : ℤ) + 2 * m ≤
        (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ := by exact_mod_cast h_det_norm_lower_bound
    have h_mem_filter_2 : (index p m Γ I' : ℤ) < (((θ + 1) * p ^ m : ℕ) : ℤ) := by exact_mod_cast hI'
    have hD : (0 : ℤ) ≤ (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ - 2 * j := by
      have := Int.natCast_nonneg ((θ + 1) * p ^ m)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hpj hD]
  have hB : ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v) (evaluated_polynomial_coefficient p m x g Q) =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + (witt_vector_map_definition p m v l + r l))
        Q := by
    set ψ := (ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v)).restrictScalars K
      with hψ
    have h_fixes : ∀ s : S, ψ (C s) = C s := fun s => by
      simp [hψ, ev, algebraMap_eq]
    have h_rewrite : (WittVector.map (p := p) ψ.toRingHom).comp
        (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1)) =
          WittVector.map (p := p) (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) := by
      ext s n
      simp [WittVector.map_coeff, h_fixes]
    rw [evaluated_polynomial_coefficient, show (ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v))
      (ev K _ _ Q) = ψ (ev K _ _ Q) from rfl, ev_witt_map_commutes]
    refine ev_congr_of_coeff_eq (fun l j hj => ?_) Q
    have e1 : WittVector.map ψ.toRingHom (WittVector.map C (x l)) =
        WittVector.map (p := p) (C : S →+* computable_with_exp_bound S fun _ : κ => m + 1) (x l) := by
      rw [← RingHom.comp_apply, h_rewrite]
    have e2 : WittVector.truncate (m + 1) (eval₂ (WittVector.map C)
        (fun i => WittVector.map ψ.toRingHom (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S i)) (g l)) =
        WittVector.truncate (m + 1)
          (eval₂ (WittVector.map C) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v) (g l)) := by
      refine truncate_eval2_congr _ (fun l' => ?_) _
      rw [witt_truncate_eq_iff]
      intro i hi
      simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, hi, dite_true, hψ, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      exact aeval_X _ (⟨(l', i), hi⟩ : tree_node_tree_pullback_submodule fun _ : σ ⊕ ν => m + 1)
    rw [← hgy l]
    refine (witt_truncate_eq_iff (n := m + 1)).1 ?_ j hj
    rw [map_add, map_add, map_add, coe_eval₂Hom, MvPolynomial.hom_eval₂, h_rewrite, e1, e2]
  have hD : ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) +
      (witt_vector_map_definition p m v l + r l)) Q - edge_point p m x v Q ∈ ideal_of_index_lt p m Γ
          ((θ + 1) * p ^ m) S κ := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, show edge_point p m x v Q =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + witt_vector_map_definition p m v l) Q from rfl,
      ev_witt_map_commutes, ev_witt_map_commutes]
    refine ev_congr_of_coeff_eq (fun l j hj => ?_) Q
    refine (witt_truncate_eq_iff (n := m + 1)).1 ?_ j hj
    rw [← add_assoc, map_add, map_add (WittVector.truncate (m + 1))]
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (Ideal.Quotient.mkₐ K
            (ideal_of_index_lt p m Γ ((θ + 1) * p ^ m) S κ)).toRingHom
          (r l)) = WittVector.truncate (m + 1) 0 := by
      rw [witt_truncate_eq_iff]
      intro i hi
      simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem.2 (r_in_j l i hi)]
    rw [h0, map_zero, add_zero]
  have hc := (mem_ideal_of_index_lt_iff.1 hD) I hI
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hB, hc]

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)
open witt_filtration_ideal_properties

private theorem sum_equals_finsupp_weight_finsupp_weight_graded_submodule {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : grid_index_type fun _ : ι => m + 1) :
    ∑ l, level_weight p I l = Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [level_weight, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_bound_by_index_under_size_condition {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : grid_index_type fun _ : κ => m + 1) : 2 * ∑ k, level_weight p I k ≤ index p m Γ I := by
  rw [sum_equals_finsupp_weight_finsupp_weight_graded_submodule, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem main_result_part_three_holds : main_result_part_three := by
  intro sl_condition hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [coeff_monomial_witt_poly ρ x v A I' I]
  refine coeff_in_supremum_submodule ρ x v A _ _ _ fun d hd => ⟨⟨count_with_offset hSub hΓ ρ x v A I' I d hd,
    weight_bound_coefficient hSub ρ x v A I' I d hd⟩, coeff_in_filtered_submodule sl_condition hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := count_with_offset hSub hΓ ρ x v A I' I d hd
  have h2 := weight_bound_coefficient hSub ρ x v A I' I d hd
  have h3 := sum_bound_by_index_under_size_condition (p := p) hΓ I
  have h4 := sum_bound_by_index_under_size_condition (p := p) hΓ I'
  rw [sum_equals_finsupp_weight_finsupp_weight_graded_submodule] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => level_weight p I a)
  have reduction_coordinate_height_dichotomy : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI reduction_coordinate_height_dichotomy
  generalize k * p ^ m = C at reduction_coordinate_height_dichotomy ⊢
  omega

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom perturbed_point)

private lemma ghost_component_vanishes (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : tree_lift_data p κ (witt_mv_polynomial K n ι)) (theorem_implies : (k : ℝ) < t) :
    perturbed_point p K n t k r = ⊥ := by
  have h : (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h₁
    rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ degree_2 p 1 a := h₁ ha
    have e₂ : degree_2 p 1 a ≤ k := h₂ ha
    linarith
  rw [perturbed_point, h, Submodule.map_bot]

private lemma constant_coeff_commutes_with_witt_map (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : tree_lift_data p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : ι => m + 1) K) P).coeff 0) =
      (witt_vector_eval_hom p K x P).coeff 0 := by
  let f : witt_mv_polynomial K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (witt_vector_eval_hom p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, witt_vector_eval_hom, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, witt_vector_eval_hom, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, teichm_ller_lift, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem witt_vector_vanishing_under_unit_condition : vanishing_under_unit_condition_witt_vector_valuation_filtration_3_3 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x theorem_implies hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [ghost_component_vanishes p (m + 1) _ (by exact_mod_cast theorem_implies), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have left_kernel_of_one_minus_eps : (witt_vector_eval_hom p K (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) K) (jacobian_matrix_outside_set ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := constant_coeff_commutes_with_witt_map p m x (jacobian_matrix_outside_set ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ left_kernel_of_one_minus_eps)

end bounded_height_framework.witt_vector_valuation_filtration

end
