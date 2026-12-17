module
public import Mathlib

@[expose] public section

namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
open Polynomial

section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]

def theta_image_set (W : Submodule A M) : Submodule A M where
  carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
  zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact W.zero_mem⟩
  add_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨b * a, mul_ne_zero hb ha, by
    rw [smul_add, mul_smul, mul_comm, mul_smul]
    exact W.add_mem (W.smul_mem b hx) (W.smul_mem a hy)⟩
  smul_mem' := fun c _ ⟨a, ha, hx⟩ => ⟨a, ha, by rw [smul_comm]; exact W.smul_mem c hx⟩

theorem submodule_le_saturation_hasse_derivative_conjugation_saturation_3 (W : Submodule A M) : W ≤ theta_image_set W := fun x hx => ⟨1, one_ne_zero, by rwa [one_smul]⟩

theorem saturation_closed_under_smul {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ theta_image_set W) :
    x ∈ theta_image_set W :=
  let ⟨b, hb, hbx⟩ := h
  ⟨b * a, mul_ne_zero hb ha, by rw [mul_smul]; exact hbx⟩

theorem dependent_family_has_torsion_element {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
    ∃ m < n, v m ∈ theta_image_set (Submodule.span A (Set.range fun i : Fin m => v i)) := by
  classical
  have hex : ∃ k, ¬ LinearIndependent A fun i : Fin k => v i := ⟨n, h⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    exact Nat.exists_eq_succ_of_ne_zero fun h0 =>
      (h0 ▸ Nat.find_spec hex) linearIndependent_empty_type
  have hind : LinearIndependent A fun i : Fin m => v i :=
    not_not.1 (Nat.find_min hex (by omega : m < Nat.find hex))
  obtain ⟨g, hsum, j, hj⟩ := Fintype.not_linearIndependent_iff.1 (hm ▸ Nat.find_spec hex)
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at hsum
  have hl : g (Fin.last m) ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hsum
    have hz := Fintype.linearIndependent_iff.1 hind _ hsum
    induction j using Fin.lastCases with
    | last => exact hj h0
    | cast i => exact hj (hz i)
  refine ⟨m, by have := Nat.find_min' hex h; omega, g (Fin.last m), hl, ?_⟩
  rw [eq_neg_of_add_eq_zero_right hsum]
  exact Submodule.neg_mem _
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem iterate_in_saturation (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x)
    {x : M} {m : ℕ}
    (hm : T^[m] x ∈ theta_image_set (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) :
    T^[k] x ∈ theta_image_set (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x)
  have base : ∀ i ≤ m, T^[i] x ∈ theta_image_set W := fun i hi => hi.lt_or_eq.elim
    (fun hi => submodule_le_saturation_hasse_derivative_conjugation_saturation_3 W (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)) fun h => h ▸ hm
  let U : Submodule A M :=
    { carrier := {z | z ∈ theta_image_set W ∧ T z ∈ theta_image_set W}
      zero_mem' := ⟨(theta_image_set W).zero_mem, by rw [map_zero]; exact (theta_image_set W).zero_mem⟩
      add_mem' := fun ⟨hy, h_t_eq_s⟩ ⟨hz, w_matrix_bound⟩ =>
        ⟨(theta_image_set W).add_mem hy hz, by rw [map_add]; exact (theta_image_set W).add_mem h_t_eq_s w_matrix_bound⟩
      smul_mem' := fun a _ ⟨hz, w_matrix_bound⟩ => ⟨(theta_image_set W).smul_mem a hz, by
        obtain ⟨b, hb⟩ := hT a
        rw [hb]; exact (theta_image_set W).add_mem ((theta_image_set W).smul_mem a w_matrix_bound) ((theta_image_set W).smul_mem b hz)⟩ }
  have hWU : W ≤ U := Submodule.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    refine ⟨base i i.2.le, ?_⟩
    have hs := base (i + 1) i.2
    rwa [Function.iterate_succ_apply'] at hs
  have step : ∀ z ∈ theta_image_set W, T z ∈ theta_image_set W := fun z hz => by
    obtain ⟨a, ha, h_z_prop⟩ := hz
    obtain ⟨b, hb⟩ := hT a
    obtain ⟨-, h1⟩ := hWU h_z_prop
    rw [hb] at h1
    exact saturation_closed_under_smul ha
      ((Submodule.add_mem_iff_left _ ((theta_image_set W).smul_mem b ⟨a, ha, h_z_prop⟩)).1 h1)
  induction k with
  | zero => exact base 0 (Nat.zero_le m)
  | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih

theorem independent_family_card_bound {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
    (h : ∀ i, w i ∈ theta_image_set (Submodule.span A (Set.range v))) : n ≤ m := by
  classical
  choose a ha haw using h
  have hli : LinearIndependent A fun i => a i • w i := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have hgi := Fintype.linearIndependent_iff.1 hw (fun j => g j * a j)
      (by simpa only [mul_smul] using hg) i
    exact (mul_eq_zero.1 hgi).resolve_right (ha i)
  have hc := (linearIndependent_le_span_aux' _ hli (Set.range v)
    (by rintro _ ⟨i, rfl⟩; exact haw i)).trans (Fintype.card_range_le v)
  simpa only [Fintype.card_fin] using hc
end saturation

section polynomial
variable {A : Type*} [CommRing A]

structure principal_element_conditions (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c

variable {T : A[X] →+ A[X]}

theorem principal_element_conditions.smul (h : principal_element_conditions T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by simp only [smul_eq_C_mul, h.mul, hb]; ring⟩

theorem principal_element_conditions.differential_operator_degree_bound_on_powers (h : principal_element_conditions T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
  obtain ⟨c, hc⟩ := h.var
  induction k with
  | zero => obtain ⟨b, hb⟩ := h.const 1; rw [pow_zero, ← C_1, hb]; exact (natDegree_C b).le
  | succ k ih =>
    rw [pow_succ, h.mul, hc]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans ?_)
      (natDegree_mul_le.trans ?_)
    exacts [(natDegree_X_pow_le k).trans (Nat.le_succ k),
      by have := natDegree_X_le (R := A); omega]

theorem principal_element_conditions.splits_as_degree_bound (h : principal_element_conditions T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  have hs := natDegree_sum_le_of_forall_le (Finset.range (f.natDegree + 1))
    (fun k => T (C (f.coeff k) * X ^ k)) (n := f.natDegree) fun k hk => by
      have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      obtain ⟨b, hb⟩ := h.const (f.coeff k)
      rw [h.mul, hb]
      exact natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le _ _).trans ((h.differential_operator_degree_bound_on_powers k).trans hk'))
        ((natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le k).trans hk'))
  rwa [← map_sum, ← f.as_sum_range_C_mul_X_pow] at hs

theorem principal_element_conditions.differential_operator_iterate_degree_bound (h : principal_element_conditions T) (f : A[X]) (i : ℕ) :
    (T^[i] f).natDegree ≤ f.natDegree := by
  induction i generalizing f with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]; exact (ih (T f)).trans (h.splits_as_degree_bound f)

theorem linear_combination_coefficient_decomposition {d : ℕ} {v : Fin (d + 1) → A[X]} (boolean_component_weight : ∀ i, (v i).natDegree ≤ d)
    (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1),
        monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  have tendsto_v : ∀ i, v i = ∑ k : Fin (d + 1), monomial k ((v i).coeff k) := fun i => by
    rw [← Finset.sum_range fun k => monomial k ((v i).coeff k)]
    exact (v i).as_sum_range' _ (Nat.lt_succ_of_le (boolean_component_weight i))
  conv_lhs => enter [2, i]; rw [tendsto_v i]
  simp only [Finset.smul_sum, smul_monomial, smul_eq_mul, Matrix.vecMul, dotProduct,
    Matrix.of_apply, map_sum]
  exact Finset.sum_comm

theorem coefficient_matrix_determinant_as_linear_combination {d : ℕ} {v : Fin (d + 1) → A[X]} (boolean_component_weight : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A,
      C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det = ∑ i, g i • v i := by
  set M := Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  have key : ∀ k, Matrix.vecMul (M.adjugate 0) M k =
      (M.det • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) A)) 0 k :=
    fun k => congrFun (congrFun (Matrix.adjugate_mul M) 0) k
  rw [linear_combination_coefficient_decomposition boolean_component_weight, ← hM]
  simp [key, Matrix.one_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem iterated_derivatives_linearly_independent {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  have hlc : f.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.1 hf
  have hfac : ∀ i ≤ f.natDegree, ((f.natDegree.descFactorial i : ℕ) : A) ≠ 0 := fun i hi h0 => by
    rw [CharP.cast_eq_zero_iff A p] at h0
    have hd := h0.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
    exact absurd ((Fact.out : p.Prime).dvd_factorial.1 hd) (by omega)
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have key : ∀ i : Fin (f.natDegree + 1), (∀ j < i, g j = 0) → g i = 0 := fun i hlt => by
    have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
    have hc := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
    simp only [finsetSum_coeff, coeff_smul, coeff_zero, coeff_iterate_derivative, smul_eq_mul] at hc
    rw [Finset.sum_eq_single i] at hc
    · rw [Nat.sub_add_cancel hi, nsmul_eq_mul] at hc
      exact (mul_eq_zero.1 hc).resolve_right (mul_ne_zero (hfac _ hi) hlc)
    · intro j _ hji
      obtain hj | hj := lt_or_gt_of_ne hji
      · rw [hlt j hj, zero_mul]
      · have hj' : (i : ℕ) < j := hj
        rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < f.natDegree - i + j), smul_zero,
          mul_zero]
    · simp
  exact fun i => WellFoundedLT.induction i key

theorem principal_element_conditions.iterated_differential_operator_linear_independence (h : principal_element_conditions T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra not_indep_x
  obtain ⟨m, hm, boolean_component_weight⟩ := dependent_family_has_torsion_element (fun i => T^[i] f) not_indep_x
  have hd : (⇑T)^[p] = ⇑derivative := funext hT
  have hle := independent_family_card_bound (v := fun i : Fin m => T^[i] f) (iterated_derivatives_linearly_independent hf hp)
    fun i => by
      have hi := iterate_in_saturation T h.smul boolean_component_weight (p * i)
      rwa [Function.iterate_mul, hd] at hi
  omega

theorem principal_element_conditions.one_point_det_ne_zero (h : principal_element_conditions T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg0, h_vec_mul_zero_2⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg0 (funext fun i => Fintype.linearIndependent_iff.1 (h.iterated_differential_operator_linear_independence hT hf hp) g ?_ i)
  rw [linear_combination_coefficient_decomposition fun i => h.differential_operator_iterate_degree_bound f i, h_vec_mul_zero_2]
  simp
end polynomial

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
