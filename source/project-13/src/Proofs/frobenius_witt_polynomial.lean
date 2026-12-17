import Proofs.witt_vector_decomposition
import Proofs.witt_vector_truncation_4
import Proofs.witt_vector_shift_coeff
import Proofs.witt_vector_coeff_identities
import Proofs.witt_vector_poly_map

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)

namespace frobenius_ghost_teichmuller

section scaled_metric_space
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R]

private abbrev iterated_laurent_mv_polynomial_type (R ι κ : Type) [CommRing R] (m : ℕ) : Type :=
  computable_with_exp_bound (computable_with_exp_bound (LaurentPolynomial R) fun _ : ι => m + 1) fun _ : κ => m + 1

variable (p m) in
private def frobenius_like_ring_hom (R ι : Type) [CommRing R] :
    computable_with_exp_bound R (fun _ : ι => m + 1) →+* computable_with_exp_bound (LaurentPolynomial R) fun _ : ι => m + 1 :=
  (mv_poly_variable_scaling fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => LaurentPolynomial.T (-1) ^ p ^ v.1.2).comp
    (MvPolynomial.map LaurentPolynomial.C)

variable (p m) in
private def variable_substitution_ring_hom [DecidableEq κ] (k : κ) :
    computable_with_exp_bound (computable_with_exp_bound R fun _ : ι => m + 1) (fun _ : κ => m + 1) →+* iterated_laurent_mv_polynomial_type R ι κ m :=
  (mv_poly_variable_scaling fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) =>
    C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)).comp
    (MvPolynomial.map (frobenius_like_ring_hom p m R ι))

omit [Fact p.Prime] in
private theorem frobenius_map_on_constant_frobenius_ghost_teichmuller (r : R) :
    frobenius_like_ring_hom p m R ι (C r) = C (LaurentPolynomial.C r) := by
  rw [frobenius_like_ring_hom, RingHom.comp_apply, map_C, mv_poly_variable_scaling, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem frobenius_map_on_variable_frobenius_ghost_teichmuller (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    frobenius_like_ring_hom p m R ι (X v) = C (LaurentPolynomial.T (-1) ^ p ^ v.1.2) * X v := by
  rw [frobenius_like_ring_hom, RingHom.comp_apply, map_X, mv_poly_variable_scaling, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem substitution_map_on_constant [DecidableEq κ] (k : κ) (s : computable_with_exp_bound R fun _ : ι => m + 1) :
    variable_substitution_ring_hom p m k (C s : computable_with_exp_bound (computable_with_exp_bound R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (frobenius_like_ring_hom p m R ι s) := by
  rw [variable_substitution_ring_hom, RingHom.comp_apply, map_C, mv_poly_variable_scaling, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem substitution_map_on_variable [DecidableEq κ] (k : κ) (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) :
    variable_substitution_ring_hom p m k (X v : computable_with_exp_bound (computable_with_exp_bound R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)) * X v := by
  rw [variable_substitution_ring_hom, RingHom.comp_apply, map_X, mv_poly_variable_scaling, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem coeff_coeff_of_witt_map [DecidableEq κ] (k : κ)
    (g : computable_with_exp_bound (computable_with_exp_bound R fun _ : ι => m + 1) fun _ : κ => m + 1) (I : grid_index_type fun _ : κ => m + 1)
    (c : grid_index_type fun _ : ι => m + 1) :
    ((variable_substitution_ring_hom p m k g).coeff I).coeff c = LaurentPolynomial.C ((g.coeff I).coeff c) *
      LaurentPolynomial.T ((level_weight p I k : ℤ) -
        (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ)) := by
  rw [variable_substitution_ring_hom, RingHom.comp_apply, mv_poly_variable_scaling_coeff, coeff_map,
    finsupp_prod_weight_pow I (fun v => if v.1.1 = k then p ^ v.1.2 else 0), ← map_pow, coeff_C_mul,
    frobenius_like_ring_hom, RingHom.comp_apply, mv_poly_variable_scaling_coeff, coeff_map,
    finsupp_prod_weight_pow c (fun v => p ^ v.1.2), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  simp only [level_weight, mul_one, mul_neg]
  ring

end scaled_metric_space

section Bounded
variable {R ι κ : Type} [CommRing R] {m : ℕ}

variable (R ι κ m) in
private def valuation_add_subgroup_frobenius_ghost_teichmuller (D : ℤ) : AddSubgroup (iterated_laurent_mv_polynomial_type R ι κ m) :=
  mv_poly_coeff_subgroup (mv_poly_coeff_subgroup (laurent_vanishing_above R D))

private theorem valuation_mul_mem {D E : ℤ} {g h : iterated_laurent_mv_polynomial_type R ι κ m} (hg : g ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m D)
    (hh : h ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m E) : g * h ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m (D + E) :=
  mv_polynomial_mul_mem_of_add_subgroup_prod (fun _ hx _ hy => mv_polynomial_mul_mem_of_add_subgroup_prod (fun _ ha _ hb => laurent_vanishing_mul ha hb) hx hy) hg hh

private theorem height_le_mono {D E : ℤ} (h : D ≤ E) : valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m D ≤ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m E :=
  mv_polynomial_ideal_mono (mv_polynomial_ideal_mono (laurent_vanishing_mono h))

private theorem one_mem_valuation_zero : (1 : LaurentPolynomial R) ∈ laurent_vanishing_above R 0 := by
  simpa using laurent_constant_in_vanishing_zero (1 : R)

private theorem C_mem_valuation {b : LaurentPolynomial R} {D : ℤ} (hb : b ∈ laurent_vanishing_above R D) :
    (C (C b) : iterated_laurent_mv_polynomial_type R ι κ m) ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m D :=
  constant_in_ideal_of_add_subgroup (constant_in_ideal_of_add_subgroup hb)

private theorem X_mem_valuation_zero (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) :
    (X v : iterated_laurent_mv_polynomial_type R ι κ m) ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m 0 :=
  variable_in_ideal_of_one_in_subgroup (by simpa using constant_in_ideal_of_add_subgroup (σ := tree_node_tree_pullback_submodule fun _ : ι => m + 1) one_mem_valuation_zero) v

private theorem CX_mem_valuation_zero (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    (C (X v) : iterated_laurent_mv_polynomial_type R ι κ m) ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m 0 :=
  constant_in_ideal_of_add_subgroup (variable_in_ideal_of_one_in_subgroup one_mem_valuation_zero v)

private theorem valuation_pow_mem {D : ℤ} {g : iterated_laurent_mv_polynomial_type R ι κ m} (hg : g ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m D)
    (e : ℕ) : g ^ e ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m (e * D) := by
  induction e with
  | zero => simpa using C_mem_valuation (R := R) (ι := ι) (κ := κ) (m := m) one_mem_valuation_zero
  | succ e ih =>
    rw [pow_succ]
    have := valuation_mul_mem ih hg
    rwa [show ((e : ℤ) * D + D) = ((e + 1 : ℕ) : ℤ) * D by push_cast; ring] at this

private theorem valuation_finset_prod_mem {α : Type} (s : Finset α) (f : α → iterated_laurent_mv_polynomial_type R ι κ m)
    (d : α → ℤ) (h : ∀ i ∈ s, f i ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m (d i)) :
    ∏ i ∈ s, f i ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C_mem_valuation (R := R) (ι := ι) (κ := κ) (m := m) one_mem_valuation_zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact valuation_mul_mem (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable (R ι κ m) in
private def valuation_zero_subring_frobenius_ghost_teichmuller : Subring (iterated_laurent_mv_polynomial_type R ι κ m) where
  carrier := valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m 0
  mul_mem' hg hh := by simpa using valuation_mul_mem hg hh
  one_mem' := by simpa using C_mem_valuation (R := R) (ι := ι) (κ := κ) (m := m) one_mem_valuation_zero
  add_mem' := (valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m 0).add_mem
  zero_mem' := (valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m 0).zero_mem
  neg_mem' := (valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m 0).neg_mem

end Bounded

section Points
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ]

variable (m) in
private def iterated_C_ring_hom (R ι κ : Type) [CommRing R] : R →+* iterated_laurent_mv_polynomial_type R ι κ m :=
  C.comp (C.comp LaurentPolynomial.C)

variable (p m) in
private def ghost_map_kappa (R ι κ : Type) [CommRing R] : tree_lift_data p κ (iterated_laurent_mv_polynomial_type R ι κ m) :=
  teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound (LaurentPolynomial R) fun _ : ι => m + 1)

variable (p m) in
private def ghost_map_iota (R ι κ : Type) [CommRing R] : tree_lift_data p ι (iterated_laurent_mv_polynomial_type R ι κ m) :=
  tree_lift_data.map C (teichm_ller_lift p (fun _ : ι => m + 1) (LaurentPolynomial R))

variable (p m) in
private def teichmuller_times_ghost (R ι : Type) [CommRing R] (k : κ) : WittVector p (iterated_laurent_mv_polynomial_type R ι κ m) :=
  WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : iterated_laurent_mv_polynomial_type R ι κ m) *
    ghost_map_kappa p m R ι κ k

variable (p m) in
private def witt_vector_lift_frobenius_ghost_teichmuller (x : tree_lift_data p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    tree_lift_data p ι (iterated_laurent_mv_polynomial_type R ι κ m) := fun l =>
  WittVector.map (iterated_C_ring_hom m R ι κ) (x l) + ghost_map_iota p m R ι κ l * ghost_map_kappa p m R ι κ k +
    ∑ k' ∈ Finset.univ.erase k, WittVector.map (iterated_C_ring_hom m R ι κ) (ν l k') *
      ghost_map_kappa p m R ι κ k'

omit [Fact p.Prime] [Fintype κ] in
private theorem ghost_map_comp_c_c (k : κ) :
    (variable_substitution_ring_hom p m k).comp (C.comp C) = iterated_C_ring_hom m R ι κ := by
  refine RingHom.ext fun r => ?_
  simp [substitution_map_on_constant, frobenius_map_on_constant_frobenius_ghost_teichmuller, iterated_C_ring_hom]

omit [Fintype κ] in
private theorem ghost_map_teichmuller_eval [CharP (iterated_laurent_mv_polynomial_type R ι κ m) p] (k k' : κ) :
    WittVector.map (variable_substitution_ring_hom p m k) (teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound R fun _ : ι => m + 1) k') =
      if k' = k then teichmuller_times_ghost p m R ι k else ghost_map_kappa p m R ι κ k' := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, witt_polynomial_coeff]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, teichmuller_times_ghost, teichmuller_mul_coeff_frobenius_ghost_teichmuller, ghost_map_kappa, witt_polynomial_coeff]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [substitution_map_on_variable]
      simp [map_pow]
    · simp [hj]
  · simp only [hk, ↓reduceIte, ghost_map_kappa, witt_polynomial_coeff]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [substitution_map_on_variable]
      simp [hk]
    · simp [hj]

omit [Fintype κ] in
private theorem ghost_map_comp_teichmuller_neg_one [CharP (iterated_laurent_mv_polynomial_type R ι κ m) p] (k : κ) (l : ι) :
    WittVector.map ((variable_substitution_ring_hom p m k).comp C) (teichm_ller_lift p (fun _ : ι => m + 1) R l) =
      WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : iterated_laurent_mv_polynomial_type R ι κ m) *
        ghost_map_iota p m R ι κ l := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, teichmuller_mul_coeff_frobenius_ghost_teichmuller, ghost_map_iota, tree_lift_data.map, WittVector.map_coeff,
    witt_polynomial_coeff, witt_polynomial_coeff]
  split_ifs with hj
  · rw [RingHom.comp_apply, substitution_map_on_constant, frobenius_map_on_variable_frobenius_ghost_teichmuller, map_mul, map_pow, map_pow]
    rfl
  · simp

end Points

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

omit [Fact p.Prime] [Fintype κ] in
private theorem ghost_map_algebra_map_compat (k : κ) (r : K) :
    variable_substitution_ring_hom p m k (algebraMap K (computable_with_exp_bound (computable_with_exp_bound R fun _ : ι => m + 1) fun _ : κ => m + 1) r) =
      algebraMap K (iterated_laurent_mv_polynomial_type R ι κ m) r := by
  simp [substitution_map_on_constant, frobenius_map_on_constant_frobenius_ghost_teichmuller,
    LaurentPolynomial.algebraMap_apply]

private theorem ghost_map_eval_formula [CharP (iterated_laurent_mv_polynomial_type R ι κ m) p] (Q : witt_mv_polynomial K (m + 1) ι)
    (x : tree_lift_data p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    variable_substitution_ring_hom p m k (edge_point p m (tree_lift_data.map C x) (witt_matrix_column_update p m a k ν) Q) =
      ev K _ (fun l => witt_vector_lift_frobenius_ghost_teichmuller p m x ν k l + (a l : WittVector p _) * teichmuller_times_ghost p m R ι k)
        Q := by
  rw [edge_point, ev_map_commute _ (ghost_map_algebra_map_compat k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have hBA : WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : iterated_laurent_mv_polynomial_type R ι κ m) *
      WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : iterated_laurent_mv_polynomial_type R ι κ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have h_prod_bound : ∑ k' ∈ Finset.univ.erase k, WittVector.map (variable_substitution_ring_hom p m k)
      (WittVector.map C (witt_matrix_column_update p m a k ν l k') *
        teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound R fun _ : ι => m + 1) k') =
      ∑ k' ∈ Finset.univ.erase k, WittVector.map (iterated_C_ring_hom m R ι κ) (ν l k') *
        ghost_map_kappa p m R ι κ k' := by
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have kernel_nonzero := Finset.ne_of_mem_erase hk'
    simp only [witt_matrix_column_update, kernel_nonzero, ↓reduceIte, map_mul, witt_vector_map_compose, ghost_map_comp_c_c,
      ghost_map_teichmuller_eval]
  have hk : WittVector.map (variable_substitution_ring_hom p m k) (WittVector.map C (witt_matrix_column_update p m a k ν l k) *
      teichm_ller_lift p (fun _ : κ => m + 1) (computable_with_exp_bound R fun _ : ι => m + 1) k) =
      ((a l : WittVector p _) + WittVector.teichmuller p
        (C (C (LaurentPolynomial.T (-1))) : iterated_laurent_mv_polynomial_type R ι κ m) * ghost_map_iota p m R ι κ l) *
        teichmuller_times_ghost p m R ι k := by
    simp only [witt_matrix_column_update, ↓reduceIte, map_mul, map_add, map_natCast, witt_vector_map_compose,
      ghost_map_comp_teichmuller_neg_one, ghost_map_teichmuller_eval]
  simp only [tree_lift_data.map]
  rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h_prod_bound, hk, witt_vector_map_compose,
    witt_vector_map_compose, RingHom.comp_assoc, ghost_map_comp_c_c, witt_vector_lift_frobenius_ghost_teichmuller, teichmuller_times_ghost]
  linear_combination (ghost_map_iota p m R ι κ l * ghost_map_kappa p m R ι κ k) * hBA

end Expansion

section Universal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

variable (p m K) in
private def ghost_map_ring_hom_def (x : tree_lift_data p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    computable_with_exp_bound (computable_with_exp_bound K fun _ : ι => m + 1) (fun _ : Unit => m + 1) →+* iterated_laurent_mv_polynomial_type R ι κ m :=
  eval₂Hom (aeval fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (witt_vector_lift_frobenius_ghost_teichmuller p m x ν k v.1.1).coeff v.1.2 :
      computable_with_exp_bound K (fun _ : ι => m + 1) →ₐ[K] iterated_laurent_mv_polynomial_type R ι κ m).toRingHom
    fun v => (teichmuller_times_ghost p m R ι k).coeff v.1.2

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem algebra_map_as_double_C (r : K) :
    algebraMap K (iterated_laurent_mv_polynomial_type R ι κ m) r = C (C (LaurentPolynomial.C (algebraMap K R r))) := by
  simp [LaurentPolynomial.algebraMap_apply]

private theorem ghost_map_ring_hom_sends_algebra_map_to_self (x : tree_lift_data p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ)
    (r : K) : ghost_map_ring_hom_def p m K x ν k (algebraMap K _ r) = algebraMap K _ r := by
  simp [ghost_map_ring_hom_def, MvPolynomial.algebraMap_eq]

private theorem ghost_map_ring_hom_eval_formula [CharP (iterated_laurent_mv_polynomial_type R ι κ m) p] (Q : witt_mv_polynomial K (m + 1) ι)
    (x : tree_lift_data p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    ghost_map_ring_hom_def p m K x ν k (edge_point p m (teichm_ller_lift p (fun _ : ι => m + 1) K)
        (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q) =
      ev K _ (fun l => WittVector.init (m + 1) (witt_vector_lift_frobenius_ghost_teichmuller p m x ν k l) +
        (a l : WittVector p _) * teichmuller_times_ghost p m R ι k) Q := by
  rw [edge_point, ev_map_commute _ (ghost_map_ring_hom_sends_algebra_map_to_self x ν k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have h1 : WittVector.map (ghost_map_ring_hom_def p m K x ν k)
      (WittVector.map C (teichm_ller_lift p (fun _ : ι => m + 1) K l)) =
      WittVector.init (m + 1) (witt_vector_lift_frobenius_ghost_teichmuller p m x ν k l) := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, witt_polynomial_coeff, witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
    split_ifs with hj
    · simp [ghost_map_ring_hom_def]
    · simp
  have h2 : ∀ u : Unit, WittVector.map (ghost_map_ring_hom_def p m K x ν k)
      (teichm_ller_lift p (fun _ : Unit => m + 1) (computable_with_exp_bound K fun _ : ι => m + 1) u) = teichmuller_times_ghost p m R ι k := by
    intro u
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, witt_polynomial_coeff]
    split_ifs with hj
    · simp [ghost_map_ring_hom_def]
    · rw [teichmuller_times_ghost, teichmuller_mul_coeff_frobenius_ghost_teichmuller, ghost_map_kappa, witt_polynomial_coeff]
      simp [hj]
  simp only [tree_lift_data.map, Fintype.sum_unique, Matrix.of_apply, map_add, map_mul, map_natCast, h1, h2]

private theorem coeff_in_subring_range (x : tree_lift_data p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) (l : ι) :
    witt_vector_lift_frobenius_ghost_teichmuller p m x ν k l ∈ (WittVector.map (p := p) (valuation_zero_subring_frobenius_ghost_teichmuller R ι κ m).subtype).range := by
  have hc : ∀ w : WittVector p R, WittVector.map (iterated_C_ring_hom m R ι κ) w ∈
      (WittVector.map (p := p) (valuation_zero_subring_frobenius_ghost_teichmuller R ι κ m).subtype).range := fun w =>
    witt_map_range_coeff.2 fun j => by
      rw [WittVector.map_coeff]
      exact C_mem_valuation (laurent_constant_in_vanishing_zero _)
  have hz : ghost_map_iota p m R ι κ l ∈
      (WittVector.map (p := p) (valuation_zero_subring_frobenius_ghost_teichmuller R ι κ m).subtype).range :=
    witt_map_range_coeff.2 fun j => by
      rw [ghost_map_iota, tree_lift_data.map, WittVector.map_coeff, witt_polynomial_coeff]
      split_ifs
      · exact CX_mem_valuation_zero _
      · rw [map_zero]
        exact (valuation_zero_subring_frobenius_ghost_teichmuller R ι κ m).zero_mem
  have hu : ∀ k', ghost_map_kappa p m R ι κ k' ∈
      (WittVector.map (p := p) (valuation_zero_subring_frobenius_ghost_teichmuller R ι κ m).subtype).range := fun k' =>
    witt_map_range_coeff.2 fun j => by
      rw [ghost_map_kappa, witt_polynomial_coeff]
      split_ifs
      · exact X_mem_valuation_zero _
      · exact (valuation_zero_subring_frobenius_ghost_teichmuller R ι κ m).zero_mem
  exact add_mem (add_mem (hc _) (mul_mem hz (hu k))) (sum_mem fun k' _ => mul_mem (hc _) (hu k'))

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem aeval_into_subring (g : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) → iterated_laurent_mv_polynomial_type R ι κ m)
    (hg : ∀ v, g v ∈ valuation_zero_subring_frobenius_ghost_teichmuller R ι κ m) (q : computable_with_exp_bound K fun _ : ι => m + 1) :
    aeval g q ∈ valuation_zero_subring_frobenius_ghost_teichmuller R ι κ m := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, algebra_map_as_double_C]
    exact C_mem_valuation (laurent_constant_in_vanishing_zero _)
  | add f h hf hh =>
    rw [map_add]
    exact add_mem hf hh
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    exact mul_mem hf (hg v)

omit [Fintype κ] [DecidableEq κ] in
private theorem teichmuller_coeff_divisibility [CharP (iterated_laurent_mv_polynomial_type R ι κ m) p] (k : κ) (j : ℕ) :
    (teichmuller_times_ghost p m R ι k).coeff j ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m ((p ^ j : ℕ) : ℤ) := by
  rw [teichmuller_times_ghost, teichmuller_mul_coeff_frobenius_ghost_teichmuller]
  have h1 := valuation_pow_mem (C_mem_valuation (ι := ι) (κ := κ) (m := m)
    (laurent_T_in_vanishing (R := R) 1)) (p ^ j)
  have h2 : (ghost_map_kappa p m R ι κ k).coeff j ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m 0 := by
    rw [ghost_map_kappa, witt_polynomial_coeff]
    split_ifs
    · exact X_mem_valuation_zero _
    · exact (valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m 0).zero_mem
  simpa using valuation_mul_mem h1 h2

omit [Fact p.Prime] in
private theorem nat_degree_weight_sum (γ : grid_index_type fun _ : Unit => m + 1) :
    ((level_weight p γ () : ℕ) : ℤ) = ∑ v ∈ γ.support, (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ) := by
  simp [level_weight, Finsupp.weight_apply, Finsupp.sum]

private theorem bounded_degree_eval_in_ideal [CharP (iterated_laurent_mv_polynomial_type R ι κ m) p] (x : tree_lift_data p ι R)
    (ν : Matrix ι κ (WittVector p R)) (k : κ) (D : ℕ)
    (P : computable_with_exp_bound (computable_with_exp_bound K fun _ : ι => m + 1) fun _ : Unit => m + 1)
    (hP : ∀ γ ∈ P.support, level_weight p γ () ≤ D) : ghost_map_ring_hom_def p m K x ν k P ∈ valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m D := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun γ hγ => ?_
  rw [ghost_map_ring_hom_def, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := aeval_into_subring (K := K) _
    (fun v => witt_map_range_coeff.1 (coeff_in_subring_range x ν k v.1.1) v.1.2) (P.coeff γ)
  have h2 := valuation_finset_prod_mem γ.support
    (fun v => (teichmuller_times_ghost p m R ι k).coeff v.1.2 ^ γ v)
    (fun v => (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ))
    (fun v _ => valuation_pow_mem (teichmuller_coeff_divisibility k v.1.2) (γ v))
  rw [← nat_degree_weight_sum] at h2
  have h3 := valuation_mul_mem h1 h2
  rw [zero_add] at h3
  exact height_le_mono (by exact_mod_cast hP γ hγ) h3

end Universal

end frobenius_ghost_teichmuller

open frobenius_ghost_teichmuller in
theorem main_theorem_instance_witt_vector_valuation_filtration_3_3 : frobenius_ghost_teichmuller := by
  intro p _ m B T K R ι κ _ _ _ _ _ _ _ Q x ν a k I ha hdir hI c hc
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact absurd (Subsingleton.elim _ _) (mem_support_iff.1 hc)
  have : CharP (iterated_laurent_mv_polynomial_type R ι κ m) p := charP_of_injective_algebraMap' K p
  have hmem : variable_substitution_ring_hom p m k (edge_point p m (tree_lift_data.map C x) (witt_matrix_column_update p m a k ν) Q) ∈
      valuation_add_subgroup_frobenius_ghost_teichmuller R ι κ m ((T * p ^ m : ℕ) : ℤ) := by
    have e := ev_congr_of_coeff_eq (K := K) (n := m)
      (z := fun l => witt_vector_lift_frobenius_ghost_teichmuller p m x ν k l + (a l : WittVector p _) * teichmuller_times_ghost p m R ι k)
      (z' := fun l => WittVector.init (m + 1) (witt_vector_lift_frobenius_ghost_teichmuller p m x ν k l) +
        (a l : WittVector p _) * teichmuller_times_ghost p m R ι k)
      (fun _ _ hj => (init_add_coeff_low hj).symm) Q
    rw [ghost_map_eval_formula, e, ← ghost_map_ring_hom_eval_formula]
    exact bounded_degree_eval_in_ideal x ν k _ _ fun γ hγ => hdir a ha γ hγ
  have h_deg : ∀ n, ((T * p ^ m : ℕ) : ℤ) < n → (((variable_substitution_ring_hom p m k
      (edge_point p m (tree_lift_data.map C x) (witt_matrix_column_update p m a k ν) Q)).coeff I).coeff c).coeff n = 0 :=
    hmem I c
  rw [coeff_coeff_of_witt_map] at h_deg
  by_contra hle
  have hlt := not_le.1 hle
  have h1 : (((T + 1) * p ^ m : ℕ) : ℤ) ≤ (level_weight p I k : ℤ) := by exact_mod_cast hI
  have h2 : ((Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ) : ℤ) <
      ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have h0 := h_deg ((level_weight p I k : ℤ) -
    (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ))
    (by push_cast at h1 h2 ⊢; linarith)
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact mem_support_iff.1 hc h0

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem ax_hth_main_step_result : main_theorem_chain_three_ax_hth :=
  chained_implication_witt_vector_valuation_filtration_3 main_construction_holds_witt_vector_valuation_filtration_3 main_theorem_instance_witt_vector_valuation_filtration_3_3 polynomial_vanishing_criterion_result coefficients_in_submodule_criterion_instance evaluation_in_ideal_product_assertion

end bounded_height_framework.witt_vector_valuation_filtration
