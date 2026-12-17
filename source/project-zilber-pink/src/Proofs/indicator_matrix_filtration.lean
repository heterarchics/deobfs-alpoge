import Proofs.twisted_set_matrix_algebra
import Proofs.cayley_transform_stability
import Proofs.submatrix_det_transvections

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : integer_vector r} {s : Finset (integer_vector r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} {a b k : Fin (n + 1)} {p q : s}

variable (g) in
def seminorm_vanishes_on_j (k : Fin (n + 1)) : integer_vector r := ∑ i with i.1 < k.1, Pi.single (g i) 1
variable (A ϖ g) in
def prod_pow_units (m : integer_vector r) : Finset (Fin (n + 1)) := {k | ∃ l, seminorm_vanishes_on_j g k ⬝ᵥ wt A ϖ m < seminorm_vanishes_on_j g l ⬝ᵥ wt A ϖ m}
variable (s g) in
def sc_reaches_class (a b : Fin (n + 1)) : algebraic_structure_data_centralizer_adjoin_approximation s := of fun p q => if q.1 = p.1 + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) then 1 else 0
variable (s g) in
def poly_bounded_at (m : integer_vector r) : Matrix s (Fin (n + 1)) ℂ := of fun p k => if p.1 = m + seminorm_vanishes_on_j g k then 1 else 0
variable (A ϖ s g) in
def analytic_path_structure {R : Type} [CommRing R] (x : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix s s R := of fun p q =>
  if ∀ j ∉ univ.image g, p.1 j = q.1 j then basis_product x (prod_pow_units A ϖ g p) (prod_pow_units A ϖ g q) else 0
theorem g_zero_is_zero : seminorm_vanishes_on_j g 0 = 0 := by simp [seminorm_vanishes_on_j]
theorem g_succ_minus_castSucc (i : Fin n) : seminorm_vanishes_on_j g i.succ - seminorm_vanishes_on_j g i.castSucc = Pi.single (g i) 1 := by
  rw [seminorm_vanishes_on_j, seminorm_vanishes_on_j, show univ.filter (fun j : Fin n => j.1 < i.succ.1) = insert i (univ.filter fun j => j.1 < i.castSucc.1) from
    Finset.ext fun j => by simp [Fin.ext_iff]; omega, sum_insert (by simp), add_sub_cancel_right]
theorem g_diff_vanishes_outside_image : ∀ j ∉ univ.image g, (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) j = 0 := fun j h => by
  simp [seminorm_vanishes_on_j, Pi.single_eq_of_ne fun e : j = g _ => h (e ▸ mem_image_of_mem g (mem_univ _))]
theorem wt_determines {m m' : integer_vector r} (h : ∀ i, wt A ϖ m (g i) = wt A ϖ m' (g i)) : prod_pow_units A ϖ g m = prod_pow_units A ϖ g m' := by
  simp only [prod_pow_units, seminorm_vanishes_on_j, sum_dotProduct, single_dotProduct, h]
theorem shift_matrix_transpose : (sc_reaches_class s g a b)ᵀ = sc_reaches_class s g b a := Matrix.ext fun p q => if_congr (by grind) rfl rfl
theorem shift_diagonal_commute {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) → d q = d' p) :
    sc_reaches_class s g a b * diagonal d = diagonal d' * sc_reaches_class s g a b := mt_implies fun p q n => h p q (ite_ne_right_iff.1 n).1

variable (w : cartan_positive_definite_data A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w
theorem col_single_eq_shift (i : Fin n) : def_height_bounds_and_constructions_4 A ϖ s col (Pi.single (g i) 1) = sc_reaches_class s g i.castSucc i.succ := Matrix.ext fun p q => by
  rw [w.col_vector_single_entry, sc_reaches_class, g_succ_minus_castSucc]; rfl
theorem shift_in_col_and_nilpotent (h : weight_split_data a b) : sc_reaches_class s g a b ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (univ.image g) ∧ sc_reaches_class s g a b * sc_reaches_class s g a b = 0 := by
  have e := fun i => w.basis_vector_is_reduced (mem_image_of_mem g (mem_univ i))
  rcases h with h | h
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b := ⟨⟨a, by omega⟩, rfl, Fin.ext h⟩
    exact col_single_eq_shift w i ▸ ⟨col_elem_in_span (e i), (w.col_product_relations (e i)).2.2⟩
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = b ∧ i.succ = a := ⟨⟨b, by omega⟩, rfl, Fin.ext h⟩
    rw [← shift_matrix_transpose, ← transpose_mul, ← col_single_eq_shift w i, (w.col_product_relations (e i)).2.2]
    exact ⟨w.transpose_col_vector_membership (e i), rfl⟩
theorem commuting_with_shifts_implies_central {C : algebraic_structure_data_centralizer_adjoin_approximation s} (h : ∀ a b, a ≠ b → C * sc_reaches_class s g a b = sc_reaches_class s g a b * C) : main_structure_valuation_subgroup_factorization (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col (univ.image g)) C := fun _ m =>
  sub_eq_zero.1 (mem_lowerBounds.1 w.orbit_is_least_element.2 (top_level_sigma_equals_base C ⊥) ⟨fun _ u _ v => have := And.intro (sub_eq_zero.1 u) (sub_eq_zero.1 v)
    sub_eq_zero.2 (Commute.sub_right (.mul_right this.1 this.2) (.mul_right this.2 this.1)), forall_mem_image.2 fun i _ => by
      rw [col_single_eq_shift w, shift_matrix_transpose]
      exact ⟨sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne), sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne')⟩⟩ m)
include c
theorem g_dot_A_times_g (k l : Fin (n + 1)) : seminorm_vanishes_on_j g k ⬝ᵥ A *ᵥ seminorm_vanishes_on_j g l =
    1 - (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0) + if k = l then 1 else 0 := by
  induction k using Fin.induction with
  | zero => simp [g_zero_is_zero, eq_comm]
  | succ i ih =>
    rw [eq_add_of_sub_eq (g_succ_minus_castSucc i), add_dotProduct, ih, w.col_dot_symm]
    clear ih
    induction l using Fin.induction with
    | zero => simp [g_zero_is_zero]
    | succ j ih =>
      rw [eq_add_of_sub_eq (g_succ_minus_castSucc j), add_dotProduct, show Pi.single (g j) 1 ⬝ᵥ A *ᵥ Pi.single (g i) 1 = CartanMatrix.A n j i by
        simp [← c]]
      simp only [CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at ih ⊢
      grind
theorem g_diff_is_weight (h : a ≠ b) : triangular_group_structure A (univ.image g) (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) :=
  ⟨by simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, g_dot_A_times_g w c]; grind, g_diff_vanishes_outside_image⟩
theorem wt_dot_g_diff (h : m ∈ s) (a b : Fin (n + 1)) : seminorm_vanishes_on_j g b ⬝ᵥ wt A ϖ m - seminorm_vanishes_on_j g a ⬝ᵥ wt A ϖ m =
    (if a ∈ prod_pow_units A ϖ g m then 1 else 0) - if b ∈ prod_pow_units A ϖ g m then 1 else 0 := by
  have k : ∀ a b, seminorm_vanishes_on_j g b ⬝ᵥ wt A ϖ m - seminorm_vanishes_on_j g a ⬝ᵥ wt A ϖ m ≤ 1 := fun a b => (eq_or_ne a b).elim (by simp [·])
    fun e => (sub_dotProduct _ _ _).symm.trans_le (w.up (g_diff_is_weight w c e) h).2.2
  simp only [prod_pow_units, mem_filter, mem_univ, true_and]
  split_ifs with u v v
  · obtain ⟨⟨x, u⟩, y, v⟩ := And.intro u v
    linarith [k a y, k b x]
  · obtain ⟨x, u⟩ := u
    linarith [k a b, not_lt.1 (not_exists.1 v x)]
  · obtain ⟨x, v⟩ := v
    linarith [k b a, not_lt.1 (not_exists.1 u x)]
  · linarith [not_lt.1 (not_exists.1 u b), not_lt.1 (not_exists.1 v a)]
theorem wt_at_gi_formula (h : m ∈ s) (i : Fin n) : wt A ϖ m (g i) =
    (if i.castSucc ∈ prod_pow_units A ϖ g m then 1 else 0) - if i.succ ∈ prod_pow_units A ϖ g m then 1 else 0 := by
  rw [← wt_dot_g_diff w c h, ← sub_dotProduct, g_succ_minus_castSucc, single_dotProduct, one_mul]
theorem monotonicity_in_degree_parameter (h : m ∈ s) (e : a ≠ b) : m + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) ∈ s ↔ a ∈ prod_pow_units A ϖ g m ∧ b ∉ prod_pow_units A ϖ g m := by
  rw [(w.up (g_diff_is_weight w c e) h).1, sub_dotProduct, wt_dot_g_diff w c h]
  grind
theorem fiber_shift_formula (h : m ∈ s) (e : a ≠ b) (h' : m + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) ∈ s) :
    prod_pow_units A ϖ g (m + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a)) = insert b ((prod_pow_units A ϖ g m).erase a) := Finset.ext fun k => by
  have a1 := (monotonicity_in_degree_parameter w c h e).1 h'
  have a2 := (monotonicity_in_degree_parameter w c h' e.symm).1 (by simpa [add_assoc] using h)
  have a3 := wt_dot_g_diff w c h' k a
  have a_le_t_minus_invR_times_J_with_Q := wt_dot_g_diff w c h k a
  simp only [w.weight_shift_formula_graded_module_commutators, mulVec_sub, dotProduct_sub, g_dot_A_times_g w c] at a3
  grind
theorem singleton_fiber_shift_exists (h : m ∈ s) (e : prod_pow_units A ϖ g m = {a}) (b : Fin (n + 1)) :
    m + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a) ∈ s ∧ prod_pow_units A ϖ g (m + (seminorm_vanishes_on_j g b - seminorm_vanishes_on_j g a)) = {b} := by
  by_cases q : a = b
  · simpa [← q] using ⟨h, e⟩
  have := (monotonicity_in_degree_parameter w c h q).2 (by simp [e, Ne.symm q])
  exact ⟨this, by simp [fiber_shift_formula w c h q this, e]⟩
theorem map_preserves_identity_matrix_factorization_inductive : analytic_path_structure A ϖ s g (1 : Matrix _ _ ℂ) = 1 := Matrix.ext fun p q => by
  rw [analytic_path_structure, of_apply, unit_has_degree_zero, ← ite_and, one_apply]
  refine if_congr ⟨fun h => Subtype.ext (sub_eq_zero.1 (w.injectivity_outside_I (fun j u => sub_eq_zero.2 (h.1 j u)) (forall_mem_image.2 fun i _ => ?_))),
    fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩⟩ rfl rfl
  simpa [wt_at_gi_formula w c p.2, wt_at_gi_formula w c q.2, h.2] using (w.log_ratio_expr (v := Pi.single (g i) 1) q p).symm
theorem map_transvection_formula (h : weight_split_data a b) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℂ) :
    analytic_path_structure A ϖ s g (x * transvection a b t) = analytic_path_structure A ϖ s g x * (1 + t • sc_reaches_class s g a b) := Matrix.ext fun p q => by
  have e : b ≠ a := by rintro rfl; simp [weight_split_data] at h
  rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, ← shift_matrix_transpose, mul_apply]
  simp only [analytic_path_structure, of_apply, submatrix_det_transvection_update h, ← monotonicity_in_degree_parameter w c q.2 e, transpose_apply, sc_reaches_class]
  by_cases u : q.1 + (seminorm_vanishes_on_j g a - seminorm_vanishes_on_j g b) ∈ s
  · rw [sum_eq_single ⟨_, u⟩ (fun k _ n => by rw [if_neg (mt Subtype.ext n), mul_zero]) (by simp), fiber_shift_formula w c q.2 e u]
    simp +contextual only [u, Pi.add_apply, g_diff_vanishes_outside_image, if_true, add_zero, not_false_eq_true]
    split_ifs <;> simp
  · rw [sum_eq_zero fun k _ => by rw [if_neg (ne_of_mem_of_not_mem k.2 u), mul_zero]]
    simp [u]
variable (h : m ∈ s) (e : prod_pow_units A ϖ g m = {0})
include h e
theorem base_three_property_automorphism_valuation_transfer (k : Fin (n + 1)) : m + seminorm_vanishes_on_j g k ∈ s ∧ prod_pow_units A ϖ g (m + seminorm_vanishes_on_j g k) = {k} := by simpa [g_zero_is_zero] using singleton_fiber_shift_exists w c h e k
theorem power_bound_formula {κ : Type} (M : Matrix κ s ℂ) (i : κ) (k : Fin (n + 1)) : (M * poly_bounded_at s g m) i k = M i ⟨_, (base_three_property_automorphism_valuation_transfer w c h e k).1⟩ := by
  rw [mul_apply, sum_eq_single ⟨_, (base_three_property_automorphism_valuation_transfer w c h e k).1⟩ (fun k _ n => by simp [poly_bounded_at, mt Subtype.ext n]) (by simp)]
  simp [poly_bounded_at]
theorem shifted_basis_orthogonal : (poly_bounded_at s g m)ᵀ * poly_bounded_at s g m = 1 := Matrix.ext fun k l => (power_bound_formula w c h e _ k l).trans (if_congr ⟨fun u => singleton_injective
  ((base_three_property_automorphism_valuation_transfer w c h e k).2.symm.trans ((congrArg _ u.symm).trans (base_three_property_automorphism_valuation_transfer w c h e l).2)), fun u => u ▸ rfl⟩ rfl rfl)
theorem m_def_7 (u : a ≠ b) : sc_reaches_class s g a b * poly_bounded_at s g m = poly_bounded_at s g m * single a b (1 : ℂ) := Matrix.ext fun p l => by
  rw [power_bound_formula w c h e, sc_reaches_class, of_apply]
  by_cases v : l = b
  · rw [v, mul_single_apply_same, mul_one]
    exact if_congr (by grind) rfl rfl
  · rw [mul_single_apply_of_ne _ _ _ _ _ v]
    refine if_neg fun z => v (mem_singleton.1 ((base_three_property_automorphism_valuation_transfer w c h e l).2 ▸ ((monotonicity_in_degree_parameter w c (base_three_property_automorphism_valuation_transfer w c h e l).1 u.symm).1 ?_).1)).symm
    simp [show m + seminorm_vanishes_on_j g l = _ from z, add_assoc]

end almost_complex_lattice_automorphic.matrix_factorization_inductive
