import Proofs.pairing_height_structure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {E : IntermediateField ℚ dual_algebraic_closure_Q}
def coeffs_in_subring_algebraic_independence_heights_3 (E : IntermediateField ℚ dual_algebraic_closure_Q) (ι : Type) : Subring (MvPolynomial ι dual_algebraic_closure_Q) where
  carrier := {A | CompatibleResidueMapClass E A}
  zero_mem' := fun _ => zero_mem E
  one_mem' := fun m => by classical rw [coeff_one]; split_ifs; exacts [one_mem E, zero_mem E]
  add_mem' := fun h k m => add_mem (h m) (k m)
  neg_mem' := fun h m => neg_mem (h m)
  mul_mem' := fun h k m => by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (k _)
theorem const_mem_coeffs_subring {c : dual_algebraic_closure_Q} (h : c ∈ E) : C c ∈ coeffs_in_subring_algebraic_independence_heights_3 E ι := fun m => by
  classical rw [coeff_C]; split_ifs; exacts [h, zero_mem E]
theorem var_mem_coeffs_subring (i : ι) : X i ∈ coeffs_in_subring_algebraic_independence_heights_3 E ι := fun m => by
  classical rw [X, coeff_monomial]; split_ifs; exacts [one_mem E, zero_mem E]
theorem bind1_preserves_coeffs_subring {u : ι → MvPolynomial κ dual_algebraic_closure_Q} {q : MvPolynomial ι dual_algebraic_closure_Q} (h : CompatibleResidueMapClass E q) (k : ∀ i, CompatibleResidueMapClass E (u i)) :
    CompatibleResidueMapClass E (bind₁ u q) := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact sum_mem (S := coeffs_in_subring_algebraic_independence_heights_3 E κ) fun m _ => mul_mem (const_mem_coeffs_subring (h m)) (prod_mem fun i _ => pow_mem (k i) _)
theorem eval_preserves_E {q : MvPolynomial ι dual_algebraic_closure_Q} (h : CompatibleResidueMapClass E q) {a : ι → dual_algebraic_closure_Q} (k : ∀ i, a i ∈ E) : eval a q ∈ E := by
  rw [eval_eq]; exact sum_mem fun m _ => mul_mem (h m) (prod_mem fun i _ => pow_mem (k i) _)
theorem total_degree_product_bound_algebraic_independence_heights_3_2 {u : ι → MvPolynomial κ dual_algebraic_closure_Q} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (c : dual_algebraic_closure_Q) (m : ι →₀ ℕ) :
    (C c * ∏ i ∈ m.support, u i ^ m i).totalDegree ≤ (∑ i ∈ m.support, m i) * δ := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finset.sum_mul]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i)))
theorem bind1_totalDegree_mul {u : ι → MvPolynomial κ dual_algebraic_closure_Q} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (q : MvPolynomial ι dual_algebraic_closure_Q) :
    (bind₁ u q).totalDegree ≤ q.totalDegree * δ := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact totalDegree_finsetSum_le fun m hm => (total_degree_product_bound_algebraic_independence_heights_3_2 h _ m).trans (Nat.mul_le_mul_right _ (le_totalDegree hm))
theorem house_bound_upgrade (u : ι → MvPolynomial κ dual_algebraic_closure_Q) (w : MvPolynomial κ dual_algebraic_closure_Q) (q : MvPolynomial ι dual_algebraic_closure_Q) {t δ : ℕ}
    (hq : q.totalDegree ≤ t) (hu : ∀ i, (u i).totalDegree ≤ δ) (hw : w.totalDegree ≤ δ) : ∃ p : MvPolynomial κ dual_algebraic_closure_Q,
    p.totalDegree ≤ t * δ ∧ (∀ E, CompatibleResidueMapClass E q → (∀ i, CompatibleResidueMapClass E (u i)) → CompatibleResidueMapClass E w → CompatibleResidueMapClass E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
      (y : κ → Ω), aeval y w ≠ 0 → aeval y p = aeval y w ^ t * aeval (fun i => aeval y (u i) / aeval y w) q := by
  have h : ∀ m ∈ q.support, ∑ i ∈ m.support, m i ≤ t := fun m hm => (le_totalDegree hm).trans hq
  refine ⟨∑ m ∈ q.support, C (q.coeff m) * (∏ i ∈ m.support, u i ^ m i) * w ^ (t - ∑ i ∈ m.support, m i),
    totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ((add_le_add (total_degree_product_bound_algebraic_independence_heights_3_2 hu _ m)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hw))).trans_eq ?_), fun E a b c => sum_mem (S := coeffs_in_subring_algebraic_independence_heights_3 E κ)
      fun m _ => mul_mem (mul_mem (const_mem_coeffs_subring (a m)) (prod_mem fun i _ => pow_mem (b i) _)) (pow_mem c _), fun Ω _ _ y hy => ?_⟩
  · rw [← add_mul, Nat.add_sub_cancel' (h m hm)]
  · rw [aeval_def (p := q), eval₂_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (h m hm)
    simp only [map_mul, map_prod, map_pow, aeval_C, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Nat.add_sub_cancel_left, pow_add]
    field_simp
def polynomial_hom_add_variable (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (i : Fin (N + 1)) : poly_q N := bind₁ (cons_one_prefix X) (Φ.F i)
theorem eval_as_cons (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (i) (a : Fin N → Ω) : aeval a (polynomial_hom_add_variable Φ i) = Φ.primrec_fst_of_tuple (cons_one_prefix a) i := by
  rw [polynomial_hom_add_variable, aeval_bind₁, show (fun i => aeval a (cons_one_prefix (X : Fin N → poly_q N) i)) = cons_one_prefix a from
    funext fun i => by cases i using Fin.cases <;> simp [cons_one_prefix]]
  rfl
theorem bind_first_poly_degree_bound (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (i) : (polynomial_hom_add_variable Φ i).totalDegree ≤ Φ.d :=
  (bind1_totalDegree_mul (δ := 1) (fun i => by cases i using Fin.cases <;> simp [cons_one_prefix]) _).trans (by simpa using (Φ.hom i).totalDegree_le)
theorem bind_first_poly_irreducible {Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N} (h : ∀ i, CompatibleResidueMapClass E (Φ.F i)) (i) : CompatibleResidueMapClass E (polynomial_hom_add_variable Φ i) := bind1_preserves_coeffs_subring (h i) fun i => by
  cases i using Fin.cases
  exacts [one_mem (coeffs_in_subring_algebraic_independence_heights_3 E _), var_mem_coeffs_subring _]
theorem clear_denominators_existence (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (q : poly_q N) {t : ℕ} (hq : q.totalDegree ≤ t) : ∃ p : poly_q N, p.totalDegree ≤ t * Φ.d ∧
    (∀ E, CompatibleResidueMapClass E q → (∀ i, CompatibleResidueMapClass E (Φ.F i)) → CompatibleResidueMapClass E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (y : Fin N → Ω), den Φ y ≠ 0 →
      aeval y p = den Φ y ^ t * aeval (H_det_one Φ y) q := by
  obtain ⟨p, a, b, c⟩ := house_bound_upgrade (fun l => polynomial_hom_add_variable Φ l.succ) (polynomial_hom_add_variable Φ 0) q hq (fun _ => bind_first_poly_degree_bound _ _) (bind_first_poly_degree_bound _ _)
  simp only [eval_as_cons] at c
  exact ⟨p, a, fun E h k => b E h (fun _ => bind_first_poly_irreducible k _) (bind_first_poly_irreducible k _), c⟩
theorem rename_mul_degree_bound {d : ℕ} {A B : poly_q N} (a : A.totalDegree ≤ d) (b : B.totalDegree ≤ d) (e e' : Fin N → ι) :
    (rename e A * rename e' B).totalDegree ≤ 2 * d :=
  (totalDegree_mul _ _).trans (by have := totalDegree_rename_le e A; have := totalDegree_rename_le e' B; omega)
theorem two_system_vanishing_equivalence {Φ Φ' : E291425.homogeneous_injective_system dual_algebraic_closure_Q N} (h : Φ'.d = Φ.d) (q : lie_adjoint_and_bilinear_forms N) : ∃ p : lie_adjoint_and_bilinear_forms N, p.totalDegree ≤ q.totalDegree * (2 * Φ.d) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (x y : Fin N → Ω), den Φ x ≠ 0 → den Φ' y ≠ 0 →
      (aeval (Sum.elim x y) p = 0 ↔ aeval (Sum.elim (H_det_one Φ x) (H_det_one Φ' y)) q = 0) := by
  have d := fun i j => rename_mul_degree_bound (bind_first_poly_degree_bound Φ i) ((bind_first_poly_degree_bound Φ' j).trans h.le) Sum.inl Sum.inr
  obtain ⟨p, a, -, c⟩ := house_bound_upgrade (Sum.elim (fun l => rename Sum.inl (polynomial_hom_add_variable Φ l.succ) * rename Sum.inr (polynomial_hom_add_variable Φ' 0))
    fun l => rename Sum.inl (polynomial_hom_add_variable Φ 0) * rename Sum.inr (polynomial_hom_add_variable Φ' l.succ)) _ q le_rfl (by rintro (l | l) <;> exact d _ _) (d 0 0)
  refine ⟨p, a, fun Ω _ _ x y hx hy => ?_⟩
  have e : ∀ i j, aeval (Sum.elim x y) (rename Sum.inl (polynomial_hom_add_variable Φ i) * rename Sum.inr (polynomial_hom_add_variable Φ' j) : lie_adjoint_and_bilinear_forms N) =
      Φ.primrec_fst_of_tuple (cons_one_prefix x) i * Φ'.primrec_fst_of_tuple (cons_one_prefix y) j := fun i j => by simp [aeval_rename, eval_as_cons]
  have h0 := (e 0 0).trans_ne (mul_ne_zero hx hy)
  rw [c Ω _ h0, mul_eq_zero, or_iff_right (pow_ne_zero _ h0)]
  refine Eq.congr_left (congrArg (aeval · q) (funext ?_))
  rintro (l | l)
  · rw [Sum.elim_inl, e, e]; exact mul_div_mul_right _ _ hy
  · rw [Sum.elim_inr, e, e]; exact mul_div_mul_left _ _ hx
theorem compose_denominator_shift {Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N} (g : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) {a : Fin N → Ω} (h : den Φ a ≠ 0) :
    den (Φ.compose_morphism_pullback_composition g) a = den Φ a ^ g.d * den g (H_det_one Φ a) ∧ H_det_one (Φ.compose_morphism_pullback_composition g) a = H_det_one g (H_det_one Φ a) := by
  have e : Φ.primrec_fst_of_tuple (cons_one_prefix a) = den Φ a • cons_one_prefix (H_det_one Φ a) := funext fun i => by
    cases i using Fin.cases
    · exact (mul_one _).symm
    · exact (mul_div_cancel₀ _ h).symm
  have k : ∀ i, (Φ.compose_morphism_pullback_composition g).primrec_fst_of_tuple (cons_one_prefix a) i = den Φ a ^ g.d * g.primrec_fst_of_tuple (cons_one_prefix (H_det_one Φ a)) i := fun i =>
    (Φ.pull_aeval_commute _ _).trans (by rw [e]; exact congrFun (g.lin_map_smul _ _) i)
  exact ⟨k 0, funext fun l => by rw [H_det_one, den, k, k]; exact mul_div_mul_left _ _ (pow_ne_zero _ h)⟩
variable {f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N} {j n : ℕ}
def iterate_system (f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (j n : ℕ) : E291425.homogeneous_injective_system dual_algebraic_closure_Q N := Nat.rec (.one_2 _ _) (fun n Φ => Φ.compose_morphism_pullback_composition (f (j + n))) n
theorem iterate_shift_composition (a : Fin N → Ω) (i n : ℕ) : orbit_action f j a (i + n) = orbit_action f (j + i) (orbit_action f j a i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ H_det_one (congrArg f (add_assoc j i n).symm) ih
theorem density_condition_good_points_density.le {a : Fin N → Ω} (h : density_condition_good_points_density f j n a) {i : ℕ} (k : i ≤ n) : density_condition_good_points_density f j i a := fun t ht => h t (ht.trans_le k)
theorem density_condition_good_points_density.shift {a : Fin N → Ω} (h : density_condition_good_points_density f j n a) {i t : ℕ} (k : i + t ≤ n) : density_condition_good_points_density f (j + i) t (orbit_action f j a i) := fun s hs => by
  rw [← iterate_shift_composition, add_assoc]; exact h _ (by omega)
theorem density_condition_good_points_density.iterate_system {a : Fin N → Ω} (h : density_condition_good_points_density f j n a) : den (iterate_system f j n) a ≠ 0 ∧ H_det_one (iterate_system f j n) a = orbit_action f j a n := by
  induction n with
  | zero => simp [K.iterate_system, den, H_det_one, orbit_action, E291425.homogeneous_injective_system.one_2, E291425.homogeneous_injective_system.primrec_fst_of_tuple, cons_one_prefix, funext_iff]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (h.le n.le_succ)
    obtain ⟨nat_index_eq, pair_two_eq_add⟩ := compose_denominator_shift (f (j + n)) h1
    rw [h2] at nat_index_eq pair_two_eq_add
    exact ⟨nat_index_eq.trans_ne (mul_ne_zero (pow_ne_zero _ h1) (h n n.lt_succ_self)), pair_two_eq_add⟩
def prod_map_scalar_id (f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (j n : ℕ) : poly_q N := ∏ i ∈ Finset.range n, polynomial_hom_add_variable (iterate_system f j (i + 1)) 0
theorem iterate_product_nonzero_iff {a : Fin N → Ω} : density_condition_good_points_density f j n a ↔ aeval a (prod_map_scalar_id f j n) ≠ 0 := by
  simp only [prod_map_scalar_id, map_prod, Finset.prod_ne_zero_iff, Finset.mem_range, eval_as_cons]
  refine ⟨fun h i hi => (h.le hi).iterate_system.1, fun h i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := density_condition_good_points_density.iterate_system (n := i) fun t ht => ih t ht (ht.trans hi)
    have := (compose_denominator_shift (f (j + i)) h1).1.symm.trans_ne (h i hi)
    rw [h2] at this
    exact right_ne_zero_of_mul this
theorem iterate_irreducible (h : ∀ i < n, ∀ l, CompatibleResidueMapClass E ((f (j + i)).F l)) : ∀ l, CompatibleResidueMapClass E ((iterate_system f j n).F l) := by
  induction n with
  | zero => exact var_mem_coeffs_subring
  | succ n ih => exact fun l => bind1_preserves_coeffs_subring (h n n.lt_succ_self l) (ih fun i hi => h i (by omega))
theorem eval_preserved_under_product (h : ∀ i < n, ∀ l, CompatibleResidueMapClass E ((f (j + i)).F l)) : CompatibleResidueMapClass E (prod_map_scalar_id f j n) := prod_mem (S := coeffs_in_subring_algebraic_independence_heights_3 E _) fun i hi =>
  bind_first_poly_irreducible (iterate_irreducible fun t ht => h t (by have := Finset.mem_range.1 hi; omega)) 0
theorem degree_preserved_under_replacement {f' : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N} (h : ∀ i < n, (f' (j + i)).d = (f (j + i)).d) : (iterate_system f' j n).d = (iterate_system f j n).d := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· * ·) (ih fun i hi => h i (by omega)) (h n n.lt_succ_self)
structure construction_data_foundations (f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (L W : ℕ) (U : ℝ) : Prop where
  two : 2 ≤ W
  one : 1 ≤ U
  nn : ∀ a : Fin N → dual_algebraic_closure_Q, 0 ≤ vector_height a
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2
  cr : ∀ j < L, ∀ a, den (f j) a ≠ 0 → W * vector_height a ≤ vector_height (H_det_one (f j) a) + U
namespace construction_data_foundations
variable {L W : ℕ} {U : ℝ} (s : construction_data_foundations f L W U) {a : Fin N → dual_algebraic_closure_Q}
include s
theorem product_degree_bounds_product_degree_height_induction (h : j + n ≤ L) : W ^ n ≤ (iterate_system f j n).d ∧ (iterate_system f j n).d ≤ W ^ (2 * n) := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := s.deg (j + n) (by omega)
    exact ⟨Nat.mul_le_mul a c, (Nat.mul_le_mul b d).trans_eq (by ring)⟩
theorem product_total_degree_bound_product_degree_height_induction (h : j + n ≤ L) : (prod_map_scalar_id f j n).totalDegree ≤ W ^ (3 * n) := by
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (W ^ (2 * n)) fun i hi => ?_).trans ?_)
  · have := Finset.mem_range.1 hi
    exact (bind_first_poly_degree_bound _ _).trans ((s.product_degree_bounds_product_degree_height_induction (by omega)).2.trans (Nat.pow_le_pow_right (by have := s.two; omega) (by omega)))
  · rw [Finset.card_range, smul_eq_mul, show 3 * n = n + 2 * n by ring, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self s.two).le
theorem eval_composed_with_w_nonzero (t : ℕ) {V : ℝ} (h : j + (n + t) ≤ L) (k : density_condition_good_points_density f j (n + t) a) (e : vector_height (orbit_action f j a (n + t)) ≤ W ^ t * V + U) :
    vector_height (orbit_action f j a n) ≤ V + U := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have w : (2 : ℝ) ≤ W := by exact_mod_cast s.two
    refine ih (by omega) (k.le (by omega)) (le_of_mul_le_mul_left ((s.cr _ (by omega) _ (k (n + t) (by omega))).trans
      ((add_le_add e le_rfl).trans ?_)) (by linarith))
    rw [pow_succ]; nlinarith [s.one]
theorem height_bound_at_all_prefixes {V : ℝ} (v : 0 ≤ V) (h : j + n ≤ L) (k : density_condition_good_points_density f j n a) (e : vector_height (orbit_action f j a n) ≤ V + U) {i : ℕ} (hi : i ≤ n) :
    vector_height (orbit_action f j a i) ≤ V + U := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact s.eval_composed_with_w_nonzero t h k (e.trans (add_le_add (le_mul_of_one_le_left v
    (one_le_pow₀ (by exact_mod_cast one_le_two.trans s.two))) le_rfl))
theorem sum_is_type_fn (h : j + n ≤ L) (k : density_condition_good_points_density f j n a) (e : vector_height (orbit_action f j a n) ≤ U + U) : cost_structure (iterate_system f j n) (U + U) a :=
  ⟨k.iterate_system.1, s.height_bound_at_all_prefixes (zero_le_one.trans s.one) h k e n.zero_le, k.iterate_system.2 ▸ e⟩
theorem function_pullback_morphism (h : j + n ≤ L) (k : density_condition_good_points_density f j n a) : bounded_degree_condition_witness_weighted_valuation (iterate_system f j n) U a :=
  ⟨k.iterate_system.1, k.iterate_system.2 ▸ s.height_bound_at_all_prefixes (s.nn _) h k (by linarith [s.one]) n.zero_le⟩
end construction_data_foundations

end height_chain_conjectures.K
